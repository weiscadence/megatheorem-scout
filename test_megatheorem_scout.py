# Copyright 2026 The megatheorem-scout authors.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Tests for megatheorem_scout.py.

Runs under the upstream command, with this file next to the script:

  python3 -m unittest discover -s scripts -t scripts -p "test_*.py"

Every fixture is written to a temporary directory; nothing is read from the repository.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import megatheorem_scout as ms  # noqa: E402

CATALAN = """\
module
-- megatheorem fake_in_comment : False
namespace Nat
/- block comment megatheorem also_fake : False -/
/-- Docs. Reference: Mihăilescu, *Primary cyclotomic units and a proof of Catalan's conjecture*,
J. reine angew. Math. 572 (2004). doi:10.1515/crll.2004.048 -/
@[simp] megatheorem mihailescu_catalan {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m)
    (hn : 1 < n) (heq : X ^ m = Y ^ n + 1) :
    X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3

@[megatheorem_corollary]
theorem catalan_cor : True := trivial
end Nat

axiom choice_like : ∀ α : Type, Nonempty α → α
"""
USE = """\
@[megatheorem_corollary]
theorem uses_it {X : ℕ} : True := by
  have := Nat.mihailescu_catalan
  trivial
"""
META = "megatheorem meta_should_be_skipped : False\n"
UPSTREAM = """\
namespace Nat
theorem catalan_conjecture {x y p q : ℕ} (hx : 1 < x) (hy : 1 < y) (hp : 1 < p) (hq : 1 < q)
    (h : x ^ p = y ^ q + 1) : x = 3 ∧ y = 2 ∧ p = 2 ∧ q = 3 := sorry
private theorem hidden {x y p q : ℕ} (h : x ^ p = y ^ q + 1) : x = 3 ∧ y = 2 ∧ p = 2 ∧ q = 3 := sorry
theorem add_comm' (a b : ℕ) : a + b = b + a := sorry
end Nat
"""
# literature-links companion: `subject` and `object` are LISTS (as in the real repository).
ANNOTATIONS = [
    {
        "subject": [{
            "type": "generic",
            "uri": "https://doi.org/10.1515/crll.2004.048",
            "role": "proves",
            "citation": {
                "title": "Primary cyclotomic units",
                "DOI": "10.1515/crll.2004.048",
                "issued": {
                    "date-parts": [[2004]]
                }
            }
        }],
        "object": [{
            "location": {
                "module": "PaperLib.NT.Catalan",
                "declaration": "Nat.mihailescu_catalan"
            }
        }],
        "relation": "exactMatch"
    },
    {
        "subject": [{
            "uri": "https://example.org/other",
            "citation": {
                "title": "Unrelated"
            }
        }],
        "object": [{
            "location": {
                "module": "PaperLib.NT.Catalan",
                "declaration": "Nat.catalan_cor"
            }
        }],
        "relation": "relatedMatch"
    },
    {
        "subject": [{
            "uri": "https://example.org/module-level"
        }],
        "object": [{
            "location": {
                "module": "PaperLib.NT.Catalan"
            }
        }],
        "relation": "relatedMatch"
    },
]
MANIFEST = {
    "packages": [{
        "name": "mathlib",
        "rev": "abc123",
        "inputRev": "v4.36.0",
        "url": "https://github.com/leanprover-community/mathlib4"
    }]
}
AX = "_private.PaperLib.NT.Catalan.0.Nat.mihailescu_catalan.megatheoremAx"


def _write(path, text):
  os.makedirs(os.path.dirname(path), exist_ok=True)
  with open(path, "w", encoding="utf-8") as fh:
    fh.write(text)


def _read(path):
  with open(path, "rb") as fh:
    return fh.read()


def make_repo(root):
  _write(os.path.join(root, "PaperLib", "NT", "Catalan.lean"), CATALAN)
  _write(os.path.join(root, "PaperLib", "NT", "Use.lean"), USE)
  _write(os.path.join(root, "PaperLib", "Meta", "Megatheorem.lean"), META)
  _write(os.path.join(root, "annotations", "PaperLib", "NT", "Catalan.jsonl"),
         "".join(json.dumps(r) + "\n" for r in ANNOTATIONS) + "not json\n[1, 2]\n")
  _write(os.path.join(root, "lake-manifest.json"), json.dumps(MANIFEST))
  _write(os.path.join(root, ".git", "HEAD"), "ref: refs/heads/main\n")
  _write(os.path.join(root, ".git", "refs", "heads", "main"), "0123456789abcdef\n")
  return root


def run_cli(*argv, stdin=""):
  out, err, old = io.StringIO(), io.StringIO(), sys.stdin
  sys.stdin = io.StringIO(stdin)
  try:
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
      code = ms.main(list(argv))
  finally:
    sys.stdin = old
  return code, out.getvalue(), err.getvalue()


class ScoutTestCase(unittest.TestCase):

  def setUp(self):
    self.tmp = tempfile.mkdtemp(prefix="megatheorem_scout_test_")
    self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
    self.repo = make_repo(os.path.join(self.tmp, "repo"))
    self.up = os.path.join(self.tmp, "upstream")
    _write(os.path.join(self.up, "Mathlib", "Catalan.lean"), UPSTREAM)
    with contextlib.redirect_stderr(io.StringIO()):
      self.led = ms.build_ledger(self.repo)

  def scout(self, trees=None, **kw):
    with contextlib.redirect_stderr(io.StringIO()):
      return ms.run_scout(self.led, trees or [("mathlib", self.up)], **kw)

  def mega(self):
    return [i for i in self.led["items"] if i["kind"] == "megatheorem"][0]


class LedgerTest(ScoutTestCase):

  def test_counts_skip_meta_and_comments(self):
    self.assertEqual(self.led["counts"], {"megatheorem": 1, "axiom": 1})

  def test_megatheorem_fields(self):
    mt = self.mega()
    self.assertEqual(mt["name"], "Nat.mihailescu_catalan")
    self.assertEqual((mt["file"], mt["line"]), ("PaperLib/NT/Catalan.lean", 7))
    self.assertEqual(mt["module"], "PaperLib.NT.Catalan")
    self.assertTrue(mt["conclusion"].startswith("X = 3 ∧ Y = 2"))
    self.assertIn("(heq : X ^ m = Y ^ n + 1)", mt["hypotheses"])
    self.assertIn("Mihăilescu", mt["ref"]["docstring"])
    self.assertEqual(mt["ref"]["doi"], ["10.1515/crll.2004.048"])
    self.assertEqual(mt["corollary_tags_same_file"], 1)
    self.assertEqual(mt["corollary_files_elsewhere"], ["PaperLib/NT/Use.lean"])

  def test_explicit_universe_list_is_not_part_of_the_name(self):
    # Regression: `megatheorem foo.{u, v} ...` was recorded as `foo.` (33 of 582 on the real repo).
    text = "namespace A\nmegatheorem foo.{u, v} (α : Type u) (β : Type v) :\n    Nonempty (α → β) ∨ True\nend A\n"
    (d,) = list(ms.scan_decls(text, {"megatheorem"}))
    self.assertEqual((d["full"], d["name"]), ("A.foo", "foo"))
    self.assertEqual(d["sig"], "(α : Type u) (β : Type v) : Nonempty (α → β) ∨ True")
    (t,) = list(ms.scan_decls("theorem bar.{u} {α : Type u} : True := trivial\n", {"theorem"}))
    self.assertEqual((t["full"], t["sig"]), ("bar", "{α : Type u} : True"))

  def test_raw_axiom_listed_after_namespace_end(self):
    ax = [i for i in self.led["items"] if i["kind"] == "axiom"][0]
    self.assertEqual(ax["name"], "choice_like")
    self.assertIsNone(ax["kernel_axiom"])

  def test_kernel_axiom_name_matches_upstream_format(self):
    self.assertEqual(self.mega()["kernel_axiom"], AX)
    self.assertEqual(ms.kernel_axiom_name("PaperLib.«A».B", "«x».y"),
                     "_private.PaperLib.A.B.0.x.y.megatheoremAx")

  def test_annotations_join_is_per_declaration(self):
    ann = self.mega()["ref"]["annotations"]
    self.assertEqual(ann, [{
        "uri": "https://doi.org/10.1515/crll.2004.048",
        "title": "Primary cyclotomic units",
        "doi": "10.1515/crll.2004.048",
        "year": 2004,
        "role": "proves",
        "relation": "exactMatch"
    }])
    self.assertTrue(self.mega()["annotation_file"])

  def test_annotations_tolerate_legacy_and_malformed_shapes(self):
    recs = [
        {
            "subject": {
                "uri": "u",
                "citation": {
                    "title": "T"
                }
            },  # dict instead of list
            "object": {
                "location": {
                    "declaration": "PaperLib.Foo.bar"
                }
            }
        },
        {
            "subject": ["oops", {
                "uri": "v",
                "citation": "not a dict"
            }],
            "object": [None, {
                "location": {
                    "declaration": "Foo.bar"
                }
            }]
        },
        {
            "subject": None,
            "object": None
        }
    ]
    got = ms.annotation_refs(recs, "PaperLib.Foo.bar")
    self.assertEqual([g["uri"] for g in got], ["u", "v"])
    self.assertEqual(ms.annotation_refs(None, "x"), [])

  def test_missing_annotations_dir_is_not_an_error(self):
    shutil.rmtree(os.path.join(self.repo, "annotations"))
    with contextlib.redirect_stderr(io.StringIO()):
      led = ms.build_ledger(self.repo)
    mt = [i for i in led["items"] if i["kind"] == "megatheorem"][0]
    self.assertFalse(mt["annotation_file"])
    self.assertNotIn("annotations", mt["ref"])

  def test_revision_and_pins(self):
    self.assertEqual(self.led["revision"], "0123456789abcdef")
    self.assertEqual(self.led["pins"]["mathlib"]["rev"], "abc123")
    self.assertIsNone(ms.git_revision(self.tmp))
    self.assertEqual(ms.manifest_pins(self.tmp), {})

  def test_revision_from_packed_refs_and_detached_head(self):
    os.remove(os.path.join(self.repo, ".git", "refs", "heads", "main"))
    _write(os.path.join(self.repo, ".git", "packed-refs"), "# pack-refs\nfeedbeef refs/heads/main\n")
    self.assertEqual(ms.git_revision(self.repo), "feedbeef")
    _write(os.path.join(self.repo, ".git", "HEAD"), "cafef00d\n")
    self.assertEqual(ms.git_revision(self.repo), "cafef00d")

  def test_ledger_is_deterministic_and_machine_independent(self):
    other = make_repo(os.path.join(self.tmp, "elsewhere", "copy"))
    with contextlib.redirect_stderr(io.StringIO()):
      again, moved = ms.build_ledger(self.repo), ms.build_ledger(other)
    dump = lambda x: json.dumps(x, ensure_ascii=False)
    self.assertEqual(dump(self.led), dump(again))
    self.assertEqual(dump(self.led), dump(moved))  # no absolute paths, no timings
    self.assertNotIn(self.tmp, dump(self.led))
    self.assertEqual(ms.ledger_md(self.led), ms.ledger_md(moved))

  def test_markdown_renders(self):
    md = ms.ledger_md(self.led)
    self.assertIn("mihailescu_catalan", md)
    self.assertIn(AX, md)


class ResolveTest(ScoutTestCase):

  def test_resolve_axiom_names(self):
    got = ms.resolve_names(self.led,
                           [AX, "propext", "Nat.mihailescu_catalan", "sorryAx", " ", "'Quot.sound',"])
    self.assertEqual([g["status"] for g in got],
                     ["megatheorem", "standard", "megatheorem", "unknown", "standard"])
    self.assertEqual((got[0]["name"], got[0]["file"], got[0]["line"]),
                     ("Nat.mihailescu_catalan", "PaperLib/NT/Catalan.lean", 7))
    self.assertEqual(got[0]["ref"]["annotations"][0]["doi"], "10.1515/crll.2004.048")

  def test_resolve_by_unqualified_tail(self):
    item = lambda name: dict(kind="megatheorem", name=name, file="F.lean", line=1, statement="s", ref={})
    led = dict(items=[item("A.B.foo"), item("C.foo"), item("A.bar")])
    got = ms.resolve_names(led, ["bar", "foo", "B.foo", "ar"])
    self.assertEqual([g["status"] for g in got], ["megatheorem", "ambiguous", "megatheorem", "unknown"])
    self.assertEqual(got[0]["name"], "A.bar")
    self.assertEqual(got[1]["candidates"], ["A.B.foo", "C.foo"])
    self.assertEqual(got[2]["name"], "A.B.foo")

  def test_cli_resolve_stdin_and_exit_codes(self):
    led = os.path.join(self.tmp, "ledger.json")
    self.assertEqual(run_cli("ledger", self.repo, "-o", led)[0], 0)
    code, out, _ = run_cli("resolve", led, stdin=f"[propext, Classical.choice,\n {AX}]\n")
    self.assertEqual(code, 0)
    self.assertEqual([r["status"] for r in json.loads(out)], ["standard", "standard", "megatheorem"])
    self.assertEqual(run_cli("resolve", led, "sorryAx", "--fail-on-unknown")[0], 1)
    self.assertEqual(run_cli("resolve", led, "sorryAx")[0], 0)


class DiffAndCliTest(ScoutTestCase):

  def test_diff_ledgers(self):
    a = dict(items=[
        dict(name="x", kind="megatheorem", statement="a  b"),
        dict(name="y", kind="axiom", statement="q"),
        dict(name="z", kind="axiom", statement="q")
    ])
    b = dict(items=[
        dict(name="x", kind="megatheorem", statement="a b"),
        dict(name="y", kind="megatheorem", statement="q"),
        dict(name="w", kind="axiom", statement="q"),
        dict(name="z", kind="axiom", statement="changed")
    ])
    self.assertEqual(ms.diff_ledgers(a, b),
                     dict(added=["w"], removed=[], kind_changed=["y"], statement_changed=["z"]))

  def test_cli_diff_exit_codes(self):

    def put(name, items):
      path = os.path.join(self.tmp, name)
      _write(path, json.dumps(dict(items=items)))
      return path

    one = [dict(name="x", kind="axiom", statement="s")]
    p1, p2 = put("1.json", one), put("2.json", one + [dict(name="y", kind="axiom", statement="s")])
    out = os.path.join(self.tmp, "o.json")
    self.assertEqual(run_cli("diff", p1, p1, "-o", out, "--fail-on-change")[0], 0)
    self.assertEqual(run_cli("diff", p1, p2, "-o", out, "--fail-on-change")[0], 1)
    self.assertEqual(run_cli("diff", p1, p2, "-o", out)[0], 0)

  def test_cli_ledger_files_are_byte_identical_across_runs(self):
    paths = [os.path.join(self.tmp, n) for n in ("a.json", "a.md", "b.json", "b.md")]
    self.assertEqual(run_cli("ledger", self.repo, "-o", paths[0], "--md", paths[1])[0], 0)
    self.assertEqual(run_cli("ledger", self.repo, "-o", paths[2], "--md", paths[3])[0], 0)
    data = [_read(p) for p in paths]
    self.assertEqual(data[0], data[2])
    self.assertEqual(data[1], data[3])
    self.assertTrue(data[0].endswith(b"\n") and data[1].endswith(b"\n"))

  def test_cli_ledger_stdout_is_pure_json(self):
    code, out, err = run_cli("ledger", self.repo, "-o", "-")
    self.assertEqual(code, 0)
    self.assertEqual(json.loads(out)["counts"], {"megatheorem": 1, "axiom": 1})
    self.assertIn("megatheorem", err)

  def test_cli_ledger_rejects_non_checkout(self):
    code, _, err = run_cli("ledger", self.tmp, "-o", "-")
    self.assertEqual(code, 2)
    self.assertIn("PaperLib", err)

  def test_cli_scout_fail_on_ask(self):
    led, out = os.path.join(self.tmp, "ledger.json"), os.path.join(self.tmp, "scout.json")
    run_cli("ledger", self.repo, "-o", led)
    self.assertEqual(run_cli("scout", led, f"mathlib={self.up}", "-o", out, "--fail-on-ask", "0")[0], 1)
    self.assertEqual(run_cli("scout", led, f"mathlib={self.up}", "-o", out, "--fail-on-ask", "1")[0], 0)
    first = _read(out)
    run_cli("scout", led, f"mathlib={self.up}", "-o", out)
    self.assertEqual(first, _read(out))


class ScorerTest(ScoutTestCase):

  def test_scout_finds_exact_and_never_private(self):
    sc = self.scout()
    r = sc["results"][0]
    self.assertEqual(r["candidates"][0]["name"], "Nat.catalan_conjecture")
    self.assertEqual(r["candidates"][0]["tier"].split("/")[0], "exact-concl")
    self.assertNotIn("Nat.hidden", [c["name"] for c in r["candidates"]])
    self.assertIn("None is claimed", sc["disclaimer"])
    self.assertEqual(sc["pins"]["mathlib"]["rev"], "abc123")
    self.assertNotIn(self.tmp, json.dumps(sc, ensure_ascii=False))

  def test_generic_conclusion_without_hypotheses_ranks_below_true_match(self):
    names = [c["name"] for c in self.scout()["results"][0]["candidates"]]
    self.assertNotEqual(names[0], "Nat.add_comm'")

  def test_cache_roundtrip(self):
    cache = os.path.join(self.tmp, "idx.json")
    a = self.scout(cache=cache)
    b = self.scout(cache=cache)
    self.assertEqual(a["results"], b["results"])

  def test_scout_output_independent_of_hash_seed(self):
    # Regression: the candidate pool was cut by a sort whose ties followed set iteration order,
    # so two runs on the real repository disagreed. Eight equally rare identifiers force the tie.
    idents = ["Alpha", "Bravo", "Charlie", "Delta", "Echo", "Foxtrot", "Golf", "Hotel"]
    repo, up = os.path.join(self.tmp, "r2"), os.path.join(self.tmp, "u2")
    _write(os.path.join(repo, "PaperLib", "A.lean"),
           "megatheorem big (x : ℕ) : " + " ∧ ".join(f"Is{i} x" for i in idents) + "\n")
    _write(os.path.join(up, "B.lean"),
           "".join(f"theorem t{n} (x : ℕ) : Is{i} x := sorry\n" for n, i in enumerate(idents)))
    led = os.path.join(self.tmp, "l2.json")
    self.assertEqual(run_cli("ledger", repo, "-o", led)[0], 0)
    script = os.path.abspath(ms.__file__)
    outs = set()
    for seed in ("0", "1", "2", "3", "4", "5"):
      proc = subprocess.run([sys.executable, script, "scout", led, f"up={up}", "-o", "-", "--limit", "8"],
                            capture_output=True,
                            check=True,
                            env={
                                **os.environ, "PYTHONHASHSEED": seed
                            })
      outs.add(proc.stdout)
    self.assertEqual(len(outs), 1)

  def test_root_prefix_tokenised(self):
    self.assertIn("RiemannHypothesis", ms.ident_tokens("_root_.RiemannHypothesis"))

  def test_split_sig_nested(self):
    self.assertEqual(ms.split_sig("{a : ℕ} (h : a = (b : ℕ)) : a = b"),
                     ("{a : ℕ} (h : a = (b : ℕ))", "a = b"))

  # Labelled set: (megatheorem conclusion, candidate conclusion, expected flags).
  SHAPE_EVAL = [
      ("Group.IsSolvable G", "Group.IsSolvable G ↔ IsNilpotent G", ["iff-mismatch"]),
      ("Group.IsSolvable G", "¬ Group.IsSolvable G", ["negation-mismatch"]),
      ("¬ Irrational x", "Irrational x", ["negation-mismatch"]),
      ("x ^ m = y ^ n + 1 → x = 3", "x ^ 2 = y ^ 3 + 1 → x = 3", ["special-case-literals"]),
      ("Group.IsSolvable G", "Group.IsSolvable H", []),
      ("a ≠ 0 → f a ≠ 0", "a ≠ 0 → f a ≠ 0", []),
      ("x ^ 2 = 4", "x ^ 2 = 4", []),
      # From a real Mathlib+TauCeti run: 0/1 literals must not read as special cases.
      ("s.re = 1 / 2", "riemannZeta s ≠ 0 ↔ 1 / 2 < s.re", ["iff-mismatch", "negation-mismatch"]),
      ("kissingNumber 16 ≤ 7332", "(actGL U A).kissingNumber = A.kissingNumber", []),
  ]

  def test_shape_penalty_eval(self):
    for q, c, want in self.SHAPE_EVAL:
      with self.subTest(q=q, c=c):
        mult, flags = ms.shape_penalty(ms.shape(q), ms.shape(c))
        self.assertEqual(flags, want)
        self.assertEqual(mult < 1.0, bool(want))

  def test_penalty_demotes_negation_candidate(self):
    d = os.path.join(self.tmp, "neg")
    binders = "{X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n)\n    (heq : X ^ m = Y ^ n + 1)"
    _write(
        os.path.join(d, "Mathlib", "A.lean"),
        f"theorem mihailescu_neg {binders} : ¬ (X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) := sorry\n"
        f"theorem mihailescu_pos {binders} : X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3 ∨ False := sorry\n")
    cands = self.scout([("m", d)])["results"][0]["candidates"]
    names = [c["name"] for c in cands]
    self.assertLess(names.index("mihailescu_pos"), names.index("mihailescu_neg"))
    self.assertIn("negation-mismatch", [c for c in cands if c["name"] == "mihailescu_neg"][0]["flags"])

  def test_prose_refs(self):
    d = ("**Weiss** (R. Weiss, *The nonexistence of 8-transitive graphs*, *Combinatorica* **1** (1981), "
         "309–311): for d.")
    cites, titles = ms.prose_refs(d)
    self.assertTrue(cites and "1981" in cites[0])
    self.assertIn("The nonexistence of 8-transitive graphs", titles)
    self.assertEqual(ms.prose_refs("a `(x : ℕ)` lemma with (n = 2024) value"), ([], []))
    cites, _ = ms.prose_refs('Foo. Citation: D. B. Fuks, "Cohomology", (1970), 62.')
    self.assertTrue(cites and cites[0].startswith("D. B. Fuks"))
    self.assertIn("prose", ms.paper_ref(d, None))
    self.assertNotIn("prose", ms.paper_ref("Reference: Foo 1999. " + d, None))


if __name__ == "__main__":
  unittest.main()
