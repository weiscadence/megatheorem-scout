import os, sys, unittest
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import megatheorem_scout as ms

FX = os.path.join(HERE, "fixture")


class T(unittest.TestCase):
    def setUp(self):
        self.led = ms.build_ledger(os.path.join(FX, "repo"))

    def test_counts_skip_meta_and_comments(self):
        self.assertEqual(self.led["counts"], {"megatheorem": 1, "axiom": 1})

    def test_megatheorem_fields(self):
        mt = [i for i in self.led["items"] if i["kind"] == "megatheorem"][0]
        self.assertEqual(mt["name"], "Nat.mihailescu_catalan")
        self.assertEqual(mt["line"], 7)
        self.assertTrue(mt["conclusion"].startswith("X = 3 ∧ Y = 2"))
        self.assertIn("(heq : X ^ m = Y ^ n + 1)", mt["hypotheses"])
        self.assertIn("Mihăilescu", mt["ref"]["docstring"])
        self.assertEqual(mt["ref"]["doi"], ["10.1515/crll.2004.048"])
        self.assertEqual(mt["corollary_tags_same_file"], 1)
        self.assertEqual(mt["corollary_files_elsewhere"], [os.path.join("PaperLib", "NT", "Use.lean")])

    def test_axiom(self):
        ax = [i for i in self.led["items"] if i["kind"] == "axiom"][0]
        self.assertEqual(ax["name"], "choice_like")   # after `end Nat`

    def test_scout_finds_exact_and_never_private(self):
        sc = ms.run_scout(self.led, [("mathlib", os.path.join(FX, "upstream"))])
        r = sc["results"][0]
        self.assertEqual(r["candidates"][0]["name"], "Nat.catalan_conjecture")
        self.assertEqual(r["candidates"][0]["tier"].split("/")[0], "exact-concl")
        self.assertNotIn("Nat.hidden", [c["name"] for c in r["candidates"]])
        self.assertIn("None is claimed", sc["disclaimer"])

    def test_generic_conclusion_without_hypotheses_ranks_below_true_match(self):
        sc = ms.run_scout(self.led, [("mathlib", os.path.join(FX, "upstream"))])
        names = [c["name"] for c in sc["results"][0]["candidates"]]
        self.assertNotIn("Nat.add_comm'", names[:1])

    def test_cache_roundtrip(self):
        import tempfile
        p = os.path.join(tempfile.mkdtemp(), "idx.json")
        a = ms.run_scout(self.led, [("m", os.path.join(FX, "upstream"))], cache=p)
        b = ms.run_scout(self.led, [("m", os.path.join(FX, "upstream"))], cache=p)
        self.assertEqual(a["results"], b["results"])

    def test_root_prefix_tokenised(self):
        self.assertIn("RiemannHypothesis", ms.ident_tokens("_root_.RiemannHypothesis"))

    def test_split_sig_nested(self):
        self.assertEqual(ms.split_sig("{a : ℕ} (h : a = (b : ℕ)) : a = b"), ("{a : ℕ} (h : a = (b : ℕ))", "a = b"))

    # labeled eval set: (megatheorem conclusion, candidate conclusion, expected flags)
    SHAPE_EVAL = [
        ("Group.IsSolvable G", "Group.IsSolvable G ↔ IsNilpotent G", ["iff-mismatch"]),
        ("Group.IsSolvable G", "¬ Group.IsSolvable G", ["negation-mismatch"]),
        ("¬ Irrational x", "Irrational x", ["negation-mismatch"]),
        ("x ^ m = y ^ n + 1 → x = 3", "x ^ 2 = y ^ 3 + 1 → x = 3", ["special-case-literals"]),
        ("Group.IsSolvable G", "Group.IsSolvable H", []),
        ("a ≠ 0 → f a ≠ 0", "a ≠ 0 → f a ≠ 0", []),
        ("x ^ 2 = 4", "x ^ 2 = 4", []),
        # from the real Mathlib+TauCeti run (2026-12-06): 0/1 literals must not read as special cases
        ("s.re = 1 / 2", "riemannZeta s ≠ 0 ↔ 1 / 2 < s.re", ["iff-mismatch", "negation-mismatch"]),
        ("kissingNumber 16 ≤ 7332", "(actGL U A).kissingNumber = A.kissingNumber", []),
    ]

    def test_shape_penalty_eval(self):
        for q, c, want in self.SHAPE_EVAL:
            m, flags = ms.shape_penalty(ms.shape(q), ms.shape(c))
            self.assertEqual(flags, want, (q, c))
            self.assertEqual(m < 1.0, bool(want), (q, c))

    def test_penalty_demotes_negation_candidate(self):
        import tempfile, shutil
        d = tempfile.mkdtemp(); os.makedirs(os.path.join(d, "Mathlib"))
        with open(os.path.join(d, "Mathlib", "A.lean"), "w") as fh:
            fh.write("theorem mihailescu_neg {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n)\n"
                     "    (heq : X ^ m = Y ^ n + 1) : ¬ (X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) := sorry\n"
                     "theorem mihailescu_pos {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n)\n"
                     "    (heq : X ^ m = Y ^ n + 1) : X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3 ∨ False := sorry\n")
        r = ms.run_scout(self.led, [("m", d)])["results"][0]["candidates"]
        shutil.rmtree(d)
        names = [c["name"] for c in r]
        self.assertLess(names.index("mihailescu_pos"), names.index("mihailescu_neg"))
        self.assertIn("negation-mismatch", [c for c in r if c["name"] == "mihailescu_neg"][0]["flags"])

    def test_prose_refs(self):
        d = ('**Weiss** (R. Weiss, *The nonexistence of 8-transitive graphs*, *Combinatorica* **1** (1981), 309–311): for d.')
        c, t = ms.prose_refs(d)
        self.assertTrue(c and "1981" in c[0])
        self.assertIn("The nonexistence of 8-transitive graphs", t)
        self.assertEqual(ms.prose_refs("a `(x : ℕ)` lemma with (n = 2024) value"), ([], []))
        c, _ = ms.prose_refs('Foo. Citation: D. B. Fuks, "Cohomology", (1970), 62.')
        self.assertTrue(c and c[0].startswith("D. B. Fuks"))
        self.assertIn("prose", ms.paper_ref(d, None))
        self.assertNotIn("prose", ms.paper_ref("Reference: Foo 1999. " + d, None))

    def test_markdown_renders(self):
        self.assertIn("mihailescu_catalan", ms.ledger_md(self.led))

    def test_diff_ledgers(self):
        a = dict(items=[dict(name="x", kind="megatheorem", statement="a  b"), dict(name="y", kind="axiom", statement="q"),
                        dict(name="z", kind="axiom", statement="q")])
        b = dict(items=[dict(name="x", kind="megatheorem", statement="a b"), dict(name="y", kind="megatheorem", statement="q"),
                        dict(name="w", kind="axiom", statement="q"), dict(name="z", kind="axiom", statement="changed")])
        d = ms.diff_ledgers(a, b)
        self.assertEqual(d, dict(added=["w"], removed=[], kind_changed=["y"], statement_changed=["z"]))

    def test_cli_diff_exit_codes(self):
        import json, tempfile
        with tempfile.TemporaryDirectory() as t:
            f = lambda n, items: (json.dump(dict(items=items), open(os.path.join(t, n), "w")), os.path.join(t, n))[1]
            one = [dict(name="x", kind="axiom", statement="s")]
            p1, p2 = f("1.json", one), f("2.json", one + [dict(name="y", kind="axiom", statement="s")])
            self.assertEqual(ms.main(["diff", p1, p1, "-o", os.path.join(t, "o.json"), "--fail-on-change"]), 0)
            self.assertEqual(ms.main(["diff", p1, p2, "-o", os.path.join(t, "o.json"), "--fail-on-change"]), 1)


if __name__ == "__main__":
    unittest.main()
