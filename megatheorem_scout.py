#!/usr/bin/env python3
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
"""megatheorem-scout: static ledger of PaperLib megatheorems/axioms, plus ranked
*candidate* upstream declarations that might discharge them.

Standard library only, Python >= 3.10, no Lean build. Everything is regex-level parsing,
so every candidate is a lead for a human to check, never a claim of discharge.
Output is deterministic: the same checkout gives byte-identical JSON and Markdown.

  megatheorem_scout.py ledger PAPERLIB_ROOT -o ledger.json [--md ledger.md]
  megatheorem_scout.py resolve ledger.json [AXIOM_OR_NAME ...]   (or names on stdin)
  megatheorem_scout.py diff old.json new.json [--fail-on-change]
  megatheorem_scout.py scout ledger.json UPSTREAM_DIR... -o scout.json [--md scout.md]

PAPERLIB_ROOT is the formal-papers checkout (the directory holding `PaperLib/`).
UPSTREAM_DIR is any Lean source tree (e.g. .lake/packages/mathlib); prefix with
`label=` to name it (`mathlib=/path/to/mathlib`).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
import time

__version__ = "0.2.1"

# ---------------------------------------------------------------- lexing helpers

TOK_RE = re.compile(r"[A-Za-z_α-ωΑ-Ωℕℤℚℝℂ𝕜][\w'.₀-₉!?ℕℤℚℝℂ]*|[^\s\w]")
LEAN_KW = set("""fun λ ∀ ∃ forall exists let have show from by at with in if then else match do
theorem lemma def Type Prop Sort _ := : ( ) [ ] { } ⦃ ⦄ , → ↔ ∧ ∨ ¬ = ≠ ≤ < ≥ > . · ∘ True False
noncomputable private protected open where""".split())
VAR_RE = re.compile(r"^([a-zα-ωA-Z𝕜𝔽]|h\w*)[₀-₉'0-9]*$")
STOP = {"of", "the", "and", "is", "to", "a", "an", "in", "on", "for"}

DECL_HEAD = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public|meta|unsafe)\s+)*"
    r"(megatheorem|axiom|theorem|lemma)\s+([^\s:(\[{]+)")
NS_RE = re.compile(r"^(namespace|section|end)\b\s*([\w.'?!₀-₉]*)")
STOP_LINE = re.compile(
    r"^(?:/-|@\[|namespace\b|section\b|end\b|open\b|variable\b|#|"
    r"(?:(?:private|protected|noncomputable|public|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|megatheorem|example)\b)")

_CMT_RE = re.compile(r"/-|-/|--|\n")


def strip_comments(text):
  """Blank out `--` and nested `/- -/` comments, keeping newlines. Token-jump scanner."""
  out, pos, depth, n = [], 0, 0, len(text)
  for m in _CMT_RE.finditer(text):
    if m.start() < pos:
      continue
    t = m.group()
    if depth == 0:
      if t == "/-":
        out.append(text[pos:m.start()])
        depth = 1
        pos = m.end()
      elif t == "--":
        out.append(text[pos:m.start()])
        j = text.find("\n", m.end())
        pos = n if j < 0 else j
    else:
      if t == "/-":
        depth += 1
      elif t == "-/":
        depth -= 1
      elif t == "\n":
        out.append("\n")
      pos = m.end()
  if depth == 0:
    out.append(text[pos:])
  return "".join(out)


def split_sig(sig):
  """`binders : concl` -> (binders, concl), splitting at the first depth-0 ':'."""
  depth = 0
  for i, c in enumerate(sig):
    if c in "([{⦃⟨":
      depth += 1
    elif c in ")]}⦄⟩":
      depth -= 1
    elif c == ":" and depth == 0 and sig[i + 1:i + 2] != "=":
      return sig[:i].strip(), sig[i + 1:].strip()
  return "", sig.strip()


def ident_tokens(text):
  text = text.replace("_root_.", "")
  toks = [t for t in TOK_RE.findall(text) if t not in LEAN_KW]
  return ({t.split(".")[-1] for t in toks if t[0].isalpha() and len(t) > 1 and not VAR_RE.match(t)} |
          {t for t in toks if "." in t and t[0].isupper()}) - {""}


def name_tokens(name):
  out = []
  for part in re.split(r"[._]", name):
    out += [w.lower() for w in re.findall(r"[A-Z]?[a-z0-9]+|[A-Z]+(?![a-z])", part)]
  return [w for w in out if w not in STOP and len(w) > 1]


def norm_stmt(text):
  """Statement text up to renaming of variables and of the concrete number field."""
  s = re.sub(r"\s+", " ", text).strip()
  s = re.sub(r"(?<![\w.])([a-zα-ωA-Z𝕜]|h\w*)[₀-₉'0-9]*(?![\w])", "_", s)
  s = re.sub(r"[ℚℝℂ]", "_", s)
  return s.replace("( ", "(").replace(" )", ")")


# ---------------------------------------------------------------- declaration scan


def scan_decls(text, kinds):
  """Yield dicts {kind,name,full,line,sig,doc} for top-level declarations of `kinds`.

    Signature = text after the name up to `:=`, `where`, `|`, or the next command line.
    """
  lines = text.splitlines()
  ns, doc, i, in_doc = [], None, 0, None
  clean = strip_comments(text).splitlines()
  while i < len(lines):
    raw = lines[i]
    s = raw.strip()
    if s.startswith("/--"):
      buf, j = [raw], i
      while "-/" not in lines[j][(3 if j == i else 0):] and j + 1 < len(lines):
        j += 1
        buf.append(lines[j])
      doc = (" ".join(x.strip() for x in buf)[3:].rsplit("-/", 1)[0]).strip()
      i = j + 1
      continue
    c = clean[i] if i < len(clean) else ""
    m = NS_RE.match(c)
    if m:
      kw, nm = m.groups()
      if kw == "namespace":
        ns.append(("ns", nm))
      elif kw == "section":
        ns.append(("sec", nm))
      elif ns:
        ns.pop()
      doc = None
      i += 1
      continue
    m = DECL_HEAD.match(c)
    if m and m.group(1) in kinds:
      kind, name = m.group(1), m.group(2)
      rest = c[m.end():]
      if name.endswith(".") and rest.startswith("{"):  # `name.{u v}`: explicit universe list
        name, rest = name[:-1], rest[rest.find("}") + 1:] if "}" in rest else rest
      sig_parts, j = [rest], i
      while j + 1 < len(clean) and j - i < 60:
        joined = " ".join(sig_parts)
        if ":=" in joined or re.search(r"\swhere\b|^\s*\|", joined):
          break
        nxt = clean[j + 1]
        if not nxt.strip() or (nxt and not nxt[0].isspace() and STOP_LINE.match(nxt)):
          break
        j += 1
        sig_parts.append(nxt)
      sig = " ".join(" ".join(sig_parts).split(":=")[0].split())
      sig = re.split(r"\swhere\b", sig)[0].strip()
      pfx = ".".join(n for t, n in ns if t == "ns" and n)
      full = name[7:] if name.startswith("_root_.") else (f"{pfx}.{name}" if pfx else name)
      attrs = c[:m.start(1)]
      yield dict(kind=kind,
                 name=name,
                 full=full,
                 line=i + 1,
                 sig=sig,
                 doc=doc,
                 private="private" in attrs,
                 attrs=attrs.strip())
      doc = None
      i = j + 1
      continue
    if s and not s.startswith("@["):
      doc = None
    i += 1


# ---------------------------------------------------------------- ledger

REF_RE = re.compile(r"(?:Reference|Ref\.?|References|Source)s?\s*:\s*(.+)$", re.I)
DOI_RE = re.compile(r"\b10\.\d{4,9}/[^\s,;)]+")
ARXIV_RE = re.compile(r"arXiv\s*:?\s*(\d{4}\.\d{4,5}|[a-z\-]+/\d{7})", re.I)

YEAR_RE = re.compile(r"\b(1[6-9]\d\d|20[0-3]\d)\b")
CITE_RE = re.compile(r"Citation\s*:\s*(.+?)(?:\n\n|$)", re.S)
ITALIC_RE = re.compile(r"(?<!\*)\*([^*\n]{8,200})\*(?!\*)")
PAREN_RE = re.compile(r"\(([^()]{6,300})\)")


def _balanced_parens(text, lo=6, hi=400):
  """Top-level parenthetical spans (nesting-aware, so '(Au, *T*, J **1** (1981), 3-4)' survives)."""
  out, depth, start = [], 0, 0
  for i, ch in enumerate(text):
    if ch == "(":
      if depth == 0:
        start = i + 1
      depth += 1
    elif ch == ")" and depth:
      depth -= 1
      if depth == 0 and lo <= i - start <= hi:
        out.append(text[start:i])
  return out


def prose_refs(doc):
  """Heuristic citations from running prose: 'Citation: ...' sentences and parentheticals that
    contain a year plus an author-like capitalised word or an italic title. Returns
    (citations, titles); both lists of strings, best-effort, may include false positives."""
  cites = []
  for m in CITE_RE.finditer(doc):
    cites.append(" ".join(m.group(1).split())[:300])
  for t in _balanced_parens(doc):
    if YEAR_RE.search(t) and (ITALIC_RE.search(t) or re.search(r"\b[A-Z][a-z]{2,}", t)):
      t = " ".join(t.split())
      if t not in cites:
        cites.append(t)
  titles = [" ".join(x.split()) for x in ITALIC_RE.findall(doc) if not re.search(r"[`$]", x)]
  return cites[:5], sorted(set(titles))[:5]


def paper_ref(doc, ann):
  ref = {}
  if doc:
    m = REF_RE.search(doc)
    if m:
      ref["docstring"] = m.group(1).strip()
    dois = [x.rstrip(".") for x in DOI_RE.findall(doc)]
    if dois:
      ref["doi"] = sorted(set(dois))
    ax = ARXIV_RE.findall(doc)
    if ax:
      ref["arxiv"] = sorted(set(ax))
    if "docstring" not in ref:
      cites, titles = prose_refs(doc)
      if cites:
        ref["prose"] = cites
      if titles:
        ref["titles"] = titles
  if ann:
    ref["annotations"] = ann
  return ref


def _as_list(v):
  return v if isinstance(v, list) else [] if v is None else [v]


def load_annotations(root, rel_lean):
  """Records of the paired literature-links companion `annotations/<module>.jsonl`, or None
    when the file is absent. Malformed lines are skipped."""
  p = os.path.join(root, "annotations", os.path.splitext(rel_lean)[0] + ".jsonl")
  if not os.path.isfile(p):
    return None
  recs = []
  try:
    with open(p, encoding="utf-8", errors="replace") as fh:
      for line in fh:
        try:
          rec = json.loads(line)
        except ValueError:
          continue
        if isinstance(rec, dict):
          recs.append(rec)
  except OSError:
    return None
  return recs


def annotation_refs(recs, full, short=None):
  """Sources cited for one declaration. In the literature-links schema `subject` and `object`
    are lists; a record applies when one of its objects names the declaration (the companion
    may write the name with or without the leading `PaperLib.`). Returns a list of
    {uri, title, doi, year, role, relation}, de-duplicated, in file order."""
  want = {full, full.removeprefix("PaperLib."), "PaperLib." + full}
  out = []
  for rec in recs or []:
    decls = {(o.get("location") or {}).get("declaration")
             for o in _as_list(rec.get("object"))
             if isinstance(o, dict)}
    if not (want & decls):
      continue
    for subj in _as_list(rec.get("subject")):
      if not isinstance(subj, dict):
        continue
      cit = subj.get("citation") if isinstance(subj.get("citation"), dict) else {}
      year = None
      try:
        year = cit["issued"]["date-parts"][0][0]
      except (KeyError, IndexError, TypeError):
        pass
      item = {
          k: v
          for k, v in (("uri", subj.get("uri")), ("title", cit.get("title")), ("doi", cit.get("DOI")),
                       ("year", year), ("role", subj.get("role")), ("relation", rec.get("relation")))
          if v
      }
      if item and item not in out:
        out.append(item)
  return out


def git_revision(root):
  """HEAD commit of a checkout, read from `.git` without running git. None if unknown."""
  try:
    g = os.path.join(root, ".git")
    if os.path.isfile(g):  # worktree / submodule: `gitdir: <path>`
      with open(g, encoding="utf-8") as fh:
        g = os.path.join(root, fh.read().split(":", 1)[1].strip())
    with open(os.path.join(g, "HEAD"), encoding="utf-8") as fh:
      head = fh.read().strip()
    if not head.startswith("ref:"):
      return head
    ref = head.split(None, 1)[1]
    common = g
    if os.path.isfile(os.path.join(g, "commondir")):
      with open(os.path.join(g, "commondir"), encoding="utf-8") as fh:
        common = os.path.join(g, fh.read().strip())
    for base in (g, common):
      if os.path.isfile(os.path.join(base, ref)):
        with open(os.path.join(base, ref), encoding="utf-8") as fh:
          return fh.read().strip()
    with open(os.path.join(common, "packed-refs"), encoding="utf-8") as fh:
      for line in fh:
        if line.rstrip().endswith(" " + ref):
          return line.split()[0]
  except (OSError, IndexError):
    pass
  return None


def manifest_pins(root):
  """{package: {rev, inputRev, url}} from `lake-manifest.json`: the upstream revisions this
    checkout is pinned to, i.e. the ones a scout run should index."""
  try:
    with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as fh:
      man = json.load(fh)
    return {
        p["name"]: {
            k: p[k] for k in ("rev", "inputRev", "url") if p.get(k)
        } for p in man.get("packages", []) if isinstance(p, dict) and p.get("name")
    }
  except (OSError, ValueError, TypeError, AttributeError):
    return {}


def kernel_axiom_name(module, full):
  """Name `#print axioms` / `lake exe axioms` reports for a megatheorem: the private axiom
    `_private.<Module>.0.<Theorem>.megatheoremAx` (same format as upstream's
    `lean_source.make_megatheorem_axiom_name`)."""
  clean = lambda t: t.strip().replace("«", "").replace("»", "")
  return f"_private.{clean(module)}.0.{clean(full)}.megatheoremAx"


def iter_lean(root):
  for dp, dn, fn in os.walk(root):
    dn[:] = sorted(d for d in dn if not d.startswith("."))  # sorted: deterministic order
    for f in sorted(fn):
      if f.endswith(".lean"):
        yield os.path.join(dp, f)


def build_ledger(root, sub="PaperLib", skip_meta=True):
  base = os.path.join(root, sub)
  items, corollary_files, nfiles = [], {}, 0
  t0 = time.time()
  for path in iter_lean(base):
    nfiles += 1
    rel = os.path.relpath(path, root).replace(os.sep, "/")
    if skip_meta and rel.startswith(sub + "/Meta/"):
      continue
    with open(path, "rb") as fh:
      data = fh.read()
    has_mt, has_ax = b"megatheorem" in data, b"axiom " in data
    if not (has_mt or has_ax):
      continue
    text = data.decode("utf-8", "replace")
    if b"megatheorem_corollary" in data:
      corollary_files[rel] = (set(re.findall(r"[\w'.!?₀-₉]+", text)),
                              len(re.findall(r"@\[[^\]]*\bmegatheorem_corollary\b", text)))
    recs, loaded = None, False
    module = os.path.splitext(rel)[0].replace("/", ".")
    for d in scan_decls(text, {"megatheorem", "axiom"}):
      if not loaded:
        recs, loaded = load_annotations(root, rel), True
      binders, concl = split_sig(d["sig"])
      items.append(
          dict(kind=d["kind"],
               name=d["full"],
               short=d["name"],
               file=rel,
               line=d["line"],
               module=module,
               kernel_axiom=kernel_axiom_name(module, d["full"]) if d["kind"] == "megatheorem" else None,
               statement=d["sig"],
               hypotheses=binders,
               conclusion=concl,
               private=d["private"],
               doc=d["doc"],
               ref=paper_ref(d["doc"], annotation_refs(recs, d["full"], d["name"])),
               annotation_file=recs is not None))
  items.sort(key=lambda i: (i["file"], i["line"], i["name"]))
  # dependents: @[megatheorem_corollary] files that mention the megatheorem's short name
  for it in items:
    sh = it["short"]

    def mentions(toks):
      return sh in toks or any(t.endswith("." + sh) for t in toks if sh in t)

    hits = [(f, n) for f, (toks, n) in corollary_files.items() if f != it["file"] and mentions(toks)]
    same = corollary_files.get(it["file"])
    it["corollary_tags_same_file"] = same[1] if same else 0
    it["corollary_files_elsewhere"] = sorted(f for f, _ in hits)
  print(f"scanned {nfiles} files in {time.time() - t0:.1f}s", file=sys.stderr)
  return dict(tool="megatheorem-scout",
              version=__version__,
              revision=git_revision(root),
              pins=manifest_pins(root),
              files_scanned=nfiles,
              counts=dict(megatheorem=sum(i["kind"] == "megatheorem" for i in items),
                          axiom=sum(i["kind"] == "axiom" for i in items)),
              items=items)


def ledger_md(led):
  out = [
      f"# PaperLib megatheorem / axiom ledger", "",
      f"{led['counts']['megatheorem']} megatheorems, {led['counts']['axiom']} plain axioms, "
      f"{led['files_scanned']} files scanned" +
      (f" at `{led['revision'][:12]}`" if led.get("revision") else "") + ". Static parse, no build.", ""
  ]
  for it in sorted(led["items"], key=lambda x: (x["kind"], x["file"], x["line"])):
    ann = "; ".join(a.get("title") or a.get("uri", "") for a in it["ref"].get("annotations", []))
    ref = it["ref"].get("docstring") or ann or ", ".join(it["ref"].get("doi", [])) or "(no reference found)"
    out += [
        f"## `{it['name']}` ({it['kind']})", f"- `{it['file']}:{it['line']}`",
        *([f"- kernel axiom: `{it['kernel_axiom']}`"] if it.get("kernel_axiom") else []),
        f"- statement: `{it['statement'][:600]}`", f"- ref: {ref[:300]}",
        f"- corollary tags in file: {it['corollary_tags_same_file']}; "
        f"other corollary files mentioning it: {len(it['corollary_files_elsewhere'])}", ""
    ]
  return "\n".join(out)


# ---------------------------------------------------------------- upstream index + scorer


class Index:

  def __init__(self):
    self.rows = []  # (full, label, relfile, line, kind, stmt)
    self.by_ctok, self.by_ntok, self.exact = {}, {}, {}

  def add_tree(self, label, root):
    for path in iter_lean(root):
      rel = os.path.relpath(path, root)
      try:
        with open(path, encoding="utf-8", errors="replace") as fh:
          text = fh.read()
      except OSError:
        continue
      if "theorem" not in text and "lemma" not in text:
        continue
      for d in scan_decls(text, {"theorem", "lemma"}):
        if d["private"] or not d["sig"]:
          continue
        self.rows.append((d["full"], label, rel.replace(os.sep, "/"), d["line"], d["kind"], d["sig"]))

  def finish(self):
    for i, r in enumerate(self.rows):
      for t in ident_tokens(r[5]):
        self.by_ctok.setdefault(t, []).append(i)
      for t in set(name_tokens(r[0])):
        self.by_ntok.setdefault(t, []).append(i)
      if len(r[5]) >= 12:
        self.exact.setdefault(norm_stmt(split_sig(r[5])[1]), []).append(i)
    return self

  def idf(self, table, t):
    return math.log(1 + len(self.rows) / (1 + len(table.get(t, ()))))


def shape(concl):
  """Cheap logical-shape flags of a conclusion: iff / negation / numeric-literal set.
    Used to demote candidates that share vocabulary but say a different thing
    (restatements as iff, negations/counterexamples, special cases)."""
  c = concl.strip()
  neg = c.startswith("¬") or c.startswith("Not ") or bool(re.search(r"(^|[\s(])¬", c)) or "≠" in c
  return dict(iff="↔" in c, neg=neg, nums=frozenset(re.findall(r"(?<![\w.])\d+(?![\w.])", c)) -
              {"0", "1"})  # 0/1 are structural (≠ 0, 1 / x), not specialisations


def shape_penalty(q, c):
  """Return (multiplier, flags) comparing megatheorem conclusion shape q vs candidate c."""
  m, flags = 1.0, []
  if c["iff"] != q["iff"]:
    m *= 0.8
    flags.append("iff-mismatch")
  if c["neg"] != q["neg"]:
    m *= 0.6
    flags.append("negation-mismatch")
  if c["nums"] - q["nums"]:
    m *= 0.8
    flags.append("special-case-literals")
  return m, flags


def _cov(idx, q, cand):
  # tokens absent upstream (PaperLib-local definitions) keep max idf: they are unmatched
  # fsum: the result must not depend on set iteration order (hash randomisation).
  w = math.fsum(idx.idf(idx.by_ctok, t) for t in q)
  return (math.fsum(idx.idf(idx.by_ctok, t) for t in q & cand) / w) if w else None


def vocab_coverage(idx, item):
  """idf-weighted share of the statement's identifiers that exist anywhere upstream.
    Low = the megatheorem is phrased in PaperLib-only vocabulary, so no upstream lemma
    can match it textually (it would first need its definitions upstreamed)."""
  toks = ident_tokens(item["statement"])
  w = math.fsum(idx.idf(idx.by_ctok, t) for t in toks)
  return round(math.fsum(idx.idf(idx.by_ctok, t) for t in toks if t in idx.by_ctok) / w, 3) if w else 0.0


def score_candidates(idx, item, limit=5, pool_cap=20000):
  """Rank upstream declarations for one megatheorem.

    Adapted from merge-kit's [reuse] check (idf-weighted identifier overlap + name tokens),
    re-weighted for *discharge*: a candidate must cover what the megatheorem concludes AND
    the concepts in its hypotheses, otherwise any lemma ending in `Group.IsSolvable G`
    looks like a hit.

      score = 0.55 * conclusion coverage + 0.35 * hypothesis coverage + 0.10 * name overlap

    (coverage = idf-weighted fraction of the megatheorem's identifiers present in the
    candidate statement; missing parts are renormalised away). Tiers:
      exact-concl : normalised conclusion text identical (hypotheses NOT compared)
      ask >= 0.80, maybe >= 0.55, else weak.
    Scores are lexical similarity, never evidence of a proof.
    """
  concl_t = ident_tokens(item["conclusion"])
  hyp_t = ident_tokens(item["hypotheses"]) - concl_t
  ntoks = {t for t in name_tokens(item["short"]) if t in idx.by_ntok}
  exact = set(idx.exact.get(norm_stmt(item["conclusion"]), [])[:50]) if len(
      item["conclusion"]) >= 12 else set()
  pool = set(exact)
  for t in sorted((concl_t | hyp_t) & idx.by_ctok.keys(), key=lambda t: (len(idx.by_ctok[t]), t))[:4]:
    if len(idx.by_ctok[t]) < pool_cap:
      pool.update(idx.by_ctok[t])
  for t in sorted(ntoks, key=lambda t: (len(idx.by_ntok[t]), t))[:2]:
    if len(idx.by_ntok[t]) < pool_cap:
      pool.update(idx.by_ntok[t])
  qshape = shape(item["conclusion"])
  out = []
  for i in pool:
    r = idx.rows[i]
    rc = ident_tokens(r[5])
    rn = set(name_tokens(r[0]))
    shared = ((concl_t | hyp_t) & rc) | (ntoks & rn)
    if i not in exact and not any(
        len(idx.by_ctok.get(t, ())) < 3000 or len(idx.by_ntok.get(t, ())) < 3000 for t in shared):
      continue  # only very common tokens in common: not evidence
    parts = [(0.55, 1.0 if i in exact else _cov(idx, concl_t, rc)), (0.35, _cov(idx, hyp_t, rc))]
    wn = math.fsum(idx.idf(idx.by_ntok, t) for t in ntoks)
    parts.append((0.10, (math.fsum(idx.idf(idx.by_ntok, t) for t in ntoks & rn) / wn) if wn else None))
    stmt_known = any(v is not None for _, v in parts[:2])
    parts = [(w, v) for w, v in parts if v is not None]
    s = sum(w * v for w, v in parts) / (sum(w for w, _ in parts) or 1.0)
    mult, flags = (1.0, []) if i in exact else shape_penalty(qshape, shape(split_sig(r[5])[1]))
    s *= mult
    tier = "ask" if s >= 0.80 else "maybe" if s >= 0.55 else "weak"
    if not stmt_known:  # statement has no identifiers (pure arithmetic): name match only
      s, tier = 0.5 * s, "name-only"
    if i in exact:
      tier = "exact-concl/" + tier
    out.append((s, tier, i, flags))
  out.sort(key=lambda x: (-x[0], idx.rows[x[2]][0], idx.rows[x[2]][2], idx.rows[x[2]][3]))  # ties: by name
  return [
      dict(score=round(s, 3),
           tier=tier,
           flags=flags,
           name=idx.rows[i][0],
           source=idx.rows[i][1],
           file=idx.rows[i][2],
           line=idx.rows[i][3],
           statement=idx.rows[i][5][:500]) for s, tier, i, flags in out[:limit]
  ]


def run_scout(led, trees, kinds=("megatheorem",), limit=5, cache=None):
  t0 = time.time()
  idx = Index()
  key = [[l, os.path.abspath(r)] for l, r in trees]
  if cache and os.path.exists(cache):
    with open(cache, encoding="utf-8") as fh:
      c = json.load(fh)
    if c.get("trees") == key and c.get("version") == __version__:
      idx.rows = [tuple(r) for r in c["rows"]]
  if not idx.rows:
    for label, root in trees:
      idx.add_tree(label, root)
    if cache:
      with open(cache, "w", encoding="utf-8") as fh:
        json.dump(dict(version=__version__, trees=key, rows=idx.rows), fh, ensure_ascii=False)
  idx.finish()
  t1 = time.time()
  res = []
  for it in led["items"]:
    if it["kind"] not in kinds:
      continue
    res.append(
        dict(name=it["name"],
             file=it["file"],
             line=it["line"],
             statement=it["statement"],
             upstream_vocab=vocab_coverage(idx, it),
             candidates=score_candidates(idx, it, limit)))
  tiers = {}
  for r in res:
    top = r["candidates"][0]["tier"] if r["candidates"] else "none"
    tiers[top] = tiers.get(top, 0) + 1
  tiers = dict(sorted(tiers.items()))
  print(f"indexed in {t1 - t0:.1f}s, scored in {time.time() - t1:.1f}s", file=sys.stderr)
  return dict(tool="megatheorem-scout",
              version=__version__,
              disclaimer=("Candidates are lexical similarity leads. None is claimed to discharge anything; "
                          "each needs a human and a Lean build to confirm."),
              ledger_revision=led.get("revision"),
              pins=led.get("pins", {}),
              upstream=[
                  dict(label=l, revision=git_revision(r) or git_revision(os.path.dirname(os.path.abspath(r))))
                  for l, r in trees
              ],
              index_rows=len(idx.rows),
              top_tier_counts=tiers,
              results=res)


def scout_md(sc):
  out = [
      "# Megatheorem discharge candidates", "", f"> {sc['disclaimer']}", "",
      f"Index: {sc['index_rows']} upstream theorem/lemma statements "
      f"({', '.join(u['label'] for u in sc['upstream'])}). Top-tier counts: {sc['top_tier_counts']}.", ""
  ]
  for r in sorted(sc["results"],
                  key=lambda r: (-(r["candidates"][0]["score"] if r["candidates"] else 0), r["name"])):
    out += [
        f"## `{r['name']}` — `{r['file']}:{r['line']}`", f"`{r['statement'][:400]}`",
        f"upstream vocabulary coverage: {r['upstream_vocab']}", ""
    ]
    for c in r["candidates"]:
      out.append(f"- {c['score']:.2f} [{c['tier']}] `{c['name']}` ({c['source']} `{c['file']}:{c['line']}`): "
                 f"`{c['statement'][:200]}`")
    out.append("")
  return "\n".join(out)


def diff_ledgers(old, new):
  """Compare two ledgers by item name: added, removed, kind-changed, statement-changed."""
  o = {i["name"]: i for i in old["items"]}
  n = {i["name"]: i for i in new["items"]}
  norm = lambda t: " ".join((t or "").split())
  return dict(added=sorted(set(n) - set(o)),
              removed=sorted(set(o) - set(n)),
              kind_changed=sorted(k for k in set(o) & set(n) if o[k]["kind"] != n[k]["kind"]),
              statement_changed=sorted(
                  k for k in set(o) & set(n) if norm(o[k]["statement"]) != norm(n[k]["statement"])))


def resolve_names(led, names):
  """Map axiom names as printed by `#print axioms` / `lake exe axioms` (or plain megatheorem
    names) to ledger records. Standard Lean axioms are reported as such. A name that is only
    the tail of a qualified name (`foo` for `A.B.foo`) resolves when exactly one megatheorem
    ends with it, and is `ambiguous` (with the candidates) otherwise. Anything else is
    `unknown`. This is the join a downstream auditor needs to turn an axiom footprint into
    'which published theorem, stated where, cited how'."""
  std = {"propext", "Classical.choice", "Quot.sound"}
  by = {}
  for it in led["items"]:
    for k in (it.get("kernel_axiom"), it["name"]):
      if k:
        by.setdefault(k, it)

  def by_suffix(n):
    return sorted((i for i in led["items"] if i["name"].endswith("." + n)), key=lambda i: i["name"])

  out = []
  for raw in names:
    n = raw.strip().strip(",[]'\"`")
    if not n:
      continue
    it = by.get(n) or by.get(n.removesuffix(".megatheoremAx"))
    if it is None and n.startswith("_private.") and ".0." in n:
      it = by.get(n.split(".0.", 1)[1].removesuffix(".megatheoremAx"))
    if n in std:
      out.append(dict(query=n, status="standard"))
    elif it is None and len(tails := by_suffix(n)) != 1:
      out.append(
          dict(query=n, status="ambiguous", candidates=[i["name"] for i in tails]
              ) if tails else dict(query=n, status="unknown"))
    else:
      it = it or tails[0]
      out.append(
          dict(query=n,
               status="megatheorem" if it["kind"] == "megatheorem" else it["kind"],
               name=it["name"],
               file=it["file"],
               line=it["line"],
               kernel_axiom=it.get("kernel_axiom"),
               statement=it["statement"],
               ref=it["ref"]))
  return out


def _load(path):
  with open(path, encoding="utf-8") as fh:
    return json.load(fh)


def _write(text, path):
  with open(path, "w", encoding="utf-8", newline="\n") as fh:
    fh.write(text if text.endswith("\n") else text + "\n")


def _dump(obj, path):
  text = json.dumps(obj, indent=1, ensure_ascii=False) + "\n"
  if path == "-":
    sys.stdout.write(text)
  else:
    _write(text, path)


# ---------------------------------------------------------------- CLI


def main(argv=None):
  ap = argparse.ArgumentParser(prog="megatheorem-scout", description=__doc__.split("\n")[0])
  ap.add_argument("--version", action="version", version=f"megatheorem-scout {__version__}")
  sp = ap.add_subparsers(dest="cmd", required=True)
  a = sp.add_parser("ledger", help="list every megatheorem (and raw axiom) under PaperLib/")
  a.add_argument("root", help="formal-papers checkout (the directory holding PaperLib/)")
  a.add_argument("-o", required=True, metavar="FILE", help="JSON output file, or - for stdout")
  a.add_argument("--md", metavar="FILE", help="also write a Markdown rendering")
  a.add_argument("--sub", default="PaperLib", help="library directory under ROOT (default: PaperLib)")
  b = sp.add_parser("scout", help="experimental: rank upstream statements similar to each megatheorem")
  b.add_argument("ledger", help="ledger JSON written by `ledger`")
  b.add_argument("trees", nargs="+", metavar="[LABEL=]DIR", help="Lean source tree(s) to index")
  b.add_argument("-o", required=True, metavar="FILE", help="JSON output file, or - for stdout")
  b.add_argument("--md", metavar="FILE", help="also write a Markdown rendering")
  b.add_argument("--limit", type=int, default=5, help="candidates kept per megatheorem (default: 5)")
  b.add_argument("--include-axioms", action="store_true", help="also score raw `axiom` declarations")
  b.add_argument("--cache", help="JSON file caching the upstream declaration index")
  b.add_argument("--fail-on-ask",
                 type=int,
                 metavar="N",
                 help="exit 1 if more than N items have an 'ask'-tier top candidate")
  c = sp.add_parser("diff", help="compare two ledgers (e.g. across a Mathlib/Lean bump)")
  c.add_argument("old", help="ledger JSON (before)")
  c.add_argument("new", help="ledger JSON (after)")
  c.add_argument("-o", default="-", metavar="FILE", help="JSON output file (default: stdout)")
  c.add_argument("--fail-on-change", action="store_true", help="exit 1 if anything was added/removed/changed")
  r = sp.add_parser("resolve",
                    help="map axiom names (from `#print axioms` / `lake exe axioms`) to megatheorems")
  r.add_argument("ledger", help="ledger JSON written by `ledger`")
  r.add_argument("names", nargs="*", help="axiom or megatheorem names; read from stdin if omitted")
  r.add_argument("-o", default="-", metavar="FILE", help="JSON output file (default: stdout)")
  r.add_argument("--fail-on-unknown",
                 action="store_true",
                 help="exit 1 if a name is neither standard nor in the ledger")
  ns = ap.parse_args(argv)
  if ns.cmd == "diff":
    d = diff_ledgers(_load(ns.old), _load(ns.new))
    _dump(d, ns.o)
    print({k: len(v) for k, v in d.items()}, file=sys.stderr)
    return 1 if ns.fail_on_change and any(d.values()) else 0
  if ns.cmd == "resolve":
    names = ns.names or re.split(r"[\s,]+", sys.stdin.read())
    res = resolve_names(_load(ns.ledger), names)
    _dump(res, ns.o)
    return 1 if ns.fail_on_unknown and any(x["status"] == "unknown" for x in res) else 0
  if ns.cmd == "ledger":
    if not os.path.isdir(os.path.join(ns.root, ns.sub)):
      print(f"error: no {ns.sub}/ directory under {ns.root}", file=sys.stderr)
      return 2
    led = build_ledger(ns.root, ns.sub)
    _dump(led, ns.o)
    if ns.md:
      _write(ledger_md(led), ns.md)
    print(f"{led['counts']} from {led['files_scanned']} files", file=sys.stderr)
  else:
    led = _load(ns.ledger)
    trees = [(t.split("=", 1) if "=" in t else (os.path.basename(t.rstrip("/")), t)) for t in ns.trees]
    sc = run_scout(led, trees, ("megatheorem", "axiom") if ns.include_axioms else ("megatheorem",), ns.limit,
                   ns.cache)
    _dump(sc, ns.o)
    if ns.md:
      _write(scout_md(sc), ns.md)
    print(f"{len(sc['results'])} scored against {sc['index_rows']} rows; tiers {sc['top_tier_counts']}",
          file=sys.stderr)
    if ns.fail_on_ask is not None:
      n_ask = sum(v for k, v in sc["top_tier_counts"].items() if k.endswith("ask"))
      return 1 if n_ask > ns.fail_on_ask else 0
  return 0


if __name__ == "__main__":
  sys.exit(main())
