# megatheorem-scout (v0)

Static ledger of PaperLib `megatheorem` / `axiom` declarations in
google-deepmind/formal-papers, plus ranked **candidate** upstream declarations
(Mathlib, TauCeti, …) that a human might use to discharge them.

- One file, `megatheorem_scout.py`. Python ≥ 3.9, standard library only, Apache-2.0.
  It can be vendored the same way literature-links is, under `scripts/third_party/`.
- No Lean build and no elaboration. Everything is parsed with regexes from source.
- It never says a megatheorem is discharged. A candidate means the statements look similar
  to the scorer, and nothing more. Confirming one takes a Lean build.

## Usage

    python3 megatheorem_scout.py ledger /path/to/formal-papers -o ledger.json --md ledger.md
    python3 megatheorem_scout.py scout ledger.json \
        mathlib=/path/.lake/packages/mathlib/Mathlib TauCeti=/path/TauCeti \
        --cache index.json -o scout.json --md scout.md

Ledger record: kind, name (with namespace), file:line, module, full statement split
into hypotheses and conclusion, docstring, reference (the docstring `Reference:` line,
any DOIs/arXiv ids, and citations from the paired annotations `.jsonl` when present;
when there is no `Reference:` line, a heuristic `prose` list (year-bearing parentheticals, `Citation:`
sentences) and italic `titles` pulled from running prose, which can include false positives),
the number of `@[megatheorem_corollary]` tags in the same file, and the other corollary
files that mention the megatheorem by name.

Scorer: adapted from merge-kit's `[reuse]` check, which uses idf-weighted identifier
overlap plus name tokens. Here it is re-weighted for discharge:
0.55 × conclusion coverage + 0.35 × hypothesis coverage + 0.10 × name overlap.
`exact-concl` means the normalised conclusion text is identical. Hypotheses are not compared
in that test.

## Tests

    python3 -I tests/test_scout.py

## Known limits (v0)

- The parse is lexical. Notation, `variable` binders and `open` namespaces are not resolved.
- Similarity is token overlap, not unification. Recall and precision are unmeasured.
- Dependents are counted only through `@[megatheorem_corollary]` files that mention the
  name. Transitive `#print axioms` reach needs a build.

## Candidate `flags`
Each candidate carries `flags` (list). Penalties multiply the score: `iff-mismatch` ×0.8 (conclusion is an iff and the megatheorem's isn't, or vice versa), `negation-mismatch` ×0.6 (`¬`/`≠` on one side only), `special-case-literals` ×0.8 (candidate has numeric literals the megatheorem lacks; `0` and `1` are ignored). Exact-conclusion matches are exempt. Flags are shape heuristics, not proofs; a flagged candidate is demoted, never hidden.

## CI / scripting

- `-o -` writes JSON to stdout (summary goes to stderr).
- `scout ... --fail-on-ask N` exits 1 if more than N items have an `ask`-tier top candidate.
- `diff old.json new.json [--fail-on-change]` compares two ledgers by item name (added, removed,
  kind changed, statement changed; whitespace-normalised). Use it across Mathlib/Lean version bumps.
  Limitation: renamed declarations show as removed+added.
- `--version`.
