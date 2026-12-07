> **Archived (2026-12-07).** Superseded by `megatheorem_report.py`, proposed for google-deepmind/formal-papers `scripts/` (review branch: https://github.com/weiscadence/formal-papers/tree/review/megatheorem-report). Kept read-only for reference.

# megatheorem-scout

A static ledger of the `megatheorem` declarations in
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) `PaperLib`,
a resolver from `#print axioms` names back to those declarations, a ledger diff, and an
experimental search for upstream theorems with a similar statement.

- Two files: `megatheorem_scout.py` and `test_megatheorem_scout.py`. Python >= 3.10, standard
  library only, Apache-2.0. They are written to sit in `scripts/` of formal-papers unchanged.
- No Lean build, no elaboration, no network, no `git` subprocess. Source is read as text.
- Output is deterministic. Two runs on the same checkout, on any machine, write byte-identical
  JSON and Markdown (no timestamps, timings or absolute paths; timings go to stderr).
- It never says a megatheorem is discharged.

## Usage

    python3 megatheorem_scout.py ledger /path/to/formal-papers -o ledger.json --md ledger.md
    python3 megatheorem_scout.py resolve ledger.json NAME...        # or names on stdin
    python3 megatheorem_scout.py diff old.json new.json --fail-on-change
    python3 megatheorem_scout.py scout ledger.json mathlib=/path/to/Mathlib -o scout.json --md scout.md

`-o -` writes JSON to stdout; the one-line summary always goes to stderr.

### `ledger`

One record per `megatheorem` (and per raw `axiom`, which PaperLib forbids, so a non-zero axiom
count is itself a finding):

| field | meaning |
|---|---|
| `name`, `short`, `module`, `file`, `line` | fully qualified name and location (paths use `/`) |
| `kernel_axiom` | the private axiom `_private.<Module>.0.<Name>.megatheoremAx` that `#print axioms` and `lake exe axioms` report |
| `statement`, `hypotheses`, `conclusion` | signature text, split at the top-level `:` |
| `doc` | docstring |
| `ref.annotations` | sources from the paired `annotations/<Module>.jsonl` records whose `object` names this declaration (uri, title, doi, year, role, relation) |
| `ref.docstring`, `ref.doi`, `ref.arxiv`, `ref.prose`, `ref.titles` | citations found in the docstring; `prose` and `titles` are heuristic |
| `annotation_file` | whether the companion `.jsonl` exists |
| `corollary_tags_same_file`, `corollary_files_elsewhere` | `@[megatheorem_corollary]` tags beside it, and other corollary files that mention its name |

Top level: `revision` (HEAD of the checkout), `pins` (package revisions from
`lake-manifest.json`), `files_scanned`, `counts`.

### `resolve`

Takes axiom names as printed by `#print axioms` or `lake exe axioms`, or plain megatheorem
names, and returns the ledger record for each: which published theorem, where it is stated, how
it is cited. `propext`, `Classical.choice` and `Quot.sound` come back as `standard`; anything
else as `unknown`. `--fail-on-unknown` exits 1 if any name is unknown.

    lake exe axioms | python3 megatheorem_scout.py resolve ledger.json

### `diff`

Compares two ledgers by name: `added`, `removed`, `kind_changed`, `statement_changed`
(whitespace-normalised). `--fail-on-change` exits 1 on any difference. A rename shows up as one
removal plus one addition.

### `scout` (experimental)

Ranks upstream `theorem`/`lemma` statements by similarity to each megatheorem:
0.55 × conclusion coverage + 0.35 × hypothesis coverage + 0.10 × name overlap, where coverage is
the idf-weighted share of the megatheorem's identifiers found in the candidate. Tiers:
`ask` ≥ 0.80, `maybe` ≥ 0.55, `weak` below; `exact-concl` means the normalised conclusion text is
identical (hypotheses are not compared). Candidates carry `flags` that multiply the score:
`iff-mismatch` ×0.8, `negation-mismatch` ×0.6, `special-case-literals` ×0.8.

Read the measured result before using it: the ten highest-scored `ask` candidates from a
Mathlib + TauCeti run were each tested in Lean against the megatheorem's exact type, and
**none** proved it (0 strict, 1 near, 9 miss; that run used v0.1.0, and its write-up,
`out/lean-proof.md`, is not published here). Treat `scout` as a
reading list. Index the revisions in the ledger's `pins`; a newer upstream gives candidates that
do not exist at the pinned revision. `--cache FILE` stores the upstream index;
`--fail-on-ask N` exits 1 when more than N megatheorems have an `ask`-tier top candidate.

## Exit codes

`0` success · `1` a `--fail-on-*` condition was met · `2` usage error or no `PaperLib/` under the given root.

## Tests

    python3 -m unittest discover -s . -t . -p "test_*.py"

30 tests, about 0.5 s, every fixture written to a temporary directory. The same file runs under
upstream's CI command when both files are in `scripts/`:

    python3 -m unittest discover -s scripts -t scripts -p "test_*.py"

Tested on CPython 3.10, 3.11 and 3.12.

## Checked against the real repository

At formal-papers `91adefe` (2026-12-05), from a fresh shallow clone:

- 582 megatheorems, 0 raw axioms, 84,018 files, about 2.5 minutes on a 4-vCPU box.
- The (name, file, line) set and the `kernel_axiom` names are identical to what upstream's own
  `scripts/lean_source.py` (`scan_repo_megatheorems`, `make_megatheorem_axiom_name`) produces.
- Two consecutive runs are byte-identical.

## Relation to upstream's own scripts

- `scripts/lean_source.py` already finds megatheorems (name, file, line, docstring). It does not
  extract the statement, join the annotations per declaration, or count corollaries, and nothing
  in `scripts/` prints the whole list. `pre_commit.py` forbids committing a `MEGATHEOREMS.md`,
  so a generated-on-demand ledger is the shape that fits.
- `scripts/search_paper_lib.py` already searches Mathlib/TauCeti/cslib/PaperLib by query. `scout`
  differs only in taking a megatheorem's statement as the query. It is the weakest part of this
  tool and the first thing to drop if this is ever proposed upstream.
- `scripts/Axioms.lean` computes the real axiom footprint from a build. `resolve` is the join
  from its output to the source and citation, not a replacement for it.

## Limits

- The parse is lexical. Notation, `variable` binders and `open` namespaces are not resolved, so
  `hypotheses` omits anything introduced by a `variable` line.
- `corollary_files_elsewhere` is a name mention in a file that has a `@[megatheorem_corollary]`
  tag. It is not the transitive dependency set; that needs a build (`lake exe axioms`).
- A record in `annotations/` is matched by exact declaration name, with or without the leading
  `PaperLib.`.
- `scout` similarity is token overlap. Precision at the top of the `ask` tier measured 0/10;
  recall is unmeasured.

## Files

- `megatheorem_scout.py`, `test_megatheorem_scout.py`: the tool and its tests.
- `CHANGELOG.md`: what changed in each version.
- Not in this repository: run outputs (`out/`, including the Lean validation write-up
  `out/lean-proof.md` cited above) and the upstream index cache (`_work/`). Both are gitignored.
