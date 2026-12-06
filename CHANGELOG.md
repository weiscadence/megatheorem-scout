# Changelog

## 0.2.1 (2026-12-06)

- Fixed: `scout` output could differ between two runs on the same input. The candidate pool was
  cut by a sort whose ties followed set iteration order, which changes with Python's hash
  randomisation. Ties now break on the token text, and the idf sums use `math.fsum` so the score
  does not depend on summation order. With this fix the README's claim that output is
  deterministic holds for `scout` as well as `ledger`; in 0.2.0 it held only for `ledger`.
- Added a regression test that runs the `scout` CLI under six `PYTHONHASHSEED` values and requires
  identical output. 30 tests (was 29).
- Added `--help` text for every subcommand argument.
- README: the Files section now lists what is actually in the repository.

## 0.2.0 (2026-12-06)

- Fixed: `ledger` crashed with `AttributeError` when an annotation's `subject`/`object` was a list.
- Fixed: `megatheorem foo.{u}` was recorded as `foo.` (33 of 582 names at formal-papers `91adefe`).
- Added: per-declaration annotation join, `kernel_axiom` field, `resolve` subcommand, top-level
  `revision` and `pins`.
- Output no longer contains timings or absolute paths; the file walk is sorted.
- Restyled to formal-papers' `scripts/` layout: 2-space indent, `unittest` test file beside the script.

## 0.1.0 (2026-12-06)

- First public version: `ledger`, `scout` with shape-penalty `flags`, prose citation extraction,
  `diff`, `--fail-on-ask`, `--fail-on-change`, `-o -`.
