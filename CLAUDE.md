# Agent instructions: Nonlinear-VRJPs

Lean 4 formalization of A. Collevecchio and T.-M. Nguyen, *Strongly
vertex-reinforced jump process on graphs with bounded degree*.
The authoritative source is `paper/main.tex` (pinned in `paper/README.md`);
cite it by line number.

## Toolchain and build

- Lean `v4.36.0`, Mathlib `v4.36.0`, `FormalPapers` (google-deepmind/formal-papers)
  pinned by commit in `lakefile.toml` / `lake-manifest.json`. Do not change pins
  without the author's approval.
- Build only what you touched: `lake build NonlinearVRJP.Foo.Bar`.
- Never run `lake clean`, `lake update`, or delete anything under `.lake/packages`.
- No Mathlib binary cache is reachable from some environments; dependency builds
  are slow, so keep imports minimal.
- Every `.lean` file under `NonlinearVRJP/` is a Lean module (`module` header,
  `public import` for the interface, `@[expose] public section` where
  definition bodies must unfold).

## Statement integrity (frozen-anchor workflow)

- Source-facing declarations (main theorems, the VRJP construction, local time,
  key gates) are frozen only after the author approves the exact Lean command.
  Approved statements live one per file under `NonlinearVRJP/Frozen/` and are
  registered in `frozen/manifest.json`.
- A frozen theorem may have the exact body `by sorry` only while its manifest
  state is `DRAFT_SORRY`. No other `sorry`, `admit`, or custom `axiom` is allowed
  anywhere. Production modules may not import frozen drafts.
- Never add a proof step as a hypothesis, weaken a conclusion, or edit a frozen
  declaration. A defect needs an author ruling and a versioned successor.
- Unapproved candidate statements are elaborated in `scratch/` (git-ignored)
  and never committed.

## Checks

- `python3 scripts/check_frozen.py`: frozen hashes, registered `sorry` bodies, quarantine.
- Axioms: `#print axioms` from an untracked probe in `scratch/`.

## Records

- `docs/SOURCE_TRANSCRIPTION.md`: planning transcription of the target results.
- `docs/FINDINGS.md`: candidate errors in the source.
- `docs/DEVIATIONS.md`: deliberate differences, each with an author ruling.
- `docs/STATUS.md`: dated status, counted by declarations.

Every status report states `DRAFT_ANCHORS`, `UNREGISTERED_SORRIES`,
`DRAFT_IMPORT_VIOLATIONS` and `SEALED_THIS_TURN`.
