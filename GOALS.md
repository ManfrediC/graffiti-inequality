# Goal: end-to-end Lean proof of Graffiti Conjecture 2

## Measurable outcome

Add a theorem to the companion Lean development whose conclusion is the
Formal Conjectures statement

```text
2 * (averageIndepNeighbors G - 1) <= Ls G
```

for every finite simple connected nontrivial graph `G`, proved through the
triangle-free spanning-subgraph argument in the paper.

## Required evidence

- The final theorem is not an invocation or restatement of the public
  AlphaProof Nexus theorem.
- The missing double-star, leaf-preserving extension, and degree-square
  certificate are connected to the repository's definitions of spanning
  trees and `Ls`.
- Every companion file compiles with Lean 4.27.0 and
  `-DwarningAsError=true` against Formal Conjectures commit
  `81e700d16ada8c5e63339d7a16accb672d3067ae` and mathlib commit
  `a3a10db0e9d66acbebf76c5e6a135066525ac900`.
- `rg` finds no `sorry`, `admit`, or user-declared `axiom` in the delivered
  proof files.
- The axioms of the final theorem are inspected with `#print axioms`.
- The LaTeX paper and verification record are updated only after the full
  Lean check succeeds.

## Constraints and boundaries

- Preserve the existing mathematical proof and definitions unless a smaller
  equivalent formal route is required by the available graph API.
- Do not import or depend on the APN end-to-end result.
- Keep helper lemmas local and purpose-specific; avoid unrelated library
  refactoring.
- Do not claim a first proof or priority.

## Iteration policy

Inspect the graph/tree API first. Develop the missing certificate in small
compiling lemmas, checkpoint after each major lemma, and prefer existing
mathlib results over rebuilding general graph theory.

## Tracking files

- `Conjecture2AlternateAudit.lean`
- `MaximalTriangleFreeStarAudit.lean`
- `GraffitiLeaf.lean`
- `FORMAL_VERIFICATION.md`
- `graffiti_conjecture_2_short_proof.tex`

## Stop or blocker conditions

Stop only if the checked dependency API lacks a needed representation bridge
and at least three concrete formal approaches have been attempted and
documented, or if completion would require changing the theorem's meaning.

## Author-attribution amendment

- Set the manuscript author line exactly to `Created by GPT5.6 Sol, with
  prompting by Manfredi Carta`.
- Rebuild the final PDF twice, require a clean LaTeX log, and visually inspect
  every rendered page.
- Refresh the source and PDF checksums in `FORMAL_VERIFICATION.md` and create a
  focused follow-up commit containing only this amendment.

## GitHub-publication amendment

- Publish the committed proof and paper to
  `https://github.com/ManfrediC/graffiti-inequality` on its default `main`
  branch without staging unrelated local scratch files or toolchains.
- Preserve the website-created initial commit while merging it with the local
  proof history; do not force-push.
- Use Apache License 2.0 as the repository's single current licence, retaining
  the Google LLC copyright and provenance notice in `DoubleStarAudit.lean`.
- Add a concise public README, push `main`, and verify the remote commit and
  repository file list after publication.
