# Graffiti inequality

An AI-assisted alternative proof and machine-checked Lean 4 formalisation of
Graffiti Conjecture 2, relating local independence to the leaf number of
spanning trees via a triangle-free spanning-subgraph reduction.

## The result

For a vertex `v` of a finite simple graph `G`, let `a_G(v)` be the independence
number of the graph induced by the neighbours of `v`, and let
`averageIndepNeighbors G` be the average of these quantities. If `G` is
connected, the development proves

```text
2 * (averageIndepNeighbors G - 1) <= Ls G,
```

where `Ls G` is the maximum number of leaves in a spanning tree of `G`.

The argument chooses a maximum-edge triangle-free spanning subgraph. A local
star exchange makes its degrees dominate the local independence numbers, while
a double-star construction and a degree-square estimate control its leaf
number.

This repository presents an alternative proof and makes no claim of priority
for resolving the conjecture. A different machine-checked proof was previously
published by the
[AlphaProof Nexus project](https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/AICollaborator/Graphs/GraphConjecture2.lean).

## Contents

- [`graffiti_conjecture_2_short_proof.pdf`](output/pdf/graffiti_conjecture_2_short_proof.pdf):
  the mathematical paper.
- [`graffiti_conjecture_2_short_proof.tex`](graffiti_conjecture_2_short_proof.tex):
  its LaTeX source.
- [`Conjecture2AlternateAudit.lean`](Conjecture2AlternateAudit.lean): the
  end-to-end Lean theorem.
- [`MaximalTriangleFreeStarAudit.lean`](MaximalTriangleFreeStarAudit.lean),
  [`DoubleStarAudit.lean`](DoubleStarAudit.lean),
  [`DegreeSquareAudit.lean`](DegreeSquareAudit.lean), and
  [`GraffitiLeaf.lean`](GraffitiLeaf.lean): the component proofs.
- [`Conjecture2AxiomCheck.lean`](Conjecture2AxiomCheck.lean): the axiom audit.
- [`FORMAL_VERIFICATION.md`](FORMAL_VERIFICATION.md): dependency revisions,
  reproduction commands, proof coverage, provenance, and checksums.

## Verification

The files were checked with Lean 4.27.0 and warnings treated as errors against
the dependency revisions recorded in
[`FORMAL_VERIFICATION.md`](FORMAL_VERIFICATION.md). The proof files contain no
`sorry`, `admit`, or user-declared axioms. Lean reports only `propext`,
`Classical.choice`, and `Quot.sound` for the final theorem.

## Licence and provenance

The repository is distributed under the [Apache License 2.0](LICENSE).
`DoubleStarAudit.lean` retains the Google LLC copyright and licence notice for
generic double-star and tree-leaf formalisation machinery adapted from the
public AlphaProof Nexus artefact.
