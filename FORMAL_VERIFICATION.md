# Formal-verification record

This record accompanies `graffiti_conjecture_2_short_proof.tex`. It describes
exactly what has and has not been checked in Lean.

## Status

On 22 July 2026, all five proof files compiled successfully with Lean
4.27.0 and `-DwarningAsError=true`:

- `MaximalTriangleFreeStarAudit.lean`
- `DoubleStarAudit.lean`
- `DegreeSquareAudit.lean`
- `GraffitiLeaf.lean`
- `Conjecture2AlternateAudit.lean`

`Conjecture2AxiomCheck.lean` also compiles with warnings treated as errors.
No proof file contains `sorry`, `admit`, or a user-declared `axiom`.

The checked dependency revisions were:

- Formal Conjectures: `81e700d16ada8c5e63339d7a16accb672d3067ae`
- mathlib: `a3a10db0e9d66acbebf76c5e6a135066525ac900`

## What is formalised

The files prove the following components of the alternate argument:

1. Existence of a maximum-edge triangle-free spanning subgraph.
2. Exact edge counting for replacement of the star at a vertex by a maximum
   independent set in that vertex's neighborhood.
3. Preservation of the subgraph relation and triangle-freeness under that
   replacement.
4. The pointwise inequality
   `indepNeighborsCard G v <= H.degree v` for an extremal subgraph `H`.
5. Preservation of triangle-freeness when an edge is added across two
   components, and hence connectedness of the extremal certificate when `G`
   is connected.
6. The tree identity bounding the sum of two adjacent degrees by the number
   of leaves plus two.
7. Acyclicity of the explicit double-star and its extension to a maximal
   acyclic subgraph, which is a spanning tree in the connected ambient graph.
8. Preservation of both central degrees when the certificate graph is
   triangle-free.
9. The double-counting implication
   `sum_v degree_H(v)^2 <= |E(H)| * (Ls G + 2)`.
10. The handshaking/Cauchy--Schwarz conclusion and the exact final theorem
    `Conjecture2AlternateAudit.conjecture2_alternate`.

## End-to-end theorem and provenance

The delivered theorem is an end-to-end Lean formalisation of the alternate
maximum-edge triangle-free spanning-subgraph proof. It does not import or
invoke the AlphaProof Nexus theorem.

The generic double-star definition and parts of its acyclicity and tree-leaf
machinery in `DoubleStarAudit.lean` were adapted, under the Apache 2.0 licence
and with the original Google LLC notice preserved, from the public AlphaProof
Nexus `GraphConjecture2` artefact. Those helpers are used here inside the
different triangle-free reduction and degree-square route.

`#print axioms Conjecture2AlternateAudit.conjecture2_alternate` reports:

```text
[propext, Classical.choice, Quot.sound]
```

These are standard foundations used by mathlib; there are no project-specific
axioms. AlphaProof Nexus supplies a separate end-to-end proof:

<https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/AICollaborator/Graphs/GraphConjecture2.lean>

## Reproduction command used

From the checked-out Formal Conjectures repository, with the workspace on
`LEAN_PATH`, each file was checked by the following form of command:

```powershell
$env:ELAN_HOME = 'C:\Users\Manfredi\Documents\LLM-math\.elan-local'
$env:GIT_CONFIG_GLOBAL = 'C:\Users\Manfredi\Documents\LLM-math\.gitconfig-codex'
$env:Path = "$env:ELAN_HOME\bin;$env:Path"
$env:LEAN_PATH = 'C:\Users\Manfredi\Documents\LLM-math'
lake env lean -DwarningAsError=true `
  'C:\Users\Manfredi\Documents\LLM-math\Conjecture2AlternateAudit.lean'
```

The imported companion modules were first checked and emitted with the same
strict flag and with the workspace as the package root:

```powershell
lake env lean -R 'C:\Users\Manfredi\Documents\LLM-math' `
  -DwarningAsError=true `
  -o 'C:\Users\Manfredi\Documents\LLM-math\DoubleStarAudit.olean' `
  'C:\Users\Manfredi\Documents\LLM-math\DoubleStarAudit.lean'
```

The same form was used for the other imported modules. Finally,
`Conjecture2AxiomCheck.lean` was checked with `-DwarningAsError=true`; its
output is the axiom list quoted above.

## SHA-256 checksums

```text
9DD6A415C727567BBB0D7427AE58FCCA7DA1B420E4E0A00FF655A9578AA80D65  MaximalTriangleFreeStarAudit.lean
3FC36D6F0543DCAB55BAD261324E93196C222FE72E62C58D1F0F373AD8D52ACB  GraffitiLeaf.lean
9F6F5BB8151F7FEDEDBE6757CEEF0ABFB55EDC0A0A99B0CFA9DE27096EBC6D99  DoubleStarAudit.lean
129A9AF18CF699DAE32468F4CFBCCF6C12AF64E584DA064605691097025EEEFC  DegreeSquareAudit.lean
409ED2E9738D2517073210DA69E9A4797297A5F4BD3E402948508CB52CA924C7  Conjecture2AlternateAudit.lean
3B7A1167D57212EEF5812A98411753254495BA0AD03E23A27F469D99AAC074BC  Conjecture2AxiomCheck.lean
4F20BC513332F0708F3256114C45A0CEC3290B83FF22DD65EF299240F9DC490D  graffiti_conjecture_2_short_proof.tex
31C0C05BA2C149137DC215FD563DE3A38CDDF30403B76698F5668A9034268BD5  output/pdf/graffiti_conjecture_2_short_proof.pdf
```
