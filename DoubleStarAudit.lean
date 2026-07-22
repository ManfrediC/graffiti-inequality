/-
Copyright 2025 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The generic double-star definition and parts of its acyclicity and tree-leaf
machinery are adapted from the AlphaProof Nexus GraphConjecture2 artifact.
The final theorem in this project uses them inside the distinct
maximum-edge triangle-free spanning-subgraph reduction.
-/

import FormalConjecturesUtil

/-!
# The double-star certificate for the Graffiti leaf bound

This file develops the graph-theoretic bridge from a triangle-free connected
spanning subgraph to the leaf invariant `SimpleGraph.Ls`.
-/

open Classical
open scoped BigOperators

namespace DoubleStarAudit

open Finset SimpleGraph

set_option maxHeartbeats 200000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of degree-one vertices of a finite simple graph. -/
def leafCount (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter fun v ↦ T.degree v = 1).card

omit [DecidableEq V] in
theorem leafCount_le_Ls_of_isTree_le
    (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) :
    (leafCount T : ℝ) ≤ Ls G := by
  let S : G.Subgraph := SimpleGraph.toSubgraph T hTG
  have hspan : S.IsSpanning := SimpleGraph.toSubgraph.isSpanning T hTG
  have hcoe : S.coe.IsTree := by
    rw [← (S.spanningCoeEquivCoeOfSpanning hspan).isTree_iff]
    exact hT
  unfold SimpleGraph.Ls
  apply le_csSup
  · exact Set.Finite.bddAbove (Set.toFinite _)
  · refine ⟨S, ⟨hspan, hcoe⟩, ?_⟩
    simp only [leafCount, S, SimpleGraph.toSubgraph_verts, Set.toFinset_univ,
      SimpleGraph.degree_toSubgraph]

/-- In a nontrivial finite tree, the leaf count controls the sum of the
degrees at the endpoints of every edge. -/
theorem endpoint_degrees_le_leafCount_add_two [Nontrivial V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    (T.degree u : ℝ) + T.degree v ≤ leafCount T + 2 := by
  let L : Finset V := Finset.univ.filter fun x ↦ T.degree x = 1
  let Y : Finset V := Finset.univ.filter fun x ↦ T.degree x ≠ 1
  have hpartition : Finset.univ = L ∪ Y := by
    simpa [L, Y] using
      (Finset.filter_union_filter_not_eq (s := (Finset.univ : Finset V))
        (p := fun x ↦ T.degree x = 1)).symm
  have hdisj : Disjoint L Y := by
    simpa [L, Y] using
      (Finset.disjoint_filter_filter_not (s := (Finset.univ : Finset V))
        (t := Finset.univ) (p := fun x ↦ T.degree x = 1))
  have hsumDegree : ∑ x : V, (T.degree x : ℝ) =
      2 * (Fintype.card V : ℝ) - 2 := by
    have hhandshake := T.sum_degrees_eq_twice_card_edges
    have hedgeCount := hT.card_edgeFinset
    have hhandshakeR := congrArg (fun n : ℕ ↦ (n : ℝ)) hhandshake
    have hedgeCountR := congrArg (fun n : ℕ ↦ (n : ℝ)) hedgeCount
    norm_num [Nat.cast_sum] at hhandshakeR hedgeCountR ⊢
    linarith
  have hsumShift : ∑ x : V, ((T.degree x : ℝ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, hsumDegree]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsplit : ∑ x : V, ((T.degree x : ℝ) - 2) =
      (∑ x ∈ L, ((T.degree x : ℝ) - 2)) +
        ∑ x ∈ Y, ((T.degree x : ℝ) - 2) := by
    rw [hpartition, Finset.sum_union hdisj]
  have hsumL : ∑ x ∈ L, ((T.degree x : ℝ) - 2) = -(L.card : ℝ) := by
    calc
      ∑ x ∈ L, ((T.degree x : ℝ) - 2) = ∑ _x ∈ L, (-1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxDegree : T.degree x = 1 := (Finset.mem_filter.mp hx).2
        norm_num [hxDegree]
      _ = -(L.card : ℝ) := by simp
  have hleafFormula : (L.card : ℝ) =
      2 + ∑ x ∈ Y, ((T.degree x : ℝ) - 2) := by
    linarith [hsumShift, hsplit, hsumL]
  have hYnonneg : ∀ x ∈ Y, 0 ≤ ((T.degree x : ℝ) - 2) := by
    intro x hx
    have hxNe : T.degree x ≠ 1 := (Finset.mem_filter.mp hx).2
    have hxPos : 0 < T.degree x :=
      hT.isConnected.preconnected.degree_pos_of_nontrivial x
    apply sub_nonneg.mpr
    exact_mod_cast (show 2 ≤ T.degree x by omega)
  have hL : (leafCount T : ℝ) = L.card := by rfl
  by_cases hu : u ∈ Y
  · by_cases hv : v ∈ Y
    · have htwo := Y.add_le_sum hYnonneg hu hv huv.ne
      rw [hL, hleafFormula]
      linarith
    · have hvDegree : T.degree v = 1 := by simpa [Y] using hv
      have hvDegreeR : (T.degree v : ℝ) = 1 := by exact_mod_cast hvDegree
      have hone := Y.single_le_sum hYnonneg hu
      rw [hL, hleafFormula, hvDegreeR]
      linarith
  · have huDegree : T.degree u = 1 := by simpa [Y] using hu
    have huDegreeR : (T.degree u : ℝ) = 1 := by exact_mod_cast huDegree
    by_cases hv : v ∈ Y
    · have hone := Y.single_le_sum hYnonneg hv
      rw [hL, hleafFormula, huDegreeR]
      linarith
    · have hvDegree : T.degree v = 1 := by simpa [Y] using hv
      have hvDegreeR : (T.degree v : ℝ) = 1 := by exact_mod_cast hvDegree
      rw [hL, hleafFormula, huDegreeR, hvDegreeR]
      linarith [Finset.sum_nonneg hYnonneg]

/-- The two adjacent stars, with common neighbours assigned only to the first
centre. This assignment makes the graph acyclic without any assumption on the
ambient graph. -/
def doubleStar (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    SimpleGraph V where
  Adj x y :=
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
    (x = u ∧ G.Adj u y ∧ y ≠ v) ∨
    (y = u ∧ G.Adj u x ∧ x ≠ v) ∨
    (x = v ∧ G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) ∨
    (y = v ∧ G.Adj v x ∧ ¬ G.Adj u x ∧ x ≠ u)
  symm := by
    intro x y hxy
    rcases hxy with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  loopless := by
    intro x hxx
    rcases hxx with h | h | h | h | h | h
    · exact huv.ne (h.1.symm.trans h.2)
    · exact huv.ne (h.2.symm.trans h.1)
    · exact G.loopless u (h.1 ▸ h.2.1)
    · exact G.loopless u (h.1 ▸ h.2.1)
    · exact G.loopless v (h.1 ▸ h.2.1)
    · exact G.loopless v (h.1 ▸ h.2.1)

omit [Fintype V] [DecidableEq V] in
theorem doubleStar_le (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    doubleStar G u v huv ≤ G := by
  intro x y hxy
  rcases hxy with h | h | h | h | h | h
  · simpa [h.1, h.2] using huv
  · simpa [h.1, h.2] using huv.symm
  · simpa [h.1] using h.2.1
  · simpa [h.1] using h.2.1.symm
  · simpa [h.1] using h.2.1
  · simpa [h.1] using h.2.1.symm

omit [Fintype V] [DecidableEq V] in
set_option linter.unusedSimpArgs false in
theorem doubleStar_isAcyclic (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    (doubleStar G u v huv).IsAcyclic := by
  delta doubleStar SimpleGraph.IsAcyclic
  rintro c(A | ⟨_, _, _⟩) and
  · simp_all
  · use SimpleGraph.Adj.ne (by valid) rfl
  cases ‹SimpleGraph.Walk _ _ _› with | nil =>
    rcases and.three_le_length.not_gt (by constructor) | cons => _
  simp_all-contextual [SimpleGraph.Walk.isCycle_def, G.adj_comm,←or_and_right,
    ←and_or_left,←or_assoc]
  obtain ⟨@c, rfl⟩ | ⟨@c, rfl⟩ | ⟨@c, H, _⟩ | ⟨@c, I, _⟩ |
      ⟨@c, L, _⟩ | ⟨@c, M, _⟩ := ‹_ ∨ _›
  · simp_all
  · simp_all [Int, G.adj_comm]
  · simp_all [G.adj_comm]
    cases ‹SimpleGraph.Walk _ _ _› <;> aesop
  · simp_all [I.ne']
  · simp_all [eq_comm, G.adj_comm]
    cases ‹SimpleGraph.Walk _ _ _› <;> aesop
  · simp_all [and.2, M.ne']

omit [DecidableEq V] in
/-- A maximal acyclic extension of the double-star is a spanning tree. -/
theorem exists_tree_containing_doubleStar
    (H : SimpleGraph V) (hH : H.Connected) {u v : V} (huv : H.Adj u v) :
    ∃ T : SimpleGraph V,
      doubleStar H u v huv ≤ T ∧ T ≤ H ∧ T.IsTree := by
  let S := doubleStar H u v huv
  have hS : S ≤ H ∧ S.IsAcyclic :=
    ⟨doubleStar_le H u v huv, doubleStar_isAcyclic H u v huv⟩
  obtain ⟨T, hST, hmax⟩ :=
    @Finite.exists_le_maximal (SimpleGraph V) _ _
      (fun K ↦ K ≤ H ∧ K.IsAcyclic) S hS
  exact ⟨T, hST, hmax.prop.1,
    (hH.maximal_le_isAcyclic_iff_isTree hmax.prop.1).mp hmax⟩

/-- Triangle-freeness in the relational form used by the star-exchange
argument. -/
def TriangleFreeRel (H : SimpleGraph V) : Prop :=
  ∀ ⦃x y z : V⦄, H.Adj x y → H.Adj y z → H.Adj z x → False

theorem degrees_eq_of_doubleStar_le_of_triangleFree
    (H T : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hTH : T ≤ H) (htri : TriangleFreeRel H)
    {u v : V} (huv : H.Adj u v) (hstar : doubleStar H u v huv ≤ T) :
    T.degree u = H.degree u ∧ T.degree v = H.degree v := by
  have huNeighbors : T.neighborFinset u = H.neighborFinset u := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h ↦ hTH h
    · intro hux
      apply hstar
      by_cases hxv : x = v
      · exact Or.inl ⟨rfl, hxv⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hux, hxv⟩))
  have hvNeighbors : T.neighborFinset v = H.neighborFinset v := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h ↦ hTH h
    · intro hvx
      apply hstar
      by_cases hxu : x = u
      · exact Or.inr (Or.inl ⟨rfl, hxu⟩)
      · have hnot : ¬ H.Adj u x := by
          intro hux
          exact htri huv hvx hux.symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, hvx, hnot, hxu⟩))))
  exact ⟨congrArg Finset.card huNeighbors, congrArg Finset.card hvNeighbors⟩

/-- The double-star certificate: on every edge of a connected triangle-free
spanning subgraph, the endpoint degrees sum to at most `Ls G + 2`. -/
theorem triangleFree_endpoint_degree_bound [Nontrivial V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hH : H.Connected) (htri : TriangleFreeRel H)
    {u v : V} (huv : H.Adj u v) :
    (H.degree u : ℝ) + H.degree v ≤ Ls G + 2 := by
  obtain ⟨T, hstar, hTH, hT⟩ := exists_tree_containing_doubleStar H hH huv
  letI : DecidableRel T.Adj := Classical.decRel _
  have hTuv : T.Adj u v := hstar (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hdu, hdv⟩ :=
    degrees_eq_of_doubleStar_le_of_triangleFree H T hTH htri huv hstar
  have hendpoint := endpoint_degrees_le_leafCount_add_two T hT hTuv
  have hleaves := leafCount_le_Ls_of_isTree_le G T (hTH.trans hHG) hT
  rw [hdu, hdv] at hendpoint
  linarith

end DoubleStarAudit
