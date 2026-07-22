import MaximalTriangleFreeStarAudit
import GraffitiLeaf
import DoubleStarAudit
import DegreeSquareAudit

/-!
# End-to-end audit scaffold for the alternate proof of WOWII Conjecture 2

The file isolates the combinatorial certificate from the real-arithmetic
closing step.  All declarations in the file are complete.
-/

open Classical
open scoped BigOperators

namespace Conjecture2AlternateAudit

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [DecidableEq V] [Nontrivial V] in
theorem exists_extremal_triangle_free_subgraph (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      H.IsExtremal (fun K ↦ K ≤ G ∧ MaximalTriangleFreeStarAudit.TriangleFreeRel K) := by
  rw [SimpleGraph.exists_isExtremal_iff_exists]
  exact ⟨⊥, bot_le,
    fun x y z hxy hyz hzx ↦ by simp at hxy⟩

omit [Nontrivial V] in
theorem extremal_local_degree_domination
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hmax : H.IsExtremal
      (fun K ↦ K ≤ G ∧ MaximalTriangleFreeStarAudit.TriangleFreeRel K))
    (v : V) : indepNeighborsCard G v ≤ H.degree v := by
  let N := G.neighborSet v
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G.induce N)
  let emb : N ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let I : Finset V := s.map emb
  have hIcard : I.card = indepNeighborsCard G v := by
    rw [Finset.card_map]
    exact hs.card_eq
  have hv : v ∉ I := by
    intro hvI
    obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hvI
    have hxN := x.property
    have hxval : (x : V) = v := by simpa [emb] using hxv
    rw [hxval] at hxN
    exact G.loopless v hxN
  have hIv : ∀ x ∈ I, G.Adj v x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    have hyN := y.property
    have hyval : (y : V) = x := by simpa [emb] using hyx
    simpa [hyval] using hyN
  have hI : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy hGxy
    obtain ⟨x', hx's, hx'eq⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy's, hy'eq⟩ := Finset.mem_map.mp hy
    have hxval : (x' : V) = x := by simpa [emb] using hx'eq
    have hyval : (y' : V) = y := by simpa [emb] using hy'eq
    have hsubne : x' ≠ y' := by
      intro heq
      apply hxy
      simpa [hxval, hyval] using congrArg Subtype.val heq
    exact hs.isIndepSet (by simpa using hx's) (by simpa using hy's) hsubne
      (by simpa [hxval, hyval] using hGxy)
  rw [← hIcard]
  exact MaximalTriangleFreeStarAudit.extremal_independent_neighbor_card_le_degree
    hmax hv hIv hI

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
set_option maxHeartbeats 1000000 in
theorem triangleFreeRel_sup_edge_of_not_reachable
    {H : SimpleGraph V} {u v : V}
    (htri : MaximalTriangleFreeStarAudit.TriangleFreeRel H)
    (hnr : ¬ H.Reachable u v) :
    MaximalTriangleFreeStarAudit.TriangleFreeRel (H ⊔ SimpleGraph.edge u v) := by
  have hedgeNoReach : ∀ ⦃a b : V⦄, (SimpleGraph.edge u v).Adj a b → ¬ H.Reachable a b := by
    intro a b hab hr
    rw [SimpleGraph.edge_adj] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnr hr
    · exact hnr hr.symm
  have edgeTwoStep : ∀ ⦃a b c : V⦄,
      (SimpleGraph.edge u v).Adj a b → (SimpleGraph.edge u v).Adj b c → a = c := by
    intro a b c hab hbc
    rw [SimpleGraph.edge_adj] at hab hbc
    rcases hab with ⟨hab, habne⟩
    rcases hbc with ⟨hbc, hbcne⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hbc with ⟨hvu, rfl⟩ | ⟨hvv, rfl⟩ <;> aesop
  intro x y z hxy hyz hzx
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hxy hyz hzx
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz <;>
      rcases hzx with hzx | hzx
  · exact htri hxy hyz hzx
  · exact hedgeNoReach (by simpa only [SimpleGraph.edge_adj] using hzx)
      (hyz.symm.reachable.trans hxy.symm.reachable)
  · exact hedgeNoReach (by simpa only [SimpleGraph.edge_adj] using hyz)
      (hxy.symm.reachable.trans hzx.symm.reachable)
  · have hyx : y = x := edgeTwoStep
        (by simpa only [SimpleGraph.edge_adj] using hyz)
        (by simpa only [SimpleGraph.edge_adj] using hzx)
    exact H.loopless x (hyx ▸ hxy)
  · exact hedgeNoReach (by simpa only [SimpleGraph.edge_adj] using hxy)
      (hzx.symm.reachable.trans hyz.symm.reachable)
  · have hzy : z = y := edgeTwoStep
        (by simpa only [SimpleGraph.edge_adj] using hzx)
        (by simpa only [SimpleGraph.edge_adj] using hxy)
    exact H.loopless y (hzy ▸ hyz)
  · have hxz : x = z := edgeTwoStep
        (by simpa only [SimpleGraph.edge_adj] using hxy)
        (by simpa only [SimpleGraph.edge_adj] using hyz)
    exact H.loopless z (hxz ▸ hzx)
  · have hxz : x = z := edgeTwoStep
        (by simpa only [SimpleGraph.edge_adj] using hxy)
        (by simpa only [SimpleGraph.edge_adj] using hyz)
    exact hzx.2 hxz.symm

omit [Nontrivial V] in
theorem extremal_triangle_free_subgraph_connected
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected)
    (hmax : H.IsExtremal
      (fun K ↦ K ≤ G ∧ MaximalTriangleFreeStarAudit.TriangleFreeRel K)) :
    H.Connected := by
  have hedge_reachable : ∀ ⦃u v : V⦄, G.Adj u v → H.Reachable u v := by
    intro u v huv
    by_contra hnr
    let K := H ⊔ SimpleGraph.edge u v
    letI : DecidableRel K.Adj := Classical.decRel _
    have hKle : K ≤ G := by
      apply sup_le hmax.prop.1
      intro x y hxy
      rw [SimpleGraph.edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    have hKtri : MaximalTriangleFreeStarAudit.TriangleFreeRel K := by
      exact triangleFreeRel_sup_edge_of_not_reachable hmax.prop.2 hnr
    have heq : H = K := (hmax.le_iff_eq ⟨hKle, hKtri⟩).mp le_sup_left
    have hKuv : K.Adj u v := by
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
    exact hnr ((heq.symm ▸ hKuv).reachable)
  letI : Nonempty V := hG.nonempty
  constructor
  intro x y
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => exact .rfl
  | cons huv p ih => exact (hedge_reachable huv).trans ih

omit [Nontrivial V] in
theorem exists_connected_triangle_free_degree_certificate
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      H ≤ G ∧
      MaximalTriangleFreeStarAudit.TriangleFreeRel H ∧
      H.Connected ∧
      ∀ v : V, indepNeighborsCard G v ≤ H.degree v := by
  obtain ⟨H, instH, hmax⟩ := exists_extremal_triangle_free_subgraph G
  letI : DecidableRel H.Adj := instH
  refine ⟨H, inferInstance, hmax.prop.1, hmax.prop.2,
    extremal_triangle_free_subgraph_connected hG hmax, ?_⟩
  exact extremal_local_degree_domination hmax

omit [DecidableEq V] in
theorem closing_from_degree_square_certificate
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHconn : H.Connected)
    (hlocal : ∀ v : V, (indepNeighborsCard G v : ℝ) ≤ (H.degree v : ℝ))
    (hsquare : ∑ v : V, (H.degree v : ℝ) ^ 2 ≤
      (H.edgeFinset.card : ℝ) * (Ls G + 2)) :
    2 * (averageIndepNeighbors G - 1) ≤ Ls G := by
  let a : V → ℝ := fun v ↦ (indepNeighborsCard G v : ℝ)
  let d : V → ℝ := fun v ↦ (H.degree v : ℝ)
  let m : ℝ := H.edgeFinset.card
  have ha : ∑ v, a v ≤ ∑ v, d v := by
    apply Finset.sum_le_sum
    intro v hv
    exact hlocal v
  have hdegree : ∑ v, d v = 2 * m := by
    dsimp [d, m]
    norm_cast
    exact H.sum_degrees_eq_twice_card_edges
  have hm : 0 < m := by
    have hne : H ≠ ⊥ := by
      intro heq
      subst H
      exact SimpleGraph.not_connected_bot hHconn
    have hedge : H.edgeFinset.Nonempty := SimpleGraph.edgeFinset_nonempty.mpr hne
    dsimp [m]
    exact_mod_cast hedge.card_pos
  have hclose := GraffitiLeaf.cauchy_closing_step a d m (Ls G) ha hdegree hm (by
    simpa only [d, m] using hsquare)
  simpa only [a, averageIndepNeighbors, indepNeighbors, Finset.sum_filter,
    Finset.mem_univ, ↓reduceIte] using hclose

/-- End-to-end verification of Graffiti's leaf-number inequality through the
maximum-edge triangle-free spanning-subgraph reduction. -/
theorem conjecture2_alternate
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (averageIndepNeighbors G - 1) ≤ Ls G := by
  obtain ⟨H, instH, hHG, htri, hHconn, hlocalNat⟩ :=
    exists_connected_triangle_free_degree_certificate G hG
  letI : DecidableRel H.Adj := instH
  have htri' : DoubleStarAudit.TriangleFreeRel H := by
    simpa only [DoubleStarAudit.TriangleFreeRel,
      MaximalTriangleFreeStarAudit.TriangleFreeRel] using htri
  have hlocal : ∀ v : V,
      (indepNeighborsCard G v : ℝ) ≤ (H.degree v : ℝ) := by
    intro v
    exact_mod_cast hlocalNat v
  have hedge : ∀ ⦃u v : V⦄, H.Adj u v →
      (H.degree u : ℝ) + (H.degree v : ℝ) ≤ Ls G + 2 := by
    intro u v huv
    exact DoubleStarAudit.triangleFree_endpoint_degree_bound
      G H hHG hHconn htri' huv
  have hsquare : ∑ v : V, (H.degree v : ℝ) ^ 2 ≤
      (H.edgeFinset.card : ℝ) * (Ls G + 2) :=
    DegreeSquareAudit.degree_square_le_of_edge_bound H (Ls G + 2) hedge
  exact closing_from_degree_square_certificate G H hHconn hlocal hsquare

end Conjecture2AlternateAudit
