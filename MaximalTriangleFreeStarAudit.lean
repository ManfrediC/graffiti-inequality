import FormalConjecturesUtil

/-!
# Independent audit of the maximal triangle-free star replacement

This file proves the local extremality reduction using `Set.ncard`, so the
argument is independent of the particular `Fintype` instances used to form
`SimpleGraph.edgeFinset`.
-/

open scoped Sym2
open Finset

namespace MaximalTriangleFreeStarAudit

open Classical
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def starAt (v : V) (I : Finset V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑(I.image (fun x => s(v, x))) : Set (Sym2 V))

omit [Fintype V] in
theorem starAt_adj {v x y : V} {I : Finset V} (hv : v ∉ I) :
    (starAt v I).Adj x y ↔ (x = v ∧ y ∈ I) ∨ (y = v ∧ x ∈ I) := by
  simp [starAt]
  aesop

def replaceStar (H : SimpleGraph V) (v : V) (I : Finset V) : SimpleGraph V :=
  H.deleteIncidenceSet v ⊔ starAt v I

omit [Fintype V] in
theorem replaceStar_adj_center {H : SimpleGraph V} {v x : V} {I : Finset V}
    (hv : v ∉ I) : (replaceStar H v I).Adj v x ↔ x ∈ I := by
  simp [replaceStar, SimpleGraph.deleteIncidenceSet_adj, starAt_adj hv, hv]

omit [Fintype V] in
theorem replaceStar_adj_of_ne {H : SimpleGraph V} {v x y : V} {I : Finset V}
    (hx : x ≠ v) (hy : y ≠ v) (hv : v ∉ I) :
    (replaceStar H v I).Adj x y ↔ H.Adj x y := by
  simp [replaceStar, SimpleGraph.deleteIncidenceSet_adj, starAt_adj hv, hx, hy]

def TriangleFreeRel (H : SimpleGraph V) : Prop :=
  ∀ ⦃x y z : V⦄, H.Adj x y → H.Adj y z → H.Adj z x → False

omit [Fintype V] in
theorem triangleFreeRel_replaceStar {G H : SimpleGraph V} {v : V} {I : Finset V}
    (hv : v ∉ I) (hHG : H ≤ G) (hH : TriangleFreeRel H)
    (hIv : ∀ x ∈ I, G.Adj v x) (hI : G.IsIndepSet (I : Set V)) :
    TriangleFreeRel (replaceStar H v I) := by
  intro x y z hxy hyz hzx
  by_cases hx : x = v
  · subst x
    have hyI : y ∈ I := (replaceStar_adj_center hv).mp hxy
    have hzI : z ∈ I := (replaceStar_adj_center hv).mp hzx.symm
    have hyv : y ≠ v := by aesop
    have hzv : z ≠ v := by aesop
    have hyzH : H.Adj y z := (replaceStar_adj_of_ne hyv hzv hv).mp hyz
    exact hI (by simpa using hyI) (by simpa using hzI) (by aesop) (hHG hyzH)
  by_cases hy : y = v
  · subst y
    have hxI : x ∈ I := (replaceStar_adj_center hv).mp hxy.symm
    have hzI : z ∈ I := (replaceStar_adj_center hv).mp hyz
    have hxv : x ≠ v := by aesop
    have hzv : z ≠ v := by aesop
    have hzxH : H.Adj z x := (replaceStar_adj_of_ne hzv hxv hv).mp hzx
    exact hI (by simpa using hxI) (by simpa using hzI) (by aesop) (hHG hzxH.symm)
  by_cases hz : z = v
  · subst z
    have hxI : x ∈ I := (replaceStar_adj_center hv).mp hzx
    have hyI : y ∈ I := (replaceStar_adj_center hv).mp hyz.symm
    have hxv : x ≠ v := by aesop
    have hyv : y ≠ v := by aesop
    have hxyH : H.Adj x y := (replaceStar_adj_of_ne hxv hyv hv).mp hxy
    exact hI (by simpa using hxI) (by simpa using hyI) (by aesop) (hHG hxyH)
  exact hH ((replaceStar_adj_of_ne hx hy hv).mp hxy)
    ((replaceStar_adj_of_ne hy hz hv).mp hyz)
    ((replaceStar_adj_of_ne hz hx hv).mp hzx)

omit [Fintype V] in
theorem replaceStar_le {G H : SimpleGraph V} {v : V} {I : Finset V}
    (hv : v ∉ I) (hHG : H ≤ G) (hIv : ∀ x ∈ I, G.Adj v x) :
    replaceStar H v I ≤ G := by
  apply sup_le
  · exact (SimpleGraph.deleteIncidenceSet_le H v).trans hHG
  · intro x y hxy
    rw [starAt_adj hv] at hxy
    rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact hIv y hy
    · exact (hIv x hx).symm

omit [Fintype V] in
theorem ncard_edgeSet_starAt {v : V} {I : Finset V} (hv : v ∉ I) :
    (starAt v I).edgeSet.ncard = I.card := by
  have hedge : (starAt v I).edgeSet = (I.image (fun x => s(v, x)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => (simp [starAt, SimpleGraph.edgeSet_fromEdgeSet] ; aesop)
  rw [hedge, Set.ncard_coe_finset, card_image_iff.mpr]
  intro x hx y hy hxy
  rw [Sym2.eq_iff] at hxy
  aesop

theorem ncard_incidenceSet_eq_degree (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (H.incidenceSet v).ncard = H.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    SimpleGraph.card_incidenceSet_eq_degree]

theorem ncard_edgeSet_replaceStar {H : SimpleGraph V} [DecidableRel H.Adj]
    {v : V} {I : Finset V}
    (hv : v ∉ I) :
    (replaceStar H v I).edgeSet.ncard =
      H.edgeSet.ncard - H.degree v + I.card := by
  have hdisj : Disjoint (H.deleteIncidenceSet v).edgeSet (starAt v I).edgeSet := by
    rw [Set.disjoint_left]
    intro e heH heS
    induction e using Sym2.inductionOn with
    | _ x y =>
        have heH' : (H.deleteIncidenceSet v).Adj x y := by simpa using heH
        have heS' : (starAt v I).Adj x y := by simpa using heS
        rw [SimpleGraph.deleteIncidenceSet_adj] at heH'
        rw [starAt_adj hv] at heS'
        aesop
  rw [replaceStar, SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj,
    SimpleGraph.edgeSet_deleteIncidenceSet,
    Set.ncard_diff (SimpleGraph.incidenceSet_subset H v),
    ncard_incidenceSet_eq_degree, ncard_edgeSet_starAt hv]

omit [DecidableEq V] in
theorem card_edgeFinset_eq_ncard_edgeSet (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  simpa only [SimpleGraph.edgeFinset] using
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm

theorem extremal_independent_neighbor_card_le_degree
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hmax : H.IsExtremal (fun K => K ≤ G ∧ TriangleFreeRel K))
    {v : V} {I : Finset V} (hv : v ∉ I)
    (hIv : ∀ x ∈ I, G.Adj v x) (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ H.degree v := by
  by_contra hle
  have hlt : H.degree v < I.card := Nat.lt_of_not_ge hle
  let K := replaceStar H v I
  letI : DecidableRel K.Adj := Classical.decRel _
  have hK : K ≤ G ∧ TriangleFreeRel K := by
    exact ⟨replaceStar_le hv hmax.prop.1 hIv,
      triangleFreeRel_replaceStar hv hmax.prop.1 hmax.prop.2 hIv hI⟩
  have hcardFinset : K.edgeFinset.card ≤ H.edgeFinset.card := hmax.2 hK
  have hcard : K.edgeSet.ncard ≤ H.edgeSet.ncard := by
    simpa only [card_edgeFinset_eq_ncard_edgeSet] using hcardFinset
  have hKcard : K.edgeSet.ncard =
      H.edgeSet.ncard - H.degree v + I.card := by
    simpa only [K] using (ncard_edgeSet_replaceStar (H := H) hv)
  have hdegree : H.degree v ≤ H.edgeSet.ncard := by
    simpa only [← card_edgeFinset_eq_ncard_edgeSet] using
      (H.degree_le_card_edgeFinset v)
  omega

end MaximalTriangleFreeStarAudit
