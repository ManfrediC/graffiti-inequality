import FormalConjecturesUtil

/-!
# Degree-square summation for the Graffiti leaf bound

This file turns a uniform endpoint-degree bound on every edge into the
first-Zagreb-index estimate needed by the Cauchy--Schwarz closing step.
-/

open Classical
open scoped BigOperators

namespace DegreeSquareAudit

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum_neighbor_constant_eq_degree_square
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ u : V, ∑ _v ∈ H.neighborFinset u, (H.degree u : ℝ)) =
      ∑ u : V, (H.degree u : ℝ) ^ 2 := by
  apply Finset.sum_congr rfl
  intro u _hu
  simp [pow_two, nsmul_eq_mul, H.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
theorem sum_neighbor_degree_eq_degree_square
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree v : ℝ)) =
      ∑ u : V, (H.degree u : ℝ) ^ 2 := by
  rw [← sum_neighbor_constant_eq_degree_square H]
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [H.adj_comm]

omit [DecidableEq V] in
theorem degree_square_le_of_edge_bound
    (H : SimpleGraph V) [DecidableRel H.Adj] (B : ℝ)
    (hedge : ∀ ⦃u v : V⦄, H.Adj u v →
      (H.degree u : ℝ) + (H.degree v : ℝ) ≤ B) :
    ∑ v : V, (H.degree v : ℝ) ^ 2 ≤
      (H.edgeFinset.card : ℝ) * B := by
  have hsum :
      (∑ u : V, ∑ v ∈ H.neighborFinset u,
        ((H.degree u : ℝ) + (H.degree v : ℝ))) ≤
      ∑ u : V, ∑ _v ∈ H.neighborFinset u, B := by
    apply Finset.sum_le_sum
    intro u _hu
    apply Finset.sum_le_sum
    intro v hv
    exact hedge (by simpa using hv)
  have hleft :
      (∑ u : V, ∑ v ∈ H.neighborFinset u,
        ((H.degree u : ℝ) + (H.degree v : ℝ))) =
      2 * ∑ u : V, (H.degree u : ℝ) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    rw [sum_neighbor_constant_eq_degree_square H,
      sum_neighbor_degree_eq_degree_square H]
    ring
  have hright :
      (∑ u : V, ∑ _v ∈ H.neighborFinset u, B) =
      (2 * H.edgeFinset.card : ℝ) * B := by
    have hdegree : (∑ u : V, (H.degree u : ℝ)) =
        2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    simp_rw [Finset.sum_const, nsmul_eq_mul,
      H.card_neighborFinset_eq_degree]
    rw [← Finset.sum_mul, hdegree]
  rw [hleft, hright] at hsum
  linarith

end DegreeSquareAudit
