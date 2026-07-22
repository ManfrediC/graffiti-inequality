import FormalConjecturesUtil

/-!
# A checked part of the Graffiti leaf-number proof

This file kernel-checks the Cauchy--Schwarz closing argument in the proof of
Graffiti's leaf-number / average-local-independence conjecture.

The graph-theoretic reduction produces nonnegative vertex values `a v`
(local independence numbers), degrees `d v`, an edge count `m`, and a leaf
bound `L` satisfying the four hypotheses below.  The theorem proves exactly
the desired normalized inequality.
-/

open scoped BigOperators
open Finset

namespace GraffitiLeaf

theorem cauchy_closing_step
    {V : Type*} [Fintype V] [Nonempty V]
    (a d : V → ℝ) (m L : ℝ)
    (ha : ∑ v, a v ≤ ∑ v, d v)
    (hdegree : ∑ v, d v = 2 * m)
    (hm : 0 < m)
    (hedge : ∑ v, (d v) ^ 2 ≤ m * (L + 2)) :
    2 * ((∑ v, a v) / (Fintype.card V : ℝ) - 1) ≤ L := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    positivity
  have hcauchy : (∑ v, d v) ^ 2 ≤ n * ∑ v, (d v) ^ 2 := by
    simpa [n] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d))
  have hmain : 4 * m ≤ n * (L + 2) := by
    have : 4 * m ^ 2 ≤ n * m * (L + 2) := by
      calc
        4 * m ^ 2 = (∑ v, d v) ^ 2 := by rw [hdegree]; ring
        _ ≤ n * ∑ v, (d v) ^ 2 := hcauchy
        _ ≤ n * (m * (L + 2)) := by gcongr
        _ = n * m * (L + 2) := by ring
    nlinarith
  have hsum : 2 * (∑ v, a v) ≤ n * (L + 2) := by
    calc
      2 * (∑ v, a v) ≤ 2 * (∑ v, d v) := by gcongr
      _ = 4 * m := by rw [hdegree]; ring
      _ ≤ n * (L + 2) := hmain
  change 2 * ((∑ v, a v) / n - 1) ≤ L
  rw [show 2 * ((∑ v, a v) / n - 1) = 2 * (∑ v, a v) / n - 2 by ring]
  rw [sub_le_iff_le_add, div_le_iff₀ hn]
  nlinarith

end GraffitiLeaf
