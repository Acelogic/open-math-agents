import PrefixPathCells

/-! Finite mean inequalities for the translation-invariant fitting-matrix calculation. -/
namespace SevenCycle.CirculantFitting

open Finset

/-- A bound on every last-coordinate slice composes with a bound on their means. -/
theorem slice_induction {I : Type*} (s : Finset I) (mass mean : I → ℝ)
    (factor rest value : ℝ) (positive : 0 ≤ factor)
    (each : ∀ i ∈ s, factor * mean i ≤ mass i)
    (outer : rest * value ≤ ∑ i ∈ s, mean i) :
    (factor * rest) * value ≤ ∑ i ∈ s, mass i := by
  calc
    _ = factor * (rest * value) := by ring
    _ ≤ factor * (∑ i ∈ s, mean i) := mul_le_mul_of_nonneg_left outer positive
    _ = ∑ i ∈ s, factor * mean i := mul_sum ..
    _ ≤ _ := sum_le_sum each

/-- A strictly concave restriction along a feasible line rules out a local minimum. -/
theorem improving_endpoint (left mid right : ℝ) (strict : (left+right)/2 < mid) :
    left < mid ∨ right < mid := by
  by_contra! h
  linarith [h.1,h.2]

/-- Multiplying the one-coordinate extremizers gives the product moment. -/
theorem product_moment {I J : Type*} (s : Finset I) (t : Finset J)
    (p : I → ℝ) (q : J → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, p i * q j = (∑ i ∈ s, p i) * (∑ j ∈ t, q j) := by
  simp_rw [← mul_sum]
  rw [sum_mul]

/-- A rotation-invariant rank-one denominator is the common diagonal compression. -/
theorem flat_diagonal_ratio (N total column : ℝ) (positive : 0 < N)
    (flat : N * column = total) : total * column = total^2/N := by
  apply (eq_div_iff positive.ne').2
  nlinarith only [congrArg (fun x : ℝ => total*x) flat]

#print axioms SevenCycle.CirculantFitting.slice_induction
#print axioms SevenCycle.CirculantFitting.improving_endpoint
#print axioms SevenCycle.CirculantFitting.product_moment
#print axioms SevenCycle.CirculantFitting.flat_diagonal_ratio

end SevenCycle.CirculantFitting
