import Mathlib

/-! Finite estimates for the seven-cycle completion libraries. -/
namespace SevenCycle.CompletionLibraryMenus

open Finset
noncomputable section

/-- Normalizing the weights at the center of a simplex gives the affine
upper bound for the power mean by Jensen's inequality. -/
theorem center_majorant {I : Type*} (indices : Finset I) (weight ratio : I → ℝ)
    (total : ℝ) (p : ℕ) (ht : 0 ≤ total)
    (hw : ∀ i ∈ indices, 0 ≤ weight i) (hs : ∑ i ∈ indices, weight i = 1)
    (hr : ∀ i ∈ indices, 0 ≤ ratio i) :
    (∑ i ∈ indices, total * (weight i * ratio i)) ^ p ≤
      total ^ p * ∑ i ∈ indices, weight i * ratio i ^ p := by
  rw [← mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_arith_mean_le_arith_mean_pow indices weight ratio hw hs hr p)
    (pow_nonneg ht _)

/-- The second moment estimate for the centered site channel also applies
to a direction whose squared mean is at most a fixed share of its energy. -/
theorem center_direction (output energy mean2 eps2 : ℝ)
    (variance : output - mean2 ≤ (3/8 : ℝ) * (energy - mean2))
    (centered : mean2 ≤ eps2 * energy) :
    output ≤ ((3/8 : ℝ) + (5/8 : ℝ) * eps2) * energy := by
  linarith only [variance, centered]

/-- Count the patterns with a specified positive fraction of their full rate. -/
theorem moment_count {V : Type*} (rich : Finset V) (score : V → ℝ)
    (threshold budget : ℝ) (ht : 0 ≤ threshold)
    (qualifies : ∀ v ∈ rich, threshold ≤ score v)
    (moment : ∑ v ∈ rich, score v ^ 196 ≤ budget) :
    (rich.card : ℝ) * threshold ^ 196 ≤ budget := by
  calc
    _ = ∑ _v ∈ rich, threshold ^ 196 := by simp
    _ ≤ ∑ v ∈ rich, score v ^ 196 :=
      sum_le_sum fun v hv => pow_le_pow_left₀ ht (qualifies v hv) _
    _ ≤ budget := moment

/-- Covering every actual completion retains its count up to the number of
compatible collections at that one pattern. -/
theorem retained_collection {U : Type*} (choices : Finset U) (count : U → ℕ)
    (total : ℕ) (present : choices.Nonempty) (covers : total ≤ ∑ u ∈ choices, count u) :
    ∃ u ∈ choices, total ≤ choices.card * count u := by
  obtain ⟨u, hu, best⟩ := exists_max_image choices count present
  refine ⟨u, hu, covers.trans ?_⟩
  calc
    _ ≤ ∑ _v ∈ choices, count u := sum_le_sum best
    _ = _ := by simp

#print axioms SevenCycle.CompletionLibraryMenus.center_majorant
#print axioms SevenCycle.CompletionLibraryMenus.center_direction
#print axioms SevenCycle.CompletionLibraryMenus.moment_count
#print axioms SevenCycle.CompletionLibraryMenus.retained_collection

end
end SevenCycle.CompletionLibraryMenus
