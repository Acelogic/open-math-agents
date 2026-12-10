import Mathlib

/-! Finite estimates for the ordinary seven-cycle distance shell. -/
namespace SevenCycle.CompletionDistanceShell

open Finset
noncomputable section

/-- The multiplier of a Fourier mode after soft erasures. The spectral weights
of an ordinary zero-error code sum to its cardinality in the untilted kernel. -/
theorem spectral_tilt {R I : Type*} (spectrum : Finset R) (sites : Finset I)
    (weight : R → ℝ) (isZero : R → I → Bool) (theta p : ℝ)
    (ht : 1 ≤ theta) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : ∀ r ∈ spectrum, 0 ≤ weight r) :
    (∑ r ∈ spectrum, weight r *
      ∏ i ∈ sites, (if isZero r i then 1+(theta-1)*p else 1-p)) ≤
    (∑ r ∈ spectrum, weight r) * (1+(theta-1)*p)^sites.card := by
  have raised : 1 ≤ 1 + (theta-1)*p := by
    have := mul_nonneg (sub_nonneg.mpr ht) hp
    linarith
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (hw r hr)
  calc
    _ ≤ ∏ _i ∈ sites, (1+(theta-1)*p) := by
      apply prod_le_prod
      · intro i _
        split_ifs <;> linarith
      · intro i _
        split_ifs <;> linarith
    _ = _ := by simp

/-- Cross multiplication shows which endpoint of a certified beta interval
gives the larger ratio of adjacent-coordinate weights. -/
theorem adjacent_ratio_order (b beta p u : ℝ) (hb : b ≤ beta) (hp : p ≤ u) :
    (beta+(1-beta)*u)*(b+(1-b)*p) ≤
      (b+(1-b)*u)*(beta+(1-beta)*p) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hp)]

/-- Deleting the small-distance contribution leaves its complement responsible
for the difference between the total lower bound and the removed upper bound. -/
theorem energy_in_shell {R : Type*} [DecidableEq R] (all small : Finset R)
    (weight : R → ℝ) (lower upper : ℝ) (inside : small ⊆ all)
    (total : lower ≤ ∑ i ∈ all, weight i) (removed : ∑ i ∈ small, weight i ≤ upper) :
    lower - upper ≤ ∑ i ∈ all \ small, weight i := by
  have split := sum_sdiff inside (f := weight)
  linarith

#print axioms SevenCycle.CompletionDistanceShell.spectral_tilt
#print axioms SevenCycle.CompletionDistanceShell.adjacent_ratio_order
#print axioms SevenCycle.CompletionDistanceShell.energy_in_shell

end
end SevenCycle.CompletionDistanceShell
