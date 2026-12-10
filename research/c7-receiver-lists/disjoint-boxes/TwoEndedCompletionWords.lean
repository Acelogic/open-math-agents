import Mathlib

/-! Finite estimates for two-ended completion-word neighborhoods. -/
namespace SevenCycle.TwoEndedCompletionWords

open Finset
noncomputable section

/-- On a changed block, opposite signs can allocate the correct guesses in
any complementary split. The two extreme splits maximize their moment. -/
theorem opposite_sign_moment (z : ℝ) (hz : 1 ≤ z) (a b : ℕ) :
    z^a + z^b ≤ 1 + z^(a+b) := by
  have ha : 1 ≤ z^a := one_le_pow₀ hz
  have hb : 1 ≤ z^b := one_le_pow₀ hz
  rw [pow_add]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Independent witness choices in the two roles multiply even when the
allowed witness choices vary with the fixed endpoints. -/
theorem independent_witnesses {A B : Type*} (first : Finset A) (second : Finset B)
    (left : A → ℝ) (right : B → ℝ) :
    (∑ a ∈ first, ∑ b ∈ second, left a * right b) =
      (∑ a ∈ first, left a) * (∑ b ∈ second, right b) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]

/-- Splitting the label mass at a degree threshold gives the bound used in
both incidence counts. -/
theorem label_mass {U : Type*} [DecidableEq U] (labels rich : Finset U)
    (count : U → ℝ) (cap low : ℝ) (sub : rich ⊆ labels)
    (hcap : ∀ u ∈ rich, count u ≤ cap)
    (hlow : ∀ u ∈ labels \ rich, count u ≤ low) :
    (∑ u ∈ labels, count u) ≤
      (rich.card : ℝ)*cap + ((labels \ rich).card : ℝ)*low := by
  have r : (∑ u ∈ rich, count u) ≤ ∑ _u ∈ rich, cap := sum_le_sum hcap
  have l : (∑ u ∈ labels \ rich, count u) ≤ ∑ _u ∈ labels \ rich, low := sum_le_sum hlow
  have split := sum_sdiff sub (f := count)
  simp at r l
  linarith

#print axioms SevenCycle.TwoEndedCompletionWords.opposite_sign_moment
#print axioms SevenCycle.TwoEndedCompletionWords.independent_witnesses
#print axioms SevenCycle.TwoEndedCompletionWords.label_mass

end
end SevenCycle.TwoEndedCompletionWords
