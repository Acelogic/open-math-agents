import Mathlib

/-! Finite statements in the entropy bound for masks of actual seven-cycle extensions. -/
namespace SevenCycle.ActualExtensionMasks
open Finset
noncomputable section

/-- The weak binary output channel contracts Bernoulli relative entropy. -/
theorem weak_curvature (s : ℝ) :
    60 * s * (1-s) ≤ (4+s)*(4-s) := by
  nlinarith only [sq_nonneg (59*s-30)]

/-- A uniform contraction factor of 67/1000 works in the strong phases. -/
theorem strong_curvature (s : ℝ) :
    1000 * s * (1-s) ≤ 67*(1+s)*(3-s) := by
  nlinarith only [sq_nonneg (933*s-433)]

/-- Conditioning a discrete reference law on an event costs minus the log of its mass.
Zero-weight elements are omitted from the support of the conditional law. -/
theorem event_divergence {I : Type*} (event : Finset I) (q : I → ℝ) (mass : ℝ)
    (positive : ∀ i ∈ event, 0 < q i) (hm : 0 < mass)
    (total : ∑ i ∈ event, q i = mass) :
    (∑ i ∈ event, (q i / mass) * Real.log ((q i / mass) / q i)) = -Real.log mass := by
  have local_eq (i : I) (hi : i ∈ event) :
      q i / mass / q i = mass⁻¹ := by
    have hq := positive i hi
    field_simp
  calc
    _ = ∑ i ∈ event, (q i / mass) * (-Real.log mass) := sum_congr rfl fun i hi => by
      rw [local_eq i hi, Real.log_inv]
    _ = _ := by rw [← sum_mul, ← sum_div, total, div_self hm.ne', one_mul]

/-- The total probability mass of masks used by few roots is small when every
root-mask atom is small. Both cap and per-mask cardinality are uniform. -/
theorem unpopular_mass {M Y : Type*} (masks : Finset M) (roots : M → Finset Y)
    (p : M → Y → ℝ) (atom : ℝ) (maxRoots : ℕ) (ha : 0 ≤ atom)
    (few : ∀ m ∈ masks, (roots m).card ≤ maxRoots)
    (small : ∀ m ∈ masks, ∀ y ∈ roots m, p m y ≤ atom) :
    (∑ m ∈ masks, ∑ y ∈ roots m, p m y) ≤
      (masks.card : ℝ) * ((maxRoots : ℝ) * atom) := by
  calc
    _ ≤ ∑ _m ∈ masks, (maxRoots : ℝ) * atom := sum_le_sum fun m hm => by
      calc
        _ ≤ ∑ _y ∈ roots m, atom := sum_le_sum (small m hm)
        _ = ((roots m).card : ℝ) * atom := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few m hm) ha
    _ = _ := by simp

#print axioms SevenCycle.ActualExtensionMasks.weak_curvature
#print axioms SevenCycle.ActualExtensionMasks.strong_curvature
#print axioms SevenCycle.ActualExtensionMasks.event_divergence
#print axioms SevenCycle.ActualExtensionMasks.unpopular_mass

end
end SevenCycle.ActualExtensionMasks
