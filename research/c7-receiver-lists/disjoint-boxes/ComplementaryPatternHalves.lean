import Mathlib

/-! Finite bounds for joining two seven-cycle configurations on complementary halves. -/
namespace SevenCycle.ComplementaryPatternHalves

open Finset
noncomputable section

/-- A pointwise cap on incoming configurations bounds the whole joined count,
including any restriction on the configurations counted by the second factor. -/
theorem bridge_upper {V : Type*} (bridges : Finset V) (first second : V → ℝ) (cap : ℝ)
    (incoming : ∀ v ∈ bridges, first v ≤ cap)
    (nonnegative : ∀ v ∈ bridges, 0 ≤ second v) :
    (∑ v ∈ bridges, first v * second v) ≤ cap * ∑ v ∈ bridges, second v := by
  rw [mul_sum]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (incoming v hv) (nonnegative v hv)

/-- A transitive average can align two libraries of configurations. The balance
hypothesis records the total outgoing count seen from each bridge as the
second library ranges over its coordinate permutations. -/
theorem alignment {G V : Type*} (actions : Finset G) (bridges : Finset V)
    (present : actions.Nonempty) (first second : V → ℝ) (act : G → V → V) (total : ℝ)
    (balanced : ∀ v ∈ bridges, ∑ g ∈ actions, second (act g v) = total) :
    ∃ g ∈ actions, (∑ v ∈ bridges, first v) * total ≤
      (actions.card : ℝ) * ∑ v ∈ bridges, first v * second (act g v) := by
  let score (g : G) := ∑ v ∈ bridges, first v * second (act g v)
  obtain ⟨g, hg, best⟩ := exists_max_image actions score present
  refine ⟨g, hg, ?_⟩
  calc
    _ = ∑ v ∈ bridges, first v * total := by rw [sum_mul]
    _ = ∑ v ∈ bridges, ∑ h ∈ actions, first v * second (act h v) := by
      apply sum_congr rfl
      intro v hv
      rw [← mul_sum, balanced v hv]
    _ = ∑ h ∈ actions, score h := sum_comm
    _ ≤ ∑ _ ∈ actions, score g := sum_le_sum fun h hh => best h hh
    _ = _ := by simp [score]

/-- Pointwise comparison of the excess of two scaled masses. Summing this
comparison for the two Jordan parts gives the finite kernel contraction. -/
theorem scaled_excess (a b x y : ℝ) (hba : b ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    max (b*y - a*x) 0 ≤ b * max (y-x) 0 := by
  apply max_le
  · calc
      b*y - a*x ≤ b*(y-x) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hba) hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  · exact mul_nonneg hb (le_max_right _ _)

#print axioms SevenCycle.ComplementaryPatternHalves.bridge_upper
#print axioms SevenCycle.ComplementaryPatternHalves.alignment
#print axioms SevenCycle.ComplementaryPatternHalves.scaled_excess

end
end SevenCycle.ComplementaryPatternHalves
