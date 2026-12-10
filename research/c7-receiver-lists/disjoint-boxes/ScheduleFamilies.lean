import Mathlib

/-! Finite counting used in the schedule packing and co-occurrence bounds for C₇. -/
namespace SevenCycle.ScheduleFamilies

open Finset
noncomputable section

/-- Two schedules compatible with one root force pins only inside that root's six-set. -/
theorem compatible_pin_intersection {I : Type*} [DecidableEq I] (a b six : Finset I)
    (ha : a ⊆ six) (hb : b ⊆ six) :
    a.card + b.card ≤ six.card + (a ∩ b).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset ha hb)) _

/-- For a binary column on a list this expression is the number of ordered pairs
that disagree. The algebraic identity also holds for real inputs. -/
theorem column_distance {V : Type*} (list : Finset V) (bit : V → ℝ) :
    (∑ a ∈ list, ∑ b ∈ list, (bit a*(1-bit b)+(1-bit a)*bit b)) =
      2*(∑ a ∈ list, bit a)*((list.card : ℝ)-∑ a ∈ list, bit a) := by
  have complement : ∑ a ∈ list, (1-bit a) = (list.card : ℝ)-∑ a ∈ list, bit a := by
    simp [sum_sub_distrib]
  calc
    _ = ∑ a ∈ list, (bit a*(∑ b ∈ list, (1-bit b))+(1-bit a)*(∑ b ∈ list, bit b)) := by
      simp_rw [sum_add_distrib, ← mul_sum]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, complement]; ring

/-- On any class of sites with prescribed mean q, the contribution to the
normalized ordered-pair distance is bounded by twice the Bernoulli variance. -/
theorem average_bernoulli {I : Type*} (sites : Finset I) (v : I → ℝ) (q : ℝ)
    (mean : ∑ i ∈ sites, v i = (sites.card : ℝ)*q) :
    ∑ i ∈ sites, v i*(1-v i) ≤ (sites.card : ℝ)*(q*(1-q)) := by
  have centered : ∑ i ∈ sites, (v i-q) = 0 := by simp [sum_sub_distrib, mean]
  have shift : (∑ i ∈ sites, (1-2*q)*(v i-q)) = 0 := by rw [← mul_sum, centered, mul_zero]
  calc
    _ ≤ ∑ i ∈ sites, (q*(1-q)+(1-2*q)*(v i-q)) := sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (v i-q)]
    _ = _ := by rw [sum_add_distrib, shift]; simp

/-- Plotkin list bound after accounting for diagonal ordered pairs. -/
theorem plotkin_list (size gap within : ℝ) (nonempty : 0 < size)
    (distance_budget : gap*size*(size-1) ≤ within*size^2) :
    (gap-within)*size ≤ gap := by
  by_contra! h
  have contradiction := mul_lt_mul_of_pos_right h nonempty
  nlinarith only [distance_budget, contradiction]

/-- The monochromatic list bounds for the two schedule restrictions. -/
theorem monochrome_constants :
    (1:ℚ)/28-(6/7)*(1/23)*(22/23)=1/14812 ∧
      (1:ℚ)/28-(1/27)*(26/27)=1/20412 ∧
      (1:ℚ)/28/(1/14812)=529 ∧ (1:ℚ)/28/(1/20412)=729 := by norm_num

/-- If the number of incidences exceeds the contribution from low-service words,
a bound on the service of each high word forces their number. -/
theorem service_count (incidences lowContribution highWords cap : ℝ)
    (hc : 0 < cap) (bound : incidences ≤ lowContribution+highWords*cap) :
    (incidences-lowContribution)/cap ≤ highWords := by
  apply (div_le_iff₀ hc).2
  linarith

#print axioms SevenCycle.ScheduleFamilies.compatible_pin_intersection
#print axioms SevenCycle.ScheduleFamilies.column_distance
#print axioms SevenCycle.ScheduleFamilies.average_bernoulli
#print axioms SevenCycle.ScheduleFamilies.plotkin_list
#print axioms SevenCycle.ScheduleFamilies.monochrome_constants
#print axioms SevenCycle.ScheduleFamilies.service_count

end
end SevenCycle.ScheduleFamilies
