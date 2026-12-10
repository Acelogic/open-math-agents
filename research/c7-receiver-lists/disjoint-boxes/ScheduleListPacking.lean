import Mathlib

/-! Finite packing and joint-type estimates for the seven-cycle schedule argument. -/
namespace SevenCycle.ScheduleListPacking

open Finset
noncomputable section

/-- A strict local priority minimum cannot be adjacent to another such minimum. -/
theorem separated_minima {V : Type*} (conflict : V → V → Prop)
    (symm : ∀ x y, conflict x y → conflict y x) (priority : V → ℕ)
    {x y : V} (hx : ∀ z, conflict x z → priority x < priority z)
    (hy : ∀ z, conflict y z → priority y < priority z) : ¬ conflict x y := by
  intro edge
  exact (lt_asymm (hx y edge)) (hy x (symm x y edge))

/-- A maximal distance-two separated subfamily covers with its radius-two balls. -/
theorem cover_count {V : Type*} [DecidableEq V] (sites centers : Finset V)
    (ball : V → Finset V) (bound : ℕ) (cover : sites ⊆ centers.biUnion ball)
    (small : ∀ x ∈ centers, (ball x).card ≤ bound) :
    sites.card ≤ centers.card * bound := by
  calc
    _ ≤ (centers.biUnion ball).card := card_le_card cover
    _ ≤ ∑ x ∈ centers, (ball x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ centers, bound := sum_le_sum small
    _ = _ := by simp

/-- If the sum of the exception counts is smaller than the experiment space,
one outcome satisfies every test at once. -/
theorem simultaneous_tests {Ω I : Type*} [DecidableEq Ω] (space : Finset Ω)
    (tests : Finset I) (exception : I → Finset Ω)
    (small : (∑ i ∈ tests, (exception i).card) < space.card) :
    ∃ w ∈ space, ∀ i ∈ tests, w ∉ exception i := by
  obtain ⟨w, hw, avoid⟩ := exists_mem_notMem_of_card_lt_card
    ((card_biUnion_le (s := tests) (t := exception)).trans_lt small)
  exact ⟨w, hw, fun i hi inside => avoid (mem_biUnion.mpr ⟨i, hi, inside⟩)⟩

/-- Double-counting the tuples of schedules and their common serving words. -/
theorem shared_word {Y U : Type*} (words : Finset Y) (tuples : Finset U)
    (count : Y → U → ℝ) (perWord : ℝ) (existsTuple : tuples.Nonempty)
    (many : ∀ y ∈ words, perWord ≤ ∑ u ∈ tuples, count y u) :
    ∃ u ∈ tuples, (words.card : ℝ) * perWord ≤
        (tuples.card : ℝ) * (∑ y ∈ words, count y u) := by
  obtain ⟨u, hu, maximal⟩ := exists_max_image tuples (fun v => ∑ y ∈ words, count y v) existsTuple
  refine ⟨u, hu, ?_⟩
  calc
    _ = ∑ _y ∈ words, perWord := by simp
    _ ≤ ∑ y ∈ words, ∑ v ∈ tuples, count y v := sum_le_sum many
    _ = ∑ v ∈ tuples, ∑ y ∈ words, count y v := sum_comm
    _ ≤ ∑ _v ∈ tuples, ∑ y ∈ words, count y u := sum_le_sum maximal
    _ = _ := by simp

/-- The packed incidence lower bound divided by the sampled list ceiling. -/
theorem equalized_rate (bound schedules candidates : ℝ)
    (hb : 0 < bound) (hs : 0 < schedules) (hc : 0 < candidates) :
    schedules * candidates / (schedules * candidates / bound) = bound := by
  field_simp

/-- A wildcard would need the first two pin moments of its two specified letters. -/
theorem two_pin_moments {a b w : ℝ}
    (first : 2*w = a+b) (second : 2*w^2 = a^2+b^2) : a = b ∧ b = w := by
  have hw : w = (a+b)/2 := by linarith
  rw [hw] at second
  have diff : (a-b)^2 = 0 := by nlinarith only [second]
  have equal : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp diff)
  exact ⟨equal, by linarith⟩

/-- Two schedules drawn conditionally on one shared word have too little
strong pin overlap to share any balanced root. -/
theorem pair_geometry :
    ((1:ℚ)/8)^2/7 + 4*((1:ℚ)/16)^2/7 + ((3:ℚ)/8)^2/7 = 11/448 ∧
    (11:ℚ)/448 < 2*(3/28)-1/7 ∧
    (4*((5:ℚ)/8)^2+12*((1:ℚ)/8)^2+6*((1:ℚ)/2)^2)/7 = 13/28 := by
  norm_num

/-- The finite entropy change-of-measure bound used for every extra pilot label.
The normalizer may include points outside the positive support of p. -/
theorem log_potential_bound {I : Type*} (s : Finset I) (p q hit : I → ℝ) (M : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i) (hh : ∀ i ∈ s, 0 < hit i)
    (hM : 0 < M) (total : ∑ i ∈ s, p i = 1)
    (normalizer : ∑ i ∈ s, q i * hit i ≤ M) :
    ∑ i ∈ s, p i * Real.log (hit i) ≤
      (∑ i ∈ s, p i * Real.log (p i / q i)) + Real.log M := by
  have point (i : I) (hi : i ∈ s) :
      p i * Real.log (hit i) ≤ p i * Real.log (p i / q i) + p i * Real.log M +
        (q i * hit i / M - p i) := by
    have pp := hp i hi
    have pq := hq i hi
    have ph := hh i hi
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < q i * hit i / (p i * M) by positivity)) pp.le
    have rhs : p i * (q i * hit i / (p i * M) - 1) = q i * hit i / M - p i := by
      field_simp
    rw [rhs, Real.log_div (mul_ne_zero pq.ne' ph.ne') (mul_ne_zero pp.ne' hM.ne'),
      Real.log_mul pq.ne' ph.ne', Real.log_mul pp.ne' hM.ne'] at h
    rw [Real.log_div pp.ne' pq.ne']
    linarith
  have bound := sum_le_sum point
  have scaled : (∑ i ∈ s, q i * hit i) / M ≤ 1 := (div_le_one hM).2 normalizer
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, total,
      one_mul] at bound
  linarith

#print axioms SevenCycle.ScheduleListPacking.separated_minima
#print axioms SevenCycle.ScheduleListPacking.cover_count
#print axioms SevenCycle.ScheduleListPacking.simultaneous_tests
#print axioms SevenCycle.ScheduleListPacking.shared_word
#print axioms SevenCycle.ScheduleListPacking.equalized_rate
#print axioms SevenCycle.ScheduleListPacking.two_pin_moments
#print axioms SevenCycle.ScheduleListPacking.pair_geometry
#print axioms SevenCycle.ScheduleListPacking.log_potential_bound

end
end SevenCycle.ScheduleListPacking
