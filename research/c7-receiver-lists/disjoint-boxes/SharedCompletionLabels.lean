import Mathlib

/-! Weighted counts of pairs of codewords sharing completion labels. -/
namespace SevenCycle.SharedCompletionLabels

open Finset
open scoped InnerProductSpace
noncomputable section

/-- Projecting on one unit handle bounds the whole pair energy inside a label. -/
theorem handle_energy {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (words : Finset X) (v : X → E) (h : E) (hh : ‖h‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (overlap : ∀ x ∈ words, a ≤ ⟪h, v x⟫_ℝ) :
    ((words.card : ℝ) * a)^2 ≤ ∑ x ∈ words, ∑ y ∈ words, ⟪v x, v y⟫_ℝ := by
  have lower : (words.card : ℝ) * a ≤ ⟪h, ∑ x ∈ words, v x⟫_ℝ := by
    rw [inner_sum]
    simpa using sum_le_sum overlap
  have cs := real_inner_le_norm h (∑ x ∈ words, v x)
  rw [hh, one_mul] at cs
  calc
    _ ≤ ‖∑ x ∈ words, v x‖^2 := pow_le_pow_left₀ (mul_nonneg (by positivity) ha) (lower.trans cs) 2
    _ = _ := by rw [← real_inner_self_eq_norm_sq]; simp_rw [sum_inner, inner_sum]

/-- Summing label energies weights each pair by its number of shared labels
when the membership weights are indicators. -/
theorem shared_pair_energy {X U : Type*} (words : Finset X) (labels : Finset U)
    (m : X → U → ℝ) (w : X → X → ℝ) :
    (∑ u ∈ labels, ∑ x ∈ words, ∑ y ∈ words, w x y * (m x u * m y u)) =
      ∑ x ∈ words, ∑ y ∈ words, w x y * ∑ u ∈ labels, m x u * m y u := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [mul_sum]

/-- A common lower bound on every label energy yields a quadratic lower
bound in the total number of word-label incidences. -/
theorem incidence_lower_bound {X U : Type*} (words : Finset X) (labels : Finset U)
    (m : X → U → ℝ) (w : X → X → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (lower : ∀ u ∈ labels, h * (∑ x ∈ words, m x u)^2 ≤
      ∑ x ∈ words, ∑ y ∈ words, w x y * (m x u * m y u)) :
    h * (∑ u ∈ labels, ∑ x ∈ words, m x u)^2 ≤
      (labels.card : ℝ) * ∑ x ∈ words, ∑ y ∈ words, w x y * ∑ u ∈ labels, m x u * m y u := by
  have cs : (∑ u ∈ labels, ∑ x ∈ words, m x u)^2 ≤
      (labels.card : ℝ) * ∑ u ∈ labels, (∑ x ∈ words, m x u)^2 :=
    sq_sum_le_card_mul_sum_sq
  calc
    _ ≤ h * ((labels.card : ℝ) * ∑ u ∈ labels, (∑ x ∈ words, m x u)^2) :=
      mul_le_mul_of_nonneg_left cs hh
    _ = (labels.card : ℝ) * ∑ u ∈ labels, h * (∑ x ∈ words, m x u)^2 := by
      rw [← mul_sum]; ring
    _ ≤ (labels.card : ℝ) * ∑ u ∈ labels, ∑ x ∈ words, ∑ y ∈ words,
        w x y * (m x u * m y u) := mul_le_mul_of_nonneg_left (sum_le_sum lower) (by positivity)
    _ = _ := by rw [shared_pair_energy]

/-- Every jointly compatible label has the same likelihood at both words.
Its total mass is at most their Bhattacharyya coefficient. -/
theorem compatible_label_affinity {U : Type*} (all compatible : Finset U)
    (inside : compatible ⊆ all) (p q : U → ℝ) (mass : ℝ) (hm : 0 ≤ mass)
    (hp : ∀ u ∈ compatible, p u = mass) (hq : ∀ u ∈ compatible, q u = mass) :
    (compatible.card : ℝ) * mass ≤ ∑ u ∈ all, Real.sqrt (p u * q u) := by
  calc
    _ = ∑ _u ∈ compatible, mass := by simp
    _ = ∑ u ∈ compatible, Real.sqrt (p u * q u) := by
      apply sum_congr rfl
      intro u hu
      rw [hp u hu, hq u hu, Real.sqrt_mul_self hm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Real.sqrt_nonneg _)

/-- Cross energies between two bins are bounded by geometric means of their
two populations. Summing charges each word once for each partner bin it uses. -/
theorem symmetric_bin_cost {P : Type*} (bins : Finset P) (a : P → P → ℝ)
    (ha : ∀ i ∈ bins, ∀ j ∈ bins, 0 ≤ a i j) :
    (∑ i ∈ bins, ∑ j ∈ bins, Real.sqrt (a i j) * Real.sqrt (a j i)) ≤
      ∑ i ∈ bins, ∑ j ∈ bins, a i j := by
  have bound : (∑ i ∈ bins, ∑ j ∈ bins, 2 * (Real.sqrt (a i j) * Real.sqrt (a j i))) ≤
      ∑ i ∈ bins, ∑ j ∈ bins, (a i j + a j i) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    nlinarith only [sq_nonneg (Real.sqrt (a i j) - Real.sqrt (a j i)),
      Real.sq_sqrt (ha i hi j hj), Real.sq_sqrt (ha j hj i hi)]
  simp_rw [← mul_sum] at bound
  simp_rw [sum_add_distrib] at bound
  have flip : (∑ i ∈ bins, ∑ j ∈ bins, a j i) = ∑ i ∈ bins, ∑ j ∈ bins, a i j := sum_comm
  rw [flip] at bound
  linarith

#print axioms SevenCycle.SharedCompletionLabels.handle_energy
#print axioms SevenCycle.SharedCompletionLabels.shared_pair_energy
#print axioms SevenCycle.SharedCompletionLabels.incidence_lower_bound
#print axioms SevenCycle.SharedCompletionLabels.compatible_label_affinity
#print axioms SevenCycle.SharedCompletionLabels.symmetric_bin_cost

end
end SevenCycle.SharedCompletionLabels
