import Mathlib

/-! Finite spectral estimates for paths sharing a completion label. -/
namespace SevenCycle.CompletionLabelPaths

open Finset
open scoped InnerProductSpace
noncomputable section

/-- Three doublings bound the normalized eight-step walk mass of a symmetric
kernel using only its one-step mass. The filtered kernel may be indefinite. -/
theorem eight_step_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (v : E) (hv : ‖v‖ = 1) :
    ⟪v, A v⟫_ℝ ^ 8 ≤ ⟪v, (A ^ 8) v⟫_ℝ := by
  have double (k : ℕ) : ⟪v, (A ^ k) v⟫_ℝ ^ 2 ≤ ⟪v, (A ^ (k+k)) v⟫_ℝ := by
    have cs := abs_real_inner_le_norm v ((A ^ k) v)
    rw [hv, one_mul] at cs
    calc
      _ ≤ ‖(A ^ k) v‖^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) cs 2
      _ = ⟪(A ^ k) v, (A ^ k) v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        rw [pow_add]
        exact (hA.pow k) v ((A ^ k) v)
  have h1 : ⟪v, A v⟫_ℝ ^ 2 ≤ ⟪v, (A ^ 2) v⟫_ℝ := by simpa using double 1
  have h2 : ⟪v, (A ^ 2) v⟫_ℝ ^ 2 ≤ ⟪v, (A ^ 4) v⟫_ℝ := double 2
  have h4 : ⟪v, (A ^ 4) v⟫_ℝ ^ 2 ≤ ⟪v, (A ^ 8) v⟫_ℝ := double 4
  have mid := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
  calc
    _ = ((⟪v, A v⟫_ℝ ^ 2)^2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) mid 2).trans h4

/-- The raw triple in one marker class induces one edge and one isolated
vertex. This is the exact handle bound after clearing its denominator. -/
theorem three_letter_compression (b x y z : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (1+b)*(x+y+z)^2 ≤ (3+b)*(x^2+y^2+z^2+2*b*y*z) := by
  have h : 0 ≤ (3+b)*(1-b)*(y-z)^2 :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hb1)) (sq_nonneg _)
  nlinarith only [h, sq_nonneg (2*x-(1+b)*(y+z))]

/-- Powers of the unfiltered positive Gram matrix can be bounded before
restriction to a repeated profile. This is its spectral quadratic form. -/
theorem power_compression {I : Type*} (modes : Finset I) (weight eigen : I → ℝ)
    (cap : ℝ) (k : ℕ) (hw : ∀ i ∈ modes, 0 ≤ weight i)
    (he : ∀ i ∈ modes, 0 ≤ eigen i) (hc : ∀ i ∈ modes, eigen i ≤ cap) :
    (∑ i ∈ modes, weight i * eigen i ^ (k+1)) ≤
      cap^k * ∑ i ∈ modes, weight i * eigen i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ = (weight i * eigen i) * eigen i ^ k := by rw [pow_succ]; ring
    _ ≤ (weight i * eigen i) * cap^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he i hi) (hc i hi) k)
        (mul_nonneg (hw i hi) (he i hi))
    _ = _ := by ring

/-- A maximal collection of paths with disjoint profiles meets every allowed
path. A bound per profile then gives a lower bound for the packing size. -/
theorem profile_packing_count {X P : Type*} [DecidableEq P] (all chosen : Finset X)
    (profile : X → Finset P) (width load : ℕ)
    (hits : ∀ x ∈ all, ∃ y ∈ chosen, ∃ p ∈ profile y, p ∈ profile x)
    (size : ∀ y ∈ chosen, (profile y).card ≤ width)
    (usage : ∀ p, (all.filter fun x => p ∈ profile x).card ≤ load) :
    all.card ≤ chosen.card * (width * load) := by
  classical
  let users := fun p : P => all.filter fun x => p ∈ profile x
  have inside : all ⊆ chosen.biUnion (fun y => (profile y).biUnion users) := by
    intro x hx
    obtain ⟨y, hy, p, hp, hpx⟩ := hits x hx
    exact mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hpx⟩⟩⟩
  refine (card_le_card inside).trans (card_biUnion_le_card_mul chosen _ _ ?_)
  intro y hy
  exact (card_biUnion_le_card_mul (profile y) users load (fun p _ => usage p)).trans
    (Nat.mul_le_mul_right load (size y hy))

#print axioms SevenCycle.CompletionLabelPaths.eight_step_mass
#print axioms SevenCycle.CompletionLabelPaths.three_letter_compression
#print axioms SevenCycle.CompletionLabelPaths.power_compression
#print axioms SevenCycle.CompletionLabelPaths.profile_packing_count

end
end SevenCycle.CompletionLabelPaths
