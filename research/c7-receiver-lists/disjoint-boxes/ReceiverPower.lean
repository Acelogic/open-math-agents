import ReceiverMoment

/-! Interpolation of two estimates on the Fourier coefficients of the squared
receiver load. The two operator estimates are inputs, not axioms. -/
namespace SevenCycle.ReceiverPower
open Finset
noncomputable section

/-- The interpolation weights for the two dual estimates are 49/52 and 3/52. -/
theorem interpolate {ι : Type} (S : Finset ι) (a b z : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (rel : ∀ i ∈ S, z i ^ 52 ≤ a i ^ 49 * b i ^ 3) :
    (∑ i ∈ S, z i)^52 ≤ (∑ i ∈ S, a i)^49 * (∑ i ∈ S, b i)^3 := by
  have lift (x : ℝ) (pos : 0 ≤ x) (u : ℝ) (m : ℕ) (h : u * 52 = m) :
      (x ^ u) ^ (52:ℕ) = x ^ m := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul pos]
    push_cast
    rw [h,Real.rpow_natCast]
  have point (i) (hi : i ∈ S) : z i ≤ a i ^ (49/52:ℝ) * b i ^ (3/52:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 52 ≠ 0)
      (mul_nonneg (Real.rpow_nonneg (ha i hi) _) (Real.rpow_nonneg (hb i hi) _))
    rw [mul_pow,lift _ (ha i hi) _ 49 (by norm_num),lift _ (hb i hi) _ 3 (by norm_num)]
    exact rel i hi
  have pq : Real.HolderConjugate (52/49:ℝ) (52/3:ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S pq
    (f := fun i => a i ^ (49/52:ℝ)) (g := fun i => b i ^ (3/52:ℝ))
    (fun i hi => Real.rpow_nonneg (ha i hi) _) (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have simpl (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (p q : ℝ) (hpq : p*q=1) :
      ∑ i ∈ S, (f i ^ p)^q = ∑ i ∈ S, f i := by
    apply sum_congr rfl
    intro i hi
    rw [←Real.rpow_mul (hf i hi),hpq,Real.rpow_one]
  rw [simpl a ha _ _ (by norm_num),simpl b hb _ _ (by norm_num)] at h
  have r := pow_le_pow_left₀ (sum_nonneg hz) ((sum_le_sum point).trans h) 52
  rw [mul_pow,lift _ (sum_nonneg ha) _ 49 (by norm_num),
      lift _ (sum_nonneg hb) _ 3 (by norm_num)] at r
  exact r

/-- U is the uniform average of g^3 and A the uniform average of g.
The three hypotheses are Cauchy-Schwarz and the two dual estimates. -/
theorem cubic_gain {ι : Type} (S : Finset ι) (a b z : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (rel : ∀ i ∈ S, z i ^ 52 ≤ a i ^ 49 * b i ^ 3)
    {A U : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (cs : U^2 ≤ A * ∑ i ∈ S, z i)
    (weighted : ∑ i ∈ S, a i ≤ U)
    (uniform : (∑ i ∈ S, b i)^3 ≤ U^4) :
    U^51 ≤ A^52 := by
  rcases hU.eq_or_lt with eq|pos
  · rw [←eq,zero_pow (by decide : 51 ≠ 0)]; exact pow_nonneg hA _
  have zbound := (interpolate S a b z ha hb hz rel).trans
    (mul_le_mul (pow_le_pow_left₀ (sum_nonneg ha) weighted 49) uniform
      (pow_nonneg (sum_nonneg hb) _) (pow_nonneg hU _))
  have both := pow_le_pow_left₀ (sq_nonneg U) cs 52
  rw [mul_pow] at both
  apply (mul_le_mul_iff_left₀ (pow_pos pos 53)).mp
  calc
    U^51 * U^53 = (U^2)^52 := by ring
    _ ≤ A^52 * (∑ i ∈ S, z i)^52 := both
    _ ≤ A^52 * (U^49 * U^4) := mul_le_mul_of_nonneg_left zbound (pow_nonneg hA _)
    _ = _ := by ring

end
end SevenCycle.ReceiverPower

#print axioms SevenCycle.ReceiverPower.interpolate
#print axioms SevenCycle.ReceiverPower.cubic_gain
