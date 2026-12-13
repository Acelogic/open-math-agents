import ThreeEstimates

/-!
Choose a fixed small fraction of the scale allowed by the pair
problem. There is no dependence on code integrality here.
-/
namespace SevenCycle.ThreeScale
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeEstimates
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W] {g : W → ℝ} {L : ℝ}

def a (L : ℝ) := 1 / (100*L)
def m (g : W → ℝ) (L : ℝ) := a L * (size W - bias g)
def b (g : W → ℝ) (L : ℝ) := a L * (m g L - 1) / (size W - 2*bias g)

theorem large (h : Setup g L) : 0 < L := by linarith [h.large]

theorem denom (h : Setup g L) : 0 < size W - 2*bias g := by linarith [h.small,h.large,h.total]

theorem a_pos (h : Setup g L) : 0 < a L := by
  have := large h
  unfold a
  positivity

theorem a_eq (h : Setup g L) : a L * L = 1/100 := by
  have := large h
  unfold a; field_simp

theorem a_top (h : Setup g L) : a L ≤ 1/100 := by
  nlinarith [a_eq h,a_pos h,h.large]

theorem enough (h : Setup g L) : 1 ≤ m g L := by
  unfold m
  linarith only [mul_le_mul_of_nonneg_left h.small (a_pos h).le,
    mul_le_mul_of_nonneg_left h.total (a_pos h).le,a_eq h]

theorem b_nn (h : Setup g L) : 0 ≤ b g L :=
  div_nonneg (mul_nonneg (a_pos h).le (sub_nonneg.mpr (enough h))) (denom h).le

theorem b_eq (h : Setup g L) : b g L * (size W - 2*bias g) = a L*(m g L-1) := by
  rw [b,div_mul_cancel₀ _ (denom h).ne']

theorem b_top (h : Setup g L) : b g L ≤ 2*a L^2 := by
  have u : 0 ≤ a L := (a_pos h).le
  apply le_of_mul_le_mul_right _ (denom h)
  rw [b_eq h,m]
  linarith only [u,mul_nonneg (sq_nonneg (a L)) (by linarith [h.small,h.large,h.total] :
    0 ≤ size W - 3*bias g)]

theorem cost (h : Setup g L) : b g L * (14*L) ≤ a L := by
  have u := mul_le_mul_of_nonneg_right (b_top h) (by linarith [h.large] : 0 ≤ 14*L)
  linarith only [u,congrArg (fun x => a L*x) (a_eq h),a_pos h]

theorem room (h : Setup g L) : 6 * b g L ≤ a L := by
  linarith only [cost h,mul_nonneg (b_nn h) (by linarith [h.large] : 0 ≤ 14*L-6)]

theorem scale_large (h : Setup g L) : size W / L / 100 ≤ m g L + 1 := by
  have l := large h
  rw [m,a]
  field_simp
  linarith [h.total]

end

end SevenCycle.ThreeScale

#print axioms SevenCycle.ThreeScale.large
#print axioms SevenCycle.ThreeScale.denom
#print axioms SevenCycle.ThreeScale.a_pos
#print axioms SevenCycle.ThreeScale.a_eq
#print axioms SevenCycle.ThreeScale.a_top
#print axioms SevenCycle.ThreeScale.enough
#print axioms SevenCycle.ThreeScale.b_nn
#print axioms SevenCycle.ThreeScale.b_eq
#print axioms SevenCycle.ThreeScale.b_top
#print axioms SevenCycle.ThreeScale.cost
#print axioms SevenCycle.ThreeScale.room
#print axioms SevenCycle.ThreeScale.scale_large
