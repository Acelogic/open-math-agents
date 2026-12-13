import ThreeScale
import ThreeForm

/-!
The centered matrix is built from a diagonal, corrected triangles,
and a rank-one subtraction. Its rows sum to zero. It lies between
zero and twice its uncentered diagonal in quadratic-form order.
-/
namespace SevenCycle.ThreeMatrix
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeEstimates SevenCycle.ThreeWeights
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm
noncomputable section
variable {W : Type} [AddGroup W] [Fintype W] [DecidableEq W]
  {g v : W → ℝ} {L : ℝ}

def centerMat (g v : W → ℝ) (L : ℝ) (x y : W) :=
  a L * (if x=y then g x else 0) + b g L * tri g v x y - a L^2*(g x*g y)

theorem mirror (h : Balanced g v L) (x y : W) :
    centerMat g v L x y = centerMat g v L y x := by
  by_cases e : x=y
  · rw [e]
  rw [centerMat,centerMat,if_neg e,if_neg (Ne.symm e),flip h,mul_comm (g x)]

theorem root (h : Balanced g v L) (x : W) : centerMat g v L x 0 = 0 := by
  by_cases hx : x=0 <;> simp [centerMat,zero h,h.data.zero,hx]

theorem row_zero (h : Balanced g v L) (x : W) : ∑ y, centerMat g v L x y = 0 := by
  simp only [centerMat,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_ite_eq,mem_univ,
    if_true,row h,rows h.data]
  have d := b_eq h.data
  unfold m at d
  linear_combination g x * d

omit [AddGroup W] in
theorem form_diag (g u : W → ℝ) :
    form (fun x y => if x=y then g x else 0) u = weight g u := by
  simp only [form,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  apply sum_congr rfl
  intro x _
  ring

theorem evaluate (g v u : W → ℝ) (L : ℝ) :
    form (centerMat g v L) u =
      a L*weight g u + b g L*form (tri g v) u - a L^2 * ip g u ^ 2 := by
  unfold centerMat
  rw [ThreeForm.diff,ThreeForm.add,ThreeForm.scale,ThreeForm.scale,ThreeForm.scale,
    form_diag,rank_one]

theorem bounds (h : Balanced g v L) (u : W → ℝ) :
    0 ≤ form (centerMat g v L) u ∧ form (centerMat g v L) u ≤ 2*a L * weight g u := by
  have q : 0 < ∑ x, g x := by rw [rows h.data]; linarith [h.data.small,h.data.large,h.data.total]
  obtain ⟨c,hc,hw⟩ := center g u q
  let w := fun x => u x - c
  have kw (x : W) : ∑ y, centerMat g v L x y * 1 = 0 := by
    simp only [mul_one,row_zero h]
  have e : form (centerMat g v L) w = form (centerMat g v L) u := by
    simpa only [mul_one] using killed (mirror h) (fun _ => 1) kw u c
  have v0 : ip g w = 0 := hc
  have mv : |b g L * form (tri g v) w| ≤ a L * weight g w := by
    rw [abs_mul,abs_of_nonneg (b_nn h.data)]
    apply le_trans (mul_le_mul_of_nonneg_left (small_tri h w hc) (b_nn h.data))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost h.data) (wt_nn h.data w)
  rw [←e,evaluate,v0]
  have p : weight g w ≤ weight g u := hw
  have b0 := mul_le_mul_of_nonneg_left p (a_pos h.data).le
  constructor <;> linarith only [(abs_le.mp mv).1,(abs_le.mp mv).2,b0]

theorem small (h : Balanced g v L) (u : W → ℝ) :
    form (centerMat g v L) u ≤ 1/2*en u := by
  have p : weight g u ≤ 2*en u := by
    rw [weight,en,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.data.bound x) (sq_nonneg _)
  apply le_trans (bounds h u).2
  have e := mul_le_mul_of_nonneg_right (a_top h.data) (en_nn u)
  linarith only [mul_le_mul_of_nonneg_left p (a_pos h.data).le,e,en_nn u]

end

end SevenCycle.ThreeMatrix

#print axioms SevenCycle.ThreeMatrix.mirror
#print axioms SevenCycle.ThreeMatrix.root
#print axioms SevenCycle.ThreeMatrix.row_zero
#print axioms SevenCycle.ThreeMatrix.form_diag
#print axioms SevenCycle.ThreeMatrix.evaluate
#print axioms SevenCycle.ThreeMatrix.bounds
#print axioms SevenCycle.ThreeMatrix.small
