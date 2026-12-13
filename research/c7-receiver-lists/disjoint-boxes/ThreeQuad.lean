import ThreeWeights

/-!
On the subspace with zero weighted mean the triangle quadratic form
is small compared with the diagonal. This uses a convolution bound
for the original weights and an absolute sum bound for their change.
-/
namespace SevenCycle.ThreeQuad
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeEstimates SevenCycle.ThreeWeights
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W] {g v : W → ℝ} {L : ℝ}

theorem absolute (f u : W → ℝ) : |ip u (conv f u)| ≤ (∑ x, |f x|) * en u := by
  have row (x : W) : ∑ y, |f (x-y)| = ∑ y, |f y| := conv_const (fun y => |f y|) x
  have col (y : W) : ∑ x, |f (x-y)| = ∑ x, |f x| :=
    Equiv.sum_comp (Equiv.subRight y) (fun y => |f y|)
  simp only [ip,conv,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ x, ∑ y, (|f (x-y)| * u x^2 + |f (x-y)| * u y^2)/2 := by
      apply sum_le_sum
      intro x _
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro y _
      rw [abs_mul,abs_mul]
      have z := mul_nonneg (abs_nonneg (f (x-y))) (sq_nonneg (|u x| - |u y|))
      rw [sub_sq,sq_abs,sq_abs] at z
      linarith only [z]
    _ = _ := by
      simp only [←sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun x y => |f (x-y)| * u y ^ 2)]
      simp only [←sum_mul,row,col,←mul_sum,en]
      ring

theorem adjustment (h : Balanced g v L) (u : W → ℝ) :
    |ip u (conv (wt g v) u)| ≤ 4*L * en u := by
  apply le_trans (absolute _ _)
  apply mul_le_mul_of_nonneg_right _ (en_nn _)
  have e (x : W) : |wt g v x| = g x * |v x| := by
    rw [wt,abs_mul,abs_of_nonneg (h.data.nn x)]
  simp only [e]
  exact h.total

theorem shrink (h : Balanced g v L) (u : W → ℝ) : en (wt v u) ≤ en u := by
  apply sum_le_sum
  intro x _
  rw [wt,mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  have s := abs_le.mp (h.small x)
  nlinarith

theorem centered (h : Setup g L) (u w : W → ℝ) (hz : ∑ x, u x = 0)
    (he : en w ≤ en u) : |ip w (conv g u)| ≤ L*en u := by
  have e : ip w (conv g u) = -ip w (conv (deficit g) u) := by
    simp only [ip,zero_mean g u,hz,zero_sub,mul_neg,sum_neg_distrib]
  rw [e,abs_neg]
  exact quad h w u he

def form (A : W → W → ℝ) (w : W → ℝ) := ∑ x, ∑ y, w x * A x y * w y

theorem formula (h : Balanced g v L) (w : W → ℝ) :
    form (tri g v) w =
    ip (wt g w) (conv g (wt g w)) + 2*ip (wt v (wt g w)) (conv g (wt g w))
    + ip (wt g w) (conv (wt g v) (wt g w)) := by
  have e := conv_flip h.data.symm (wt g w) (wt v (wt g w))
  rw [two_mul]
  nth_rw 1 [←e]
  simp only [form,ip,conv,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold tri factor wt
  ring

theorem small_tri (h : Balanced g v L) (w : W → ℝ) (hz : ∑ x, wt g w x = 0) :
    |form (tri g v) w| ≤ 14*L * weight g w := by
  have a := abs_le.mp (centered h.data _ _ hz le_rfl)
  have b := abs_le.mp (centered h.data _ _ hz (shrink h _))
  have c := abs_le.mp (adjustment h (wt g w))
  have d := mul_le_mul_of_nonneg_left (wt_bound h.data w)
    (by linarith [h.data.large] : 0 ≤ L)
  rw [formula h,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d]

end

end SevenCycle.ThreeQuad

#print axioms SevenCycle.ThreeQuad.absolute
#print axioms SevenCycle.ThreeQuad.adjustment
#print axioms SevenCycle.ThreeQuad.shrink
#print axioms SevenCycle.ThreeQuad.centered
#print axioms SevenCycle.ThreeQuad.formula
#print axioms SevenCycle.ThreeQuad.small_tri
