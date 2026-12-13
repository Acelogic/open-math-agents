import ThreeCounts

/-!
Both three-point matrices are positive semidefinite. For the second
matrix use its zero column to make a test vector orthogonal to the
frequency vector.
-/
namespace SevenCycle.ThreePositive
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeEstimates SevenCycle.ThreeWeights
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm SevenCycle.ThreeMatrix
  SevenCycle.ThreeCounts
noncomputable section
variable {W : Type} [AddGroup W] [Fintype W] [DecidableEq W]
  {g v : W → ℝ} {L : ℝ}

theorem joint_form (g v : W → ℝ) (L : ℝ) (u : W → ℝ) :
    form (joint g v L) u = ip (freq g L) u ^ 2 + form (centerMat g v L) u := by
  unfold joint
  rw [ThreeForm.add,rank_one]

theorem joint_pos (h : Balanced g v L) : (Matrix.of (joint g v L)).PosSemidef := by
  apply ThreeForm.positive (swap h)
  intro u
  rw [joint_form]
  exact add_nonneg (sq_nonneg _) (bounds h u).1

theorem ident (u : W → ℝ) : form (fun x y => atZero (x-y)) u = en u := by
  simp only [form,atZero,sub_eq_zero,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    sum_ite_eq,mem_univ,if_true,en,sq]

theorem base (h : Setup g L) (u : W → ℝ) :
    1/2 * en u ≤ form (fun x y => freq g L (x-y)) u := by
  have e : form (fun x y => g (x-y)) u = ip u (conv g u) := by
    simp only [form,ip,conv,mul_sum,mul_assoc]
  unfold freq
  rw [ThreeForm.add,ident,ThreeForm.scale,e]
  have w := mul_le_mul_of_nonneg_left (below h u) (a_pos h).le
  rw [←mul_assoc,mul_neg,a_eq h] at w
  linarith [en_nn u]

theorem rest_pos (h : Balanced g v L) : (Matrix.of (rest g v L)).PosSemidef := by
  have sym (x y : W) : rest g v L x y = rest g v L y x := by
    rw [rest,rest,←neg_sub x y,even h.data,swap h]
  apply ThreeForm.positive sym
  intro u
  have z (x : W) : ∑ y, rest g v L x y * atZero y = 0 := by
    simp only [atZero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,rest,sub_zero,
      origin h,sub_self]
  let w := fun x => u x - ip (freq g L) u * atZero x
  have e : form (rest g v L) w = form (rest g v L) u :=
    killed sym atZero z u _
  have eq : ip (freq g L) w = 0 := by
    simp only [ip,w,atZero,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      sum_ite_eq',mem_univ,if_true,at0 h.data,one_mul,sub_self]
  rw [←e]
  unfold rest
  rw [ThreeForm.diff,joint_form,eq,zero_pow (by decide : 2 ≠ 0),zero_add,sub_nonneg]
  exact (small h w).trans (base h.data w)

end

end SevenCycle.ThreePositive

#print axioms SevenCycle.ThreePositive.joint_form
#print axioms SevenCycle.ThreePositive.joint_pos
#print axioms SevenCycle.ThreePositive.ident
#print axioms SevenCycle.ThreePositive.base
#print axioms SevenCycle.ThreePositive.rest_pos
