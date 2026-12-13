import ThreeMatrix

/-!
Complete the triangle law with repeated points. Compare the two
resulting matrices with the unconditional two-point matrix.
-/
namespace SevenCycle.ThreeCounts
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeEstimates SevenCycle.ThreeWeights
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm SevenCycle.ThreeMatrix
noncomputable section
variable {W : Type} [AddGroup W] [Fintype W] [DecidableEq W]
  {g v : W → ℝ} {L : ℝ}

def atZero (x : W) : ℝ := if x = 0 then 1 else 0
def freq (g : W → ℝ) (L : ℝ) (x : W) := atZero x + a L * g x
def joint (g v : W → ℝ) (L : ℝ) (x y : W) :=
  freq g L x * freq g L y + centerMat g v L x y
def rest (g v : W → ℝ) (L : ℝ) (x y : W) := freq g L (x-y) - joint g v L x y

theorem at0 (h : Setup g L) : freq g L 0 = 1 := by
  simp [freq,h.zero,atZero]

theorem even (h : Setup g L) (x : W) : freq g L (-x) = freq g L x := by
  simp [freq,h.symm,atZero]

theorem nonneg (h : Setup g L) (x : W) : 0 ≤ freq g L x := by
  have u := mul_nonneg (a_pos h).le (h.nn x)
  unfold freq atZero
  split <;> linarith

theorem amount (h : Setup g L) : ∑ x, freq g L x = m g L + 1 := by
  simp only [freq,atZero,sum_add_distrib,←mul_sum,sum_ite_eq',mem_univ,if_true,rows h,m,add_comm]

theorem swap (h : Balanced g v L) (x y : W) : joint g v L x y = joint g v L y x := by
  rw [joint,joint,mirror h,mul_comm]

theorem origin (h : Balanced g v L) (x : W) : joint g v L x 0 = freq g L x := by
  rw [joint,at0 h.data,root h,mul_one,add_zero]

theorem main_diag (h : Balanced g v L) (x : W) : joint g v L x x = freq g L x := by
  by_cases w : x=0
  · rw [w,origin h]
  simp only [joint,centerMat,diag h,freq,atZero,if_neg w,if_true]
  ring

theorem distinct {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    joint g v L x y = b g L * tri g v x y := by
  simp only [joint,centerMat,freq,atZero,if_neg hx,if_neg hy,if_neg hne]
  ring

theorem reanchor (h : Balanced g v L) (x y : W) :
    joint g v L (-x) (y-x) = joint g v L x y := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · rw [hy,zero_sub,main_diag h,origin h,even h.data]
  by_cases e : x=y
  · rw [e,sub_self,origin h,main_diag h,even h.data]
  have d : -x ≠ y-x := by intro w; exact hy (by simpa using (sub_left_inj.mp
    (show (0:W)-x = y-x by rw [zero_sub,w])).symm)
  rw [distinct hx hy e,distinct (neg_ne_zero.mpr hx) (sub_ne_zero.mpr (Ne.symm e)) d,
    change_root h]

theorem interval (h : Balanced g v L) (x y : W) :
    0 ≤ joint g v L x y ∧ joint g v L x y ≤ freq g L x := by
  by_cases hx : x=0
  · rw [hx,swap h,origin h,at0 h.data]
    refine ⟨nonneg h.data y,?_⟩
    by_cases hy : y=0
    · rw [hy,at0 h.data]
    simp only [freq,atZero,if_neg hy,zero_add]
    linarith [mul_le_mul_of_nonneg_left (h.data.bound y) (a_pos h.data).le,a_top h.data]
  by_cases hy : y=0
  · rw [hy,origin h]
    exact ⟨nonneg h.data _,le_rfl⟩
  by_cases e : x=y
  · rw [e,main_diag h]
    exact ⟨nonneg h.data _,le_rfl⟩
  rw [distinct hx hy e,freq,atZero,if_neg hx,zero_add]
  obtain ⟨u,w⟩ := ThreeWeights.range h x y
  refine ⟨mul_nonneg (b_nn h.data) u,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left w (b_nn h.data))
  rw [←mul_assoc,mul_comm (b g L)]
  exact mul_le_mul_of_nonneg_right (room h.data) (h.data.nn x)

theorem pair_bound (h : Balanced g v L) (x y : W) :
    joint g v L x y ≤ freq g L (x-y) := by
  rw [swap h x y,←reanchor h y x,swap h]
  exact (interval h _ _).2

theorem complement (h : Balanced g v L) (x y : W) :
    freq g L x + freq g L y - 1 ≤ joint g v L x y := by
  by_cases hx : x=0
  · rw [hx,at0 h.data,swap h,origin h]; linarith
  by_cases hy : y=0
  · rw [hy,at0 h.data,origin h]; linarith
  simp only [freq,atZero,if_neg hx,if_neg hy,zero_add]
  linarith [mul_le_mul_of_nonneg_left (h.data.bound y) (a_pos h.data).le,
    mul_le_mul_of_nonneg_left (h.data.bound x) (a_pos h.data).le,
    (interval h x y).1,a_top h.data]

theorem sum_row (h : Balanced g v L) (x : W) :
    ∑ y, joint g v L x y = freq g L x * ∑ y, freq g L y := by
  simp only [joint,sum_add_distrib,←mul_sum,row_zero h,add_zero]

end

end SevenCycle.ThreeCounts

#print axioms SevenCycle.ThreeCounts.at0
#print axioms SevenCycle.ThreeCounts.even
#print axioms SevenCycle.ThreeCounts.nonneg
#print axioms SevenCycle.ThreeCounts.amount
#print axioms SevenCycle.ThreeCounts.swap
#print axioms SevenCycle.ThreeCounts.origin
#print axioms SevenCycle.ThreeCounts.main_diag
#print axioms SevenCycle.ThreeCounts.distinct
#print axioms SevenCycle.ThreeCounts.reanchor
#print axioms SevenCycle.ThreeCounts.interval
#print axioms SevenCycle.ThreeCounts.pair_bound
#print axioms SevenCycle.ThreeCounts.complement
#print axioms SevenCycle.ThreeCounts.sum_row
