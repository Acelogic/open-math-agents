import ThreeLinear

/-!
Control the total error first, then use one equation at a time
to obtain the uniform bound needed for nonnegative triangle weights.
-/
namespace SevenCycle.ThreeEstimates
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeLinear
noncomputable section
variable {W : Type} [AddGroup W] [Fintype W] {g v : W → ℝ} {L : ℝ}

theorem work (h : Setup g L) (hv : system g v = fun x => -err g x) :
    size W * weight g v ≤ 8 * L^2 := by
  have n := size_pos W
  have e := wt_nn h v
  by_cases z : weight g v = 0
  · rw [z,mul_zero]; positivity
  have p := lt_of_le_of_ne e (Ne.symm z)
  have c := lower h v
  have r : en (system g v) ≤ L^2 * size W := by
    have w : en (system g v) = en (conv (deficit g) (deficit g)) := by
      simp only [hv,en,err,neg_sq]
    rw [w]
    exact le_trans (h.contract _) (mul_le_mul_of_nonneg_left
      (by linarith [h.spread] : en (deficit g) ≤ size W) (sq_nonneg _))
  have bound : (size W/2*weight g v)^2 ≤ 2*weight g v*(L^2*size W) :=
    (sq_le_sq₀ (by positivity) (le_trans (by positivity) c)).mpr c |>.trans
      ((cs _ _).trans (mul_le_mul (wt_bound h v) r (en_nn _) (by positivity)))
  apply le_of_mul_le_mul_left _ (mul_pos n p)
  linarith only [bound]

theorem sum_bound (h : Setup g L) (hv : system g v = fun x => -err g x) :
    mass g v ≤ 4*L := by
  have a := mass_bound g v
  have b := mul_le_mul_of_nonneg_left (wt_bound h v) (size_pos W).le
  apply le_of_sq_le_sq _ (by linarith [h.large])
  linarith only [a,b,work h hv]

theorem conv_est (h : Setup g L) (v : W → ℝ) (x : W) :
    |conv g (wt g v) x| ≤ 2 * mass g v := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro y _
  rw [wt,abs_mul,abs_mul,abs_of_nonneg (h.nn _),abs_of_nonneg (h.nn _)]
  exact mul_le_mul_of_nonneg_right (h.bound _) (mul_nonneg (h.nn _) (abs_nonneg _))

theorem max_bound (h : Setup g L) (hv : system g v = fun x => -err g x) (x : W) :
    |v x| ≤ 1/10 := by
  have p := row_min h x
  have e := (abs_le.mp (point (deficit g) x))
  have a := (abs_le.mp (conv_est h v x))
  have eq : rev (wt g v) = wt g v := by
    funext y
    simp only [rev,wt,h.symm,reflection h hv]
  have b := (abs_le.mp (conv_est h v (-x)))
  have j : conv g g x * v x + conv g (wt g v) x + conv g (rev (wt g v)) (-x)
      = -err g x := congrFun hv x
  rw [eq] at j
  unfold err at j
  have y := sum_bound h hv
  have u := size_pos W
  have t : 0 < conv g g x := by linarith
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ t
    linarith only [u,p,e.2,j,h.spread,h.small,a.2,b.2,y]
  apply le_of_mul_le_mul_left _ t
  linarith only [u,p,e.1,j,h.spread,h.small,a.1,b.1,y]

structure Balanced (g v : W → ℝ) (L : ℝ) : Prop where
  data : Setup g L
  even : ∀ x, v (-x) = v x
  small : ∀ x, |v x| ≤ 1/10
  total : mass g v ≤ 4*L
  eq : ∀ x, conv g g x * v x + conv g (wt g v) x + conv g (rev (wt g v)) (-x) = -err g x

theorem balance (h : Setup g L) : ∃ v, Balanced g v L := by
  obtain ⟨v,hv⟩ := available h
  exact ⟨v,h,reflection h hv,max_bound h hv,sum_bound h hv,fun x => congrFun hv x⟩

end

end SevenCycle.ThreeEstimates

#print axioms SevenCycle.ThreeEstimates.work
#print axioms SevenCycle.ThreeEstimates.sum_bound
#print axioms SevenCycle.ThreeEstimates.conv_est
#print axioms SevenCycle.ThreeEstimates.max_bound
#print axioms SevenCycle.ThreeEstimates.balance
