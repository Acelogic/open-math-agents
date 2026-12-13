import ThreeMoment

/-!
Keep stronger entrywise bounds when the group action may repeat
vertices. This enables passage to one index per distinct word.
-/
namespace SevenCycle.ThreeSmall
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeEstimates
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm SevenCycle.ThreeMatrix
  SevenCycle.ThreeCounts SevenCycle.ThreePositive SevenCycle.ThreePull
  SevenCycle.ThreeContract SevenCycle.ThreeKernel SevenCycle.ThreeTest SevenCycle.ThreeMoment
noncomputable section
variable {W I : Type} [AddGroup W] [Fintype W] [DecidableEq W]
  {g v : W → ℝ} {L : ℝ} {k : ℕ}

theorem size1 (h : Setup g L) (hk : (k:ℝ) ≤ L) (x : W) (hx : x ≠ 0) :
    k * freq g L x ≤ 1/2 := by
  rw [freq,atZero,if_neg hx,zero_add,←mul_assoc]
  have p : k*a L ≤ 1/100 := by
    rw [mul_comm,←a_eq h]
    exact mul_le_mul_of_nonneg_left hk (a_pos h).le
  have w := mul_le_mul p (h.bound x) (h.nn x) (by norm_num)
  linarith

theorem size2 (h : Balanced g v L) (hk : (k:ℝ) ≤ L)
    (x y : W) (hx : x ≠ 0) (hy : y ≠ 0) (hn : x ≠ y) :
    k * joint g v L x y ≤ freq g L x := by
  have p : k*a L ≤ 1/100 := by
    rw [mul_comm,←a_eq h.data]
    exact mul_le_mul_of_nonneg_left hk (a_pos h.data).le
  have t : k*b g L ≤ a L/6 := by
    linarith only [mul_le_mul_of_nonneg_left p (a_pos h.data).le,a_pos h.data,
      mul_le_mul_of_nonneg_left (b_top h.data) (Nat.cast_nonneg (α:=ℝ) k)]
  rw [distinct hx hy hn,freq,atZero,if_neg hx,zero_add,←mul_assoc]
  have u := mul_le_mul t (SevenCycle.ThreeWeights.range h x y).2
    (SevenCycle.ThreeWeights.range h x y).1 (div_nonneg (a_pos h.data).le (by norm_num))
  linarith only [u]

theorem one_bound (h : Balanced g v L) (hk : (k:ℝ) ≤ L) (u : W → ℝ)
    (hz : ip (freq g L) u = 0) :
    k * form (joint g v L) u ≤ 1/2 * en u := by
  rw [joint_form,hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  have p : k*a L ≤ 1/100 := by
    rw [mul_comm,←a_eq h.data]
    exact mul_le_mul_of_nonneg_left hk (a_pos h.data).le
  have q : weight g u ≤ 2*en u := by
    rw [weight,en,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.data.bound x) (sq_nonneg _)
  have d := mul_le_mul_of_nonneg_left (ThreeMatrix.bounds h u).2 (Nat.cast_nonneg (α:=ℝ) k)
  have t := mul_le_mul p q (wt_nn h.data u) (by norm_num)
  linarith only [d,t,en_nn u]

theorem translate (h : Balanced g v L) (hk : (k:ℝ) ≤ L) (x : W) (u : W → ℝ)
    (hz : ∑ y, two (freq g L) x y * u y = 0) :
    k * form (three (joint g v L) x) u ≤ 1/2 * en u := by
  let w := fun y => u (y+x)
  have t : ip (freq g L) w = 0 := by
    have e := Equiv.sum_comp (Equiv.addRight x) (fun y => two (freq g L) x y * u y)
    rw [hz] at e
    apply Eq.trans _ e
    apply sum_congr rfl
    intro y _
    change freq g L y * u (y+x) = freq g L (x-(y+x)) * u (y+x)
    rw [show x-(y+x) = -y by simp [sub_eq_add_neg,neg_add_rev,←add_assoc], even h.data]
  have n : en w = en u := Equiv.sum_comp (Equiv.addRight x) (fun y => u y ^ 2)
  have e : form (joint g v L) w = form (three (joint g v L) x) u := by
    apply Fintype.sum_equiv (Equiv.addRight x)
    intro y
    apply Fintype.sum_equiv (Equiv.addRight x)
    intro z
    simp only [three,Equiv.coe_addRight,add_sub_cancel_right,w]
  rw [←n,←e]
  exact one_bound h hk w t

theorem existence [Fintype I] [DecidableEq I] {r : W → Words I}
    (h : Fibers r k) (pos : 1 ≤ k) (hi : Invariant r)
    (big : 1000 * k * 5^(Fintype.card I) ≤ size W) :
    ∃ M X Y, Sparse r M X Y k ∧ size W / (k * rate (Fintype.card I)) / 100 ≤ M := by
  have d := setup h pos hi big
  obtain ⟨v,hv⟩ := balance d
  let L := (k:ℝ) * rate (Fintype.card I)
  let f := freq (model r) L
  let A := joint (model r) v L
  have w : Test r f A := by
    refine ⟨at0 d,even d,?_,nonneg d,main_diag hv,origin hv,swap hv,reanchor hv,
      interval hv,pair_bound hv,complement hv,sum_row hv,joint_pos hv,rest_pos hv⟩
    intro x y e c
    rw [show f = freq (model r) L by rfl,freq,atZero,if_neg (sub_ne_zero.mpr e),model,
      hi x y,all_near _ c,sub_self,mul_zero,add_zero]
  have u : (k:ℝ) ≤ L := le_mul_of_one_le_right (by positivity) (ThreeContract.cost _).1
  refine ⟨∑ x, f x,two f,three A,⟨to_core w,base d,translate hv u,?_,?_⟩,?_⟩
  · intro x y e
    exact size1 d u _ (sub_ne_zero.mpr e)
  · intro x y z hxy hxz hyz
    rw [two,←neg_sub y x,w.even]
    exact size2 hv u _ _ (sub_ne_zero.mpr (Ne.symm hxy))
      (sub_ne_zero.mpr (Ne.symm hxz)) (fun e => hyz (sub_left_inj.mp e))
  · dsimp only [f]
    rw [amount d]
    exact scale_large d

end

end SevenCycle.ThreeSmall

#print axioms SevenCycle.ThreeSmall.size1
#print axioms SevenCycle.ThreeSmall.size2
#print axioms SevenCycle.ThreeSmall.one_bound
#print axioms SevenCycle.ThreeSmall.translate
#print axioms SevenCycle.ThreeSmall.existence
