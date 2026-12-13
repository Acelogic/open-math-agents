import FlatPair
/-!
Tensor products of the centered kernels.  Adding a term supported on
a larger set can change its sign.  The inequality in 'charge' controls
that change using only the unmodified part on the larger set.
-/
namespace SevenCycle.FlatProduct
open Finset SevenCycle.PairSeed SevenCycle.FlatPair
noncomputable section

variable {W : Type} [AddCommGroup W] {f g h k : W → ℝ}

structure Band (f g : W → ℝ) : Prop where
  low : Good (fun x => f x - g x)
  high : Good (fun x => 6/7 * f x + g x)

theorem main_good (a : Band f g) : Good f := by
  have p := scale (add a.low a.high) (by norm_num : (0:ℝ) ≤ 7/13)
  convert p using 1
  funext x
  ring

theorem both (a : Band f g) : Good (fun x => f x + g x) := by
  have p := add a.high (scale (main_good a) (by norm_num : (0:ℝ) ≤ 1/7))
  convert p using 1
  funext x
  ring

theorem products (a : Band f g) (b : Band h k) :
    Band (fun x => f x*h x) (fun x => g x*k x) := by
  constructor
  · have p := scale (add (mul a.low (both b)) (mul (both a) b.low))
      (by norm_num : (0:ℝ) ≤ 1/2)
    convert p using 1
    funext x
    ring
  · have p := scale (add (mul a.high b.high)
      (scale (mul a.low b.low) (by norm_num : (0:ℝ) ≤ 6/7)))
      (by norm_num : (0:ℝ) ≤ 7/13)
    convert p using 1
    funext x
    ring

theorem charge (a : Band f g) (b : Band h k) :
    Good (fun x => 7*(f x*h x - g x*k x) + (f x-g x)*k x) := by
  have p := scale (add (mul a.high b.low)
      (scale (mul a.low b.high) (by norm_num : (0:ℝ) ≤ 6/7)))
      (by norm_num : (0:ℝ) ≤ 49/13)
  have q := add p (mul a.low (both b))
  convert q using 1
  funext x
  ring

abbrev Words (I : Type) := I → Letter
variable {I : Type}
def tt (A : Finset I) (x : Words I) := ∏ i ∈ A, T (x i)
def hh (A : Finset I) (x : Words I) := ∏ i ∈ A, H (x i)
def diff (A : Finset I) (x : Words I) := tt A x - hh A x

theorem letter (i : I) :
    Band (fun x : Words I => T (x i)) (fun x => H (x i)) := by
  let ev : Words I →+ Letter :=
    { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact ⟨pull good_minus ev,pull good_plus ev⟩

variable [Fintype I]

theorem bounds_prod (A : Finset I) : Band (tt A) (hh A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    constructor
    · simpa only [tt,hh,prod_empty,sub_self] using (zero (W:=Words I))
    · simp only [tt,hh,prod_empty]
      exact const_good _ (by norm_num)
  | @insert i A hi ih =>
    have u : tt (insert i A) = fun x => T (x i)*tt A x := by
      funext x
      rw [tt,prod_insert hi,tt]
    have v : hh (insert i A) = fun x => H (x i)*hh A x := by
      funext x
      rw [hh,prod_insert hi,hh]
    rw [u,v]
    exact products (letter i) ih

theorem diff_good (A : Finset I) : Good (diff A) := (bounds_prod A).low

theorem pay [DecidableEq I] {A B : Finset I} (h : A ⊆ B) :
    Good (fun x => 7 * diff B x + diff A x * hh (B \ A) x) := by
  have p := charge (bounds_prod A) (bounds_prod (B \ A))
  convert p using 1
  funext x
  simp only [diff,tt,hh]
  rw [mul_comm (∏ i ∈ A, T (x i)),mul_comm (∏ i ∈ A, H (x i)),
    prod_sdiff h,prod_sdiff h]


omit [Fintype I] in
theorem diff_abs (A : Finset I) (x : Words I) :
    |diff A x| ≤ 2*6^A.card := by
  have large (v : Letter) : |H v| ≤ 6 := by
    have h := H_abs v
    unfold cone at h
    linarith [bounds.2]
  have z : |tt A x| ≤ 6^A.card := by
    rw [tt,abs_prod]
    simpa only [prod_const] using
      prod_le_prod (s:=A) (f:=fun i => |T (x i)|) (g:=fun _ => (6:ℝ))
        (fun i _ => abs_nonneg _) (fun i _ => T_abs _)
  have y : |hh A x| ≤ 6^A.card := by
    rw [hh,abs_prod]
    simpa only [prod_const] using
      prod_le_prod (s:=A) (f:=fun i => |H (x i)|) (g:=fun _ => (6:ℝ))
        (fun i _ => abs_nonneg _) (fun i _ => large _)
  unfold diff
  linarith [abs_sub (tt A x) (hh A x)]

omit [Fintype I] in
theorem hh_abs (A : Finset I) (x : Words I) :
    |hh A x| ≤ (3/2*cone)^A.card := by
  rw [hh,abs_prod]
  simpa only [prod_const] using
    prod_le_prod (s:=A) (f:=fun i => |H (x i)|) (g:=fun _ => 3/2*cone)
      (fun i _ => abs_nonneg _) (fun i _ => H_abs _)

def Close (x : Words I) := ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1

omit [Fintype I] in
theorem hh_near (A : Finset I) (x : Words I) (h : Close x) :
    hh A x = cone^A.card := by
  unfold hh
  simp only [near _ (h _),prod_const]

def basic (x : Words I) : ℝ :=
  τ^(Fintype.card I) + ∑ A ∈ (univ : Finset I).powerset, diff A x

theorem basic_good : Good (fun x : Words I => basic x - τ^(Fintype.card I)) := by
  simp only [basic,add_sub_cancel_left]
  exact total _ diff (fun i _ => diff_good i)

theorem formula (x : Words I) : basic x =
    τ^(Fintype.card I) + (∏ i, (T (x i)+1)) - ∏ i, (H (x i)+1) := by
  classical
  simp only [basic,diff,tt,hh,sum_sub_distrib,prod_add,prod_const_one,mul_one]
  ring

theorem zero_at_near [DecidableEq I] (x : Words I) (h : Close x) :
    basic x = if x = 0 then 7^(Fintype.card I) else 0 := by
  classical
  rw [formula]
  have g (i : I) : H (x i)+1 = τ := by rw [near _ (h i),cone]; ring
  simp only [g,prod_const,card_univ]
  split
  · rename_i h0
    subst x
    simp [T,point]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have b : T (x i)+1 = 0 := by
      change x i ≠ 0 at hi
      simp [T,point,hi]
    rw [prod_eq_zero (mem_univ i) b]; ring

omit [Fintype I] in
theorem H_far (x : Letter) (h : ¬ (x=0 ∨ x=1 ∨ x= -1)) :
    |H x+1| ≤ 7/10*τ := by
  have hb : 35/100 < b ∧ b < 36/100 := by
    unfold b; constructor <;> nlinarith [a_bounds.1,a_bounds.2]
  rcases seven x with e|e|e|e|e|e|e <;> subst x
  · exact (h (.inl rfl)).elim
  · exact (h (.inr (.inl rfl))).elim
  · change |(7*0-1-7*(a-u))+1| ≤ _
    unfold u; rw [abs_le]; constructor <;> linarith [a_bounds.1,a_bounds.2,bounds.1,bounds.2]
  · change |(7*0-1-7*(b-u))+1| ≤ _
    unfold u; rw [abs_le]; constructor <;> linarith [bounds.1,bounds.2]
  · change |(7*0-1-7*(b-u))+1| ≤ _
    unfold u; rw [abs_le]; constructor <;> linarith [bounds.1,bounds.2]
  · change |(7*0-1-7*(a-u))+1| ≤ _
    unfold u; rw [abs_le]; constructor <;> linarith [a_bounds.1,a_bounds.2,bounds.1,bounds.2]
  · exact (h (.inr (.inr (by decide)))).elim

theorem basic_far (x : Words I) (h : ¬ Close x) :
    |basic x - τ^(Fintype.card I)| ≤ 7/10*τ^(Fintype.card I) := by
  classical
  unfold Close at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj' : ¬ (x j = 0 ∨ x j = 1 ∨ x j = -1) := by tauto
  have z : T (x j) + 1 = 0 := by simp [T,point,hj.1]
  rw [formula,prod_eq_zero (mem_univ j) z,add_zero,sub_right_comm,sub_self,
    zero_sub,abs_neg,abs_prod]
  have y (i : I) : |H (x i)+1| ≤ τ := by
    by_cases t : x i=0 ∨ x i=1 ∨ x i= -1
    · rw [near _ t,cone,sub_add_cancel,abs_of_pos τ_pos]
    · linarith [H_far _ t,τ_pos]
  have eq : τ^(Fintype.card I) = ∏ _i : I, τ := by simp
  rw [eq,←mul_prod_erase _ _ (mem_univ j),←mul_prod_erase _ (fun _ : I => τ) (mem_univ j),
    ←mul_assoc]
  exact mul_le_mul (H_far _ hj') (prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => y i))
    (prod_nonneg (fun i _ => abs_nonneg _)) (by have := τ_pos; positivity)

end

end SevenCycle.FlatProduct

#print axioms SevenCycle.FlatProduct.main_good
#print axioms SevenCycle.FlatProduct.both
#print axioms SevenCycle.FlatProduct.products
#print axioms SevenCycle.FlatProduct.charge
#print axioms SevenCycle.FlatProduct.letter
#print axioms SevenCycle.FlatProduct.bounds_prod
#print axioms SevenCycle.FlatProduct.diff_good
#print axioms SevenCycle.FlatProduct.pay
#print axioms SevenCycle.FlatProduct.diff_abs
#print axioms SevenCycle.FlatProduct.hh_abs
#print axioms SevenCycle.FlatProduct.hh_near
#print axioms SevenCycle.FlatProduct.basic_good
#print axioms SevenCycle.FlatProduct.formula
#print axioms SevenCycle.FlatProduct.zero_at_near
#print axioms SevenCycle.FlatProduct.H_far
#print axioms SevenCycle.FlatProduct.basic_far
