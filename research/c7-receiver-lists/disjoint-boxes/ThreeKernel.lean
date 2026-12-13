import FlatProduct

/-!
A signed one-letter kernel extended by products. Its absolute value is
one on the confusable neighborhood after normalization, and its squared
mass is small. Both sides of the convolution bound follow from the
Schur product theorem.
-/
namespace SevenCycle.ThreeKernel
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
noncomputable section

def K (x : Letter) := (H x + 1) / 7
def scaled (x : Letter) := (H x + 1) / τ
def rate (n : ℕ) := (7/τ)^n

theorem band : Band FlatPair.point K := by
  constructor
  · have t := scale good_minus (by norm_num : (0:ℝ) ≤ 1/7)
    convert t using 1
    funext x
    unfold K T
    ring
  have t := scale (add good_plus (const_good (W:=Letter) (13/7) (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 1/7)
  convert t using 1
  funext x
  unfold K T
  ring

theorem on_near (x : Letter) (hx : x=0 ∨ x=1 ∨ x= -1) : scaled x = 1 := by
  rw [scaled,near x hx,cone,sub_add_cancel,div_self τ_pos.ne']

theorem on_far (x : Letter) (hx : ¬ (x=0 ∨ x=1 ∨ x= -1)) : |scaled x| ≤ 7/10 := by
  rw [scaled,abs_div,abs_of_pos τ_pos,div_le_iff₀ τ_pos]
  exact H_far x hx

theorem symm (x : Letter) : scaled (-x) = scaled x := by
  simp [scaled,H,T,FlatPair.point,D_symm]

theorem bound (x : Letter) : |scaled x| ≤ 1 := by
  by_cases e : x=0 ∨ x=1 ∨ x= -1
  · rw [on_near x e,abs_one]
  linarith [on_far x e]

theorem square : ∑ x, (scaled x)^2 ≤ 5 := by
  have z (x : Letter) (h : ¬(x=0 ∨ x=1 ∨ x= -1)) : (scaled x)^2 ≤ (7/10:ℝ)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (on_far x h) _
  rw [sum_seven,on_near 0 (.inl rfl),on_near 1 (.inr (.inl rfl)),
    on_near 6 (.inr (.inr (by decide)))]
  linarith [z 2 (by decide),z 3 (by decide),z 4 (by decide),z 5 (by decide)]

variable {I : Type} [Fintype I]

def body (x : Words I) := ∏ i, scaled (x i)
def raw (x : Words I) := ∏ i, K (x i)

theorem all_near (x : Words I) (hx : Close x) : body x = 1 :=
  prod_eq_one fun i _ => on_near _ (hx i)

theorem at_zero : body (0 : Words I) = 1 := all_near _ fun _ => .inl rfl

theorem all_bound (x : Words I) : |body x| ≤ 1 := by
  rw [body,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => bound _)

theorem neg (x : Words I) : body (-x) = body x := by
  simp only [body,Pi.neg_apply,symm]

theorem normalize (x : Words I) : body x = rate (Fintype.card I)*raw x := by
  have h (i : I) : scaled (x i) = (7/τ)*K (x i) := by unfold scaled K; ring
  simp only [body,h,prod_mul_distrib,prod_const,card_univ,rate,raw]

theorem power [DecidableEq I] : ∑ x : Words I, (body x)^2 ≤ 5^(Fintype.card I) := by
  have e : (∑ x : Words I, (body x)^2) = (∑ x, scaled x ^ 2)^(Fintype.card I) := by
    unfold body
    simp_rw [←prod_pow]
    rw [←Fintype.prod_sum (fun (_ : I) (x : Letter) => scaled x ^ 2)]
    rw [prod_const,card_univ]
  rw [e]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) square _

theorem lift (A : Finset I) : Band (fun x : Words I => ∏ i ∈ A, FlatPair.point (x i))
    (fun x => ∏ i ∈ A, K (x i)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    constructor
    · simpa only [prod_empty,sub_self] using (FlatPair.zero (W:=Words I))
    · simp only [prod_empty]
      exact const_good _ (by norm_num)
  | @insert i A hi ih =>
    let ev : Words I →+ Letter :=
      { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have u : Band (fun x : Words I => FlatPair.point (x i)) (fun x => K (x i)) :=
      ⟨pull band.low ev,pull band.high ev⟩
    simp only [prod_insert hi]
    exact products u ih

theorem dual : Band (fun x : Words I => if x=0 then 1 else 0) raw := by
  have e : (fun x : Words I => ∏ i, FlatPair.point (x i)) =
      (fun x => if x=0 then (1:ℝ) else 0) := by
    funext x
    by_cases z : x=0
    · simp [z,FlatPair.point]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp z
    change x j ≠ 0 at hj
    rw [if_neg z,prod_eq_zero (mem_univ j) (by simp [FlatPair.point,hj])]
  rw [←e]
  exact lift _

end

end SevenCycle.ThreeKernel

#print axioms SevenCycle.ThreeKernel.band
#print axioms SevenCycle.ThreeKernel.on_near
#print axioms SevenCycle.ThreeKernel.on_far
#print axioms SevenCycle.ThreeKernel.symm
#print axioms SevenCycle.ThreeKernel.bound
#print axioms SevenCycle.ThreeKernel.square
#print axioms SevenCycle.ThreeKernel.all_near
#print axioms SevenCycle.ThreeKernel.at_zero
#print axioms SevenCycle.ThreeKernel.all_bound
#print axioms SevenCycle.ThreeKernel.neg
#print axioms SevenCycle.ThreeKernel.normalize
#print axioms SevenCycle.ThreeKernel.power
#print axioms SevenCycle.ThreeKernel.lift
#print axioms SevenCycle.ThreeKernel.dual
