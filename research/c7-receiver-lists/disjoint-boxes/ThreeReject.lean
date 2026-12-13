import ThreeLoss

/-!
The same full-domain witness that reaches the Lovász exponential rate
fails the collision identity of every actual translated code.
-/
namespace SevenCycle.ThreeReject
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeEstimates
  SevenCycle.ThreeScale SevenCycle.ThreeCounts SevenCycle.ThreePositive
  SevenCycle.ThreePull SevenCycle.ThreeContract SevenCycle.ThreeKernel
  SevenCycle.ThreeTest SevenCycle.ThreeWhole SevenCycle.ThreeLoss
noncomputable section

local notation "τ" => SevenCycle.PairSeed.τ

variable {I : Type} [Fintype I] [DecidableEq I]
  {g v : Words I → ℝ} {L : ℝ}

theorem diffuse (h : Balanced g v L) (ha : 2*a L ≤ (τ/7)^(Fintype.card I))
    (w : Test id (freq g L) (joint g v L)) :
    Diffuse (∑ x, freq g L x) ((τ/7)^(Fintype.card I)) (freq g L) (joint g v L) := by
  refine ⟨w.root,w.nn,rfl,?_,fun x y => (w.interval x y).1,?_,w.diag,w.origin,
    fun x => (w.symm 0 x).trans (w.origin x),?_⟩
  · intro x hx
    rw [freq,atZero,if_neg hx,zero_add,mul_comm]
    exact mul_le_mul (h.data.bound x) (by linarith [a_pos h.data]) (a_pos h.data).le (by norm_num)
  · intro x
    rw [w.size_eq,mul_comm]
  · intro x y hx hy e
    rw [ThreeCounts.distinct hx hy e]
    have d := (ThreeWeights.range h x y).2
    have p := a_pos h.data
    have q : ThreeWeights.tri g v x y ≤ 12 := by linarith only [d,h.data.bound x]
    have r := mul_le_mul (b_top h.data) q (ThreeWeights.range h x y).1 (by positivity)
    have s := pow_le_pow_left₀ (by positivity) ha 2
    linarith only [r,s,sq_nonneg (a L)]

theorem witness (hn : 21 ≤ Fintype.card I) :
    ∃ f A, Test (id : Words I → Words I) f A ∧ τ^(Fintype.card I)/100 ≤ ∑ x, f x ∧
      ¬ consistent (∑ x, f x) f A := by
  have h : Invariant (id : Words I → Words I) := fun x y => by simp
  have n : (1000:ℝ)*(1:ℕ)*5^(Fintype.card I) ≤ size (Words I) := by
    rw [cardinal,Nat.cast_one,mul_one]
    exact ThreeWhole.large hn
  have d := setup original le_rfl h n
  rw [Nat.cast_one,one_mul] at d
  obtain ⟨v,hv⟩ := balance d
  let L := rate (Fintype.card I)
  let g := model (id : Words I → Words I)
  have w : Test id (freq g L) (joint g v L) := by
    refine ⟨at0 d,even d,?_,nonneg d,main_diag hv,origin hv,swap hv,reanchor hv,
      interval hv,pair_bound hv,complement hv,sum_row hv,joint_pos hv,rest_pos hv⟩
    intro x y e c
    rw [freq,atZero,if_neg (sub_ne_zero.mpr e),show g = model id by rfl,model,h x y,
      all_near _ c,sub_self,mul_zero,add_zero]
  have p : 0 < τ := PairSeed.τ_pos
  have t : 2*a L ≤ (τ/7)^(Fintype.card I) := by
    unfold L rate a
    rw [div_pow,div_pow]
    field_simp
    norm_num
  have lo : τ^(Fintype.card I)/100 ≤ ∑ x, freq g L x := by
    rw [amount d]
    apply le_trans _ (scale_large d)
    rw [cardinal,rate,div_pow,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]
  have z : 4 ≤ ∑ x, freq g L x := by
    apply le_trans _ lo
    have a : 2 ≤ τ := by linarith [PairSeed.bounds.1]
    have b := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans
      (pow_le_pow_left₀ (by norm_num) a (Fintype.card I))
    linarith only [b]
  exact ⟨_,_,w,lo,barrier hn z (ThreeWhole.upper w) (diffuse hv t w)⟩

end

end SevenCycle.ThreeReject

#print axioms SevenCycle.ThreeReject.diffuse
#print axioms SevenCycle.ThreeReject.witness
