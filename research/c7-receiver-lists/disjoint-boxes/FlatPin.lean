import FlatReserve

/-!
A pin vanishes away from one slice and is close to a point mass on
that slice. Translating it inside a forbidden far slice leaves every
small marginal and every near difference unchanged.
-/
namespace SevenCycle.FlatPin
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal SevenCycle.FlatWitness SevenCycle.FlatReserve
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem missing {t : ℕ} (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (S : Finset I) (x : Words I) :
    |(∑ A ∈ S.powerset, diff A x) - ∑ A ∈ large t S, diff A x| ≤
      τ^(Fintype.card I) / 200 := by
  let s := S.powerset \ large t S
  have sub : large t S ⊆ S.powerset := filter_subset _ _
  rw [←sum_sdiff_eq_sub sub]
  have hv := zpos
  have hz : 1 ≤ z := by linarith [zbig]
  have h (A : Finset I) (ha : A ∈ s) : |diff A x| ≤
      2*z^t * ∏ _ ∈ A, 6/z := by
    have le : A.card ≤ t := by
      have h := mem_sdiff.mp ha
      exact not_lt.mp (fun u => h.2 (mem_filter.mpr ⟨h.1,u⟩))
    rw [prod_const,div_pow]
    apply le_trans (diff_abs A x)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2*6^A.card*z^t := by gcongr
      _ = _ := by ring
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum h)
  rw [←mul_sum]
  have up : ∑ A ∈ s, (∏ _ ∈ A, 6/z) ≤ bnd^(Fintype.card I) := by
    have sub' : s ⊆ (univ : Finset I).powerset := by
      intro A _
      exact mem_powerset.mpr (subset_univ _)
    have eq : bnd = 6/z + 1 := by norm_num [bnd,z]
    rw [eq,←card_univ (α:=I),←prod_const,prod_add]
    simp only [prod_const_one,mul_one]
    exact sum_le_sum_of_subset_of_nonneg sub' (by intros; positivity)
  apply le_trans (mul_le_mul_of_nonneg_left up (by positivity))
  linarith only [tilted hn ht]

omit [DecidableEq I] [Fintype I] in
theorem whole (S : Finset I) (x : Words I) :
    ∑ A ∈ S.powerset, diff A x =
      (∏ j ∈ S, (T (x j)+1)) - ∏ j ∈ S, (H (x j)+1) := by
  classical
  simp only [diff,tt,hh,sum_sub_distrib,prod_add,prod_const_one,mul_one]

omit [DecidableEq I] [Fintype I] in
theorem hbound (S : Finset I) (x : Words I) :
    |∏ j ∈ S, (H (x j)+1)| ≤ τ^S.card := by
  rw [Finset.abs_prod,←prod_const]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  by_cases e : x j = 0 ∨ x j = 1 ∨ x j = -1
  · rw [near _ e,cone,sub_add_cancel,abs_of_pos τ_pos]
  linarith [H_far _ e,τ_pos]

theorem peak {t : ℕ} (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (i : I) (x : Words I) :
    |pin t i x - (if x = 0 then 7^(Fintype.card I) else 0)| ≤ 3 * τ^(Fintype.card I) := by
  have p : 0 < τ^(Fintype.card I) := pow_pos τ_pos _
  by_cases hi : x i = 0
  · let S := univ.erase i
    have e : S.card + 1 = Fintype.card I := by rw [←card_univ,←card_erase_add_one (mem_univ i)]
    have g : 7 * (∏ j ∈ S, (T (x j)+1)) =
        if x = 0 then 7^(Fintype.card I) else 0 := by
      by_cases w : x = 0
      · rw [if_pos w,←e,pow_succ,w]
        simp [T,point,mul_comm]
      rw [if_neg w]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp w
      change x j ≠ 0 at hj
      have ne : j ≠ i := by intro h; exact hj (h.symm ▸ hi)
      rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ j⟩) (by simp [T,point,hj]),mul_zero]
    have b : 3*τ^S.card ≤ τ^(Fintype.card I) := by
      rw [←e,pow_succ',←sub_nonneg,←sub_mul]
      exact mul_nonneg (by linarith [bounds.1]) (pow_nonneg τ_pos.le _)
    have r := missing hn ht S x
    rw [whole] at r
    have s : T (x i)+1=7 := by simp [T,point,hi]
    rw [pin,s,←g,others,abs_le]
    constructor <;> linarith only [p,b,(abs_le.mp r).1,(abs_le.mp r).2,
      (abs_le.mp (hbound S x)).1,(abs_le.mp (hbound S x)).2]
  have hnz : x ≠ 0 := by intro w; exact hi (by rw [w]; rfl)
  have s : T (x i)+1=0 := by simp [T,point,hi]
  rw [pin,s,zero_mul,if_neg hnz,sub_zero,abs_zero]
  positivity

theorem high_event {t : ℕ} (i : I) (A : Finset I) (v : Words I) (ha : A.card ≤ t) :
    ∑ x : Words I, event A v x * pin t i x = 0 := by
  simp only [pin,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro B hB
  have h := away hB
  have ab : A.card < (B ∪ {i}).card :=
    lt_of_lt_of_le (ha.trans_lt h.2) (card_le_card subset_union_left)
  have hz : A.card < (B ∪ ∅).card := by rw [union_empty]; exact ha.trans_lt h.2
  have hs : Disjoint B {i} := disjoint_singleton_right.mpr h.1
  have g := kill A B {i} v ab hs T T T_sum T_sum
  have k := kill A B {i} v ab hs H T H_sum T_sum
  have m := diff_kill A B ∅ v hz (by simp)
  simp only [prod_singleton] at g k
  simp only [hh,prod_empty,mul_one] at m
  have ee (x : Words I) :
      event A v x * ((T (x i)+1) * diff B x) =
      event A v x * (tt B x * T (x i)) - event A v x * (hh B x * T (x i)) +
      event A v x * diff B x := by unfold diff; ring
  simp only [ee,sum_add_distrib,sum_sub_distrib,m,tt,hh,g,k,sub_self,add_zero]

theorem translate {t : ℕ} (i : I) (A : Finset I) (v z : Words I) (ha : A.card ≤ t) :
    ∑ x : Words I, event A v x * pin t i (x-z) = 0 := by
  have e (x : Words I) : event A v x = event A (v-z) (x-z) := by
    simp [event]
  exact (sum_congr rfl (fun x _ => congrArg (· * pin t i (x-z)) (e x))).trans
    ((Equiv.sum_comp (Equiv.subRight z) (fun x => event A (v-z) x * pin t i x)).trans
      (high_event i A (v-z) ha))

theorem skip {z : Words I} {i : I} (hi : ¬ (z i = 0 ∨ z i = 1 ∨ z i = -1))
    {x : Words I} (hx : Close x) (t : ℕ) : pin t i (x-z) = 0 := by
  have ne : x i - z i ≠ 0 := fun h => hi ((sub_eq_zero.mp h) ▸ hx i)
  simp [pin,T,point,ne]

end

end SevenCycle.FlatPin

#print axioms SevenCycle.FlatPin.missing
#print axioms SevenCycle.FlatPin.whole
#print axioms SevenCycle.FlatPin.hbound
#print axioms SevenCycle.FlatPin.peak
#print axioms SevenCycle.FlatPin.high_event
#print axioms SevenCycle.FlatPin.translate
#print axioms SevenCycle.FlatPin.skip
