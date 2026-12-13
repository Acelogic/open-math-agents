import FlatPay
import FlatSolve

/-!
Interpolate any even data in a prescribed range on a sparse set of
far words. Include both signs in the set. The matrix equation uses
unsymmetrized columns, and only its final solution is symmetrized.
-/
namespace SevenCycle.FlatAdjust
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal SevenCycle.FlatWitness SevenCycle.FlatReserve SevenCycle.FlatPin
  SevenCycle.FlatPay SevenCycle.FlatSolve
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

theorem close_atom (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (i : I) (x z : Words I) :
    |atom t i (x-z) - (if x=z then 1 else 0)| ≤ 3 * u^(Fintype.card I) := by
  have d := div_le_div_of_nonneg_right (peak hn ht i (x-z))
    (by positivity : (0:ℝ) ≤ 7^(Fintype.card I))
  have e : |(pin t i (x-z) - (if x-z = 0 then 7^(Fintype.card I) else 0)) /
      7^(Fintype.card I)| ≤ 3*τ^(Fintype.card I) / 7^(Fintype.card I) := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 7^(Fintype.card I))]
    exact d
  rw [sub_div,ite_div,div_self (by positivity),zero_div] at e
  simp only [sub_eq_zero] at e
  rw [atom,u,div_pow,←mul_div_assoc]
  exact e

theorem fixed (A : Finset I) (v : Words I) (ha : A.card ≤ t)
    (i : I) (z : Words I) : ∑ x, event A v x * avg (atom t i) z x = 0 := by
  have e (y : Words I) : ∑ x, event A v x * atom t i (x-y) = 0 := by
    simp only [atom,←mul_div_assoc,←sum_div,translate i A v y ha,zero_div]
  simp only [avg,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib,e]
  simpa only [sub_neg_eq_add,zero_add,zero_div] using congrArg (· / (2:ℝ)) (e (-z))

theorem unchanged {V : Type} [Fintype V] (i : V → I) (z : V → Words I) (c : V → ℝ)
    (f : Words I → ℝ) (A : Finset I) (v : Words I) (ha : A.card ≤ t) :
    ∑ x with ∀ j ∈ A, x j = v j, changeAt t i z c f x =
    ∑ x with ∀ j ∈ A, x j = v j, f x := by
  have h : ∑ x, event A v x * changeAt t i z c f x = ∑ x, event A v x * f x := by
    simp only [changeAt,mul_sub,mul_sum,sum_sub_distrib]
    rw [sub_eq_self,sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [mul_left_comm (event A v _) (c j),←mul_sum,fixed A v ha, mul_zero]
  simpa only [event,ite_mul,one_mul,zero_mul,←sum_filter] using h

theorem near_zero {z x : Words I} {i : I} (hi : ¬ (z i = 0 ∨ z i = 1 ∨ z i = -1))
    (hx : Close x) : avg (atom t i) z x = 0 := by
  have h : ¬ ((-z) i = 0 ∨ (-z) i = 1 ∨ (-z) i = -1) := by
    simp only [Pi.neg_apply,neg_eq_iff_eq_neg,neg_neg]
    tauto
  have s := skip h hx t
  rw [sub_neg_eq_add] at s
  simp only [avg,atom,skip hi hx t,s,zero_div,add_zero]

theorem prescribe {S : Finset (Words I)} (i : S → I) (c : S → ℝ)
    {f h : Words I → ℝ} (hf : ∀ x, f (-x) = f x) (hh : ∀ x, h (-x) = h x)
    (hs : ∀ x ∈ S, -x ∈ S)
    (eq : ∀ x : S, ∑ j : S, atom t (i j) (x.val-j.val) * c j = f x - h x)
    {x : Words I} (hx : x ∈ S) :
    changeAt t i (fun j : S => j.val) c f x = h x := by
  have e := eq ⟨x,hx⟩
  have r := eq ⟨-x,hs x hx⟩
  have neg (j : S) : atom t (i j) (-x - j.val) = atom t (i j) (x + j.val) := by
    rw [show -x - j.val = -(x+j.val) by abel, symmetric (atom_good _ _)]
  dsimp only at e r
  simp only [neg,hf,hh] at r
  simp only [changeAt,avg,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib]
  simp only [mul_comm (c _),e,r]
  ring

theorem small_change {S : Finset (Words I)} (hn : 2200 ≤ Fintype.card I)
    (ht : 22*t ≤ 7*Fintype.card I) (hs : ∀ x ∈ S, -x ∈ S)
    (i : S → I) {c : S → ℝ} (hc : ∀ j, |c j| ≤ 2*u^(Fintype.card I))
    (f : Words I → ℝ) {x : Words I} (hx : x ∉ S) :
    |changeAt t i (fun j : S => j.val) c f x - f x| ≤
      S.card * (6 * (u^(Fintype.card I))^2) := by
  have g (j : S) : |avg (atom t (i j)) j.val x| ≤ 3*u^(Fintype.card I) := by
    have a := close_atom hn ht (i j) x j.val
    have b := close_atom hn ht (i j) x (-j.val)
    rw [if_neg (show x ≠ j.val from fun e => hx (e.symm ▸ j.property)),sub_zero] at a
    rw [if_neg (show x ≠ -j.val from fun e => hx (e.symm ▸ hs _ j.property)),
      sub_zero,sub_neg_eq_add] at b
    rw [avg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le (atom t (i j) (x-j.val)) (atom t (i j) (x+j.val))]
  rw [changeAt,sub_right_comm,sub_self,zero_sub,abs_neg]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : S, 6 * (u^(Fintype.card I))^2 := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have := u_pos
      apply le_trans (mul_le_mul (hc j) (g j) (abs_nonneg _) (by positivity))
      exact le_of_eq (by ring)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

end

end SevenCycle.FlatAdjust

#print axioms SevenCycle.FlatAdjust.close_atom
#print axioms SevenCycle.FlatAdjust.fixed
#print axioms SevenCycle.FlatAdjust.unchanged
#print axioms SevenCycle.FlatAdjust.near_zero
#print axioms SevenCycle.FlatAdjust.prescribe
#print axioms SevenCycle.FlatAdjust.small_change
