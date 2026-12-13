import ThreePull

/-!
An upper and lower form bound imply a bound on the squared norm.
The parameter used for the mean can be smaller than this norm bound.
-/
namespace SevenCycle.ThreeContract
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeQuad SevenCycle.ThreeForm
  SevenCycle.ThreePull SevenCycle.FlatProduct SevenCycle.ThreeKernel
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W] {f : W → ℝ} {L : ℝ}

theorem polar (h : ∀ x, f (-x) = f x) (u v : W → ℝ) (L : ℝ) :
    form (fun x y => f (x-y)) (fun x => v x + L*u x) -
    form (fun x y => f (x-y)) (fun x => v x - L*u x) = 4*L * ip v (conv f u) := by
  have eq : 4*L * ip v (conv f u) =
      2*L * (ip u (conv f v) + ip v (conv f u)) := by rw [conv_flip h u]; ring
  rw [eq]
  simp only [form,ip,conv,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

omit [AddGroup W] in
theorem both (u v : W → ℝ) (L : ℝ) :
    en (fun x => v x + L*u x) + en (fun x => v x - L*u x) =
    2*en v + 2*L^2*en u := by
  simp only [en,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

theorem norm (h : ∀ x, f (-x) = f x) (pl : 0 < L)
    (d : ∀ v, |form (fun x y => f (x-y)) v| ≤ L*en v) (u : W → ℝ) :
    en (conv f u) ≤ L^2 * en u := by
  let v := conv f u
  have p := (abs_le.mp (d (fun x => v x + L*u x))).2
  have q := (abs_le.mp (d (fun x => v x - L*u x))).1
  have e := polar h u v L
  have j : ip v (conv f u) = en v := by simp only [v,ip,en,sq]
  rw [j] at e
  change en v ≤ L^2*en u
  apply le_of_mul_le_mul_left _ pl
  have g := congrArg (fun a => L * a) (both u v L)
  linarith only [g,e,p,q]

theorem mean (d : ∀ v, |form (fun x y => f (x-y)) v| ≤ L*en v) :
    (∑ y, f y) ≤ L := by
  have h := (abs_le.mp (d (fun _ => 1))).2
  simp only [form,one_mul,mul_one,conv_const,en,one_pow,sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (size_pos W)
  rw [size,mul_comm _ L]
  exact h

variable {I : Type} [Fintype I]

theorem energy [DecidableEq I] {r : W → Words I} {k : ℕ} (h : Fibers r k) :
    ∑ x, body (r x - r 0)^2 ≤ k * 5^(Fintype.card I) := by
  have p : (∑ y : Words I, body (y - r 0)^2) = ∑ y : Words I, body y ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (r 0)) (fun y => body y^2)
  apply le_trans (push h (fun y => body (y-r 0) ^ 2) (fun _ => sq_nonneg _))
  rw [p]
  exact mul_le_mul_of_nonneg_left power (by positivity)

def model (r : W → Words I) (x : W) := 1 - body (r x - r 0)

def Invariant (r : W → Words I) := ∀ x y : W, body (r (x-y) - r 0) = body (r x - r y)

theorem cost (n : ℕ) : 1 ≤ rate n ∧ rate n ≤ 5^n := by
  unfold rate
  have a : 1 ≤ 7/SevenCycle.PairSeed.τ := by
    rw [le_div_iff₀ PairSeed.τ_pos]
    linarith [PairSeed.bounds.2]
  have b : 7/SevenCycle.PairSeed.τ ≤ 5 := by
    rw [div_le_iff₀ PairSeed.τ_pos]
    linarith [PairSeed.bounds.1]
  exact ⟨one_le_pow₀ a, pow_le_pow_left₀ (by linarith) b _⟩

theorem setup [DecidableEq I] {r : W → Words I} {k : ℕ} (h : Fibers r k)
    (pos : 1 ≤ k) (hi : Invariant r) (big : 1000 * k * 5^(Fintype.card I) ≤ size W) :
    Setup (model r) (k * rate (Fintype.card I)) := by
  have z (x : W) : deficit (model r) x = body (r x-r 0) := by
    rw [deficit,model,sub_sub_cancel]
  have s (x : W) : body (r (-x)-r 0) = body (r x-r 0) := by
    have a := hi 0 x
    rw [zero_sub,←neg_sub (r x) (r 0),ThreeKernel.neg] at a
    exact a
  have top (u : W → ℝ) : |form (fun x y => deficit (model r) (x-y)) u| ≤
      (k * rate (Fintype.card I))*en u := by
    simp only [z,hi _ _]
    exact bound_body h u
  have p : 1 ≤ (k:ℝ) * rate (Fintype.card I) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast pos) (cost _).1
  refine ⟨?_,?_,?_,?_,p,?_,mean top,?_,norm (fun x => by rw [z,z,s]) (by linarith) top⟩
  · intro x
    rw [model,model,s]
  · intro x
    exact sub_nonneg.mpr (abs_le.mp (all_bound _)).2
  · intro x
    rw [model]
    linarith [(abs_le.mp (all_bound (r x - r 0))).1]
  · rw [model,sub_self,at_zero,sub_self]
  · rw [←mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (cost _).2 (by positivity)) big
  · simp only [en,z]
    rw [le_div_iff₀ (by norm_num)]
    linarith only [energy h,big]

end

end SevenCycle.ThreeContract

#print axioms SevenCycle.ThreeContract.polar
#print axioms SevenCycle.ThreeContract.both
#print axioms SevenCycle.ThreeContract.norm
#print axioms SevenCycle.ThreeContract.mean
#print axioms SevenCycle.ThreeContract.energy
#print axioms SevenCycle.ThreeContract.cost
#print axioms SevenCycle.ThreeContract.setup
