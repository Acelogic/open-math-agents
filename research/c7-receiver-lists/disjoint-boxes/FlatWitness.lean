import FlatBounds
import FlatMarginal

/-!
At all lengths n ≥ 2200 the difference-matrix relaxation has a
Lovász-value witness even after imposing equal counts on projections
of size at most 7n/22.  These are real weights on differences.
-/
namespace SevenCycle.FlatWitness
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def normalized (t : ℕ) (P : ℕ → Finset I → Finset I) (x : Words I) :=
  lift t P x / 7^(Fintype.card I)

structure Witness (t : ℕ) (f : Words I → ℝ) : Prop where
  root : f 0 = 1
  even : ∀ x, f (-x) = f x
  positive : Good f
  nonneg : ∀ x, 0 ≤ f x
  vanish : ∀ x, Close x → x ≠ 0 → f x = 0
  range : ∀ x, ¬ Close x → 1/5*u^(Fintype.card I) ≤ f x ∧ f x ≤ 9/5*u^(Fintype.card I)
  score : ∑ x, f x = τ^(Fintype.card I)
  uniform : ∀ (A : Finset I) (v : Words I), A.card ≤ t →
    ∑ x with ∀ i ∈ A, x i = v i, f x = τ^(Fintype.card I) / 7^A.card

theorem marginals {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (A : Finset I) (v : Words I) (ha : A.card ≤ t) :
    ∑ x with ∀ i ∈ A, x i = v i, normalized t P x =
      τ^(Fintype.card I) / 7^A.card := by
  have card_le : A.card ≤ Fintype.card I := card_le_univ A
  have h := lift_event hp A v ha
  simp only [event,ite_mul,one_mul,zero_mul,←sum_filter] at h
  unfold normalized
  rw [←sum_div,h,div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = τ^(Fintype.card I) * (7^(Fintype.card I - A.card) * 7^A.card) := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel card_le]

theorem psd {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I) :
    Good (normalized t P) := by
  have w := add (lift_good hp hn)
    (const_good (W:=Words I) _ (pow_nonneg τ_pos.le (Fintype.card I)))
  have z := scale w (show (0:ℝ) ≤ 1 / 7^(Fintype.card I) by positivity)
  convert z using 1
  funext x
  rw [normalized,sub_add_cancel]
  ring

omit [Fintype I] [DecidableEq I] in
theorem symmetric {f : Words I → ℝ} (h : Good f) (x : Words I) : f (-x) = f x := by
  have e := (Matrix.PosSemidef.isHermitian h).apply x 0
  simpa only [Matrix.of_apply,star_trivial,sub_zero,zero_sub] using e

theorem result {t : ℕ} (hn : 2200 ≤ Fintype.card I)
    (ht : 22*t ≤ 7*Fintype.card I) : ∃ f : Words I → ℝ, Witness t f := by
  have h : t+(t+5) ≤ Fintype.card I := by omega
  have u1 : t+5 ≤ Fintype.card I := by omega
  obtain ⟨P,hp⟩ := allocation (t:=t) (l:=t+5) (by omega) h
  have pos := psd hp u1
  have hr (x : Words I) (hx : ¬ Close x) :
      1/5*u^(Fintype.card I) ≤ normalized t P x ∧
        normalized t P x ≤ 9/5*u^(Fintype.card I) := by
    unfold normalized u
    rw [div_pow,←mul_div_assoc,←mul_div_assoc]
    obtain ⟨a,b⟩ := far_bounds hp hn ht x hx
    exact ⟨div_le_div_of_nonneg_right a (by positivity),
      div_le_div_of_nonneg_right b (by positivity)⟩
  have root : normalized t P 0 = 1 := by
    have g : Close (0 : Words I) := fun _ => .inl rfl
    rw [normalized,lift_near hp u1 _ g,if_pos rfl,div_self (by positivity)]
  have vanish (x : Words I) (hx : Close x) (h0 : x ≠ 0) : normalized t P x = 0 := by
    rw [normalized,lift_near hp u1 _ hx,if_neg h0,zero_div]
  refine ⟨normalized t P,root,symmetric pos,pos,?_,vanish,hr,?_,marginals hp⟩
  · intro x
    by_cases e : Close x
    · by_cases b : x = 0
      · rw [b,root]; exact zero_le_one
      · rw [vanish x e b]
    exact le_trans (mul_nonneg (by norm_num) (pow_nonneg u_pos.le _)) (hr x e).1
  · simpa using marginals hp ∅ 0 (by simp)

end

end SevenCycle.FlatWitness

#print axioms SevenCycle.FlatWitness.marginals
#print axioms SevenCycle.FlatWitness.psd
#print axioms SevenCycle.FlatWitness.symmetric
#print axioms SevenCycle.FlatWitness.result
