import FlatAdjust
import FlatMaximum

/-!
The real pair relaxation still attains the Lovász value after deleting
a prescribed symmetric family of separated differences. In fact their
values can be prescribed independently up to the evenness constraint.
-/
namespace SevenCycle.FlatSparse
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal SevenCycle.FlatWitness SevenCycle.FlatReserve SevenCycle.FlatPin
  SevenCycle.FlatPay SevenCycle.FlatSolve SevenCycle.FlatAdjust SevenCycle.FlatMaximum
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

theorem original {P : ℕ → Finset I → Finset I} (hp : System t (t+5) P)
    (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I) :
    Witness t (normalized t P) := by
  have u1 : t+5 ≤ Fintype.card I := by omega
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
  refine ⟨root,symmetric pos,pos,?_,vanish,hr,?_,marginals hp⟩
  · intro x
    by_cases e : Close x
    · by_cases b : x = 0
      · rw [b,root]; exact zero_le_one
      exact (vanish _ e b).ge
    exact le_trans (mul_nonneg (by norm_num) (pow_nonneg u_pos.le _)) (hr x e).1
  · simpa using marginals hp ∅ 0 (by simp)

theorem interpolate (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (S : Finset (Words I)) (far : ∀ x ∈ S, ¬ Close x)
    (sym : ∀ x ∈ S, -x ∈ S) (size : S.card * u^(Fintype.card I) ≤ 1/256)
    (h : Words I → ℝ) (even : ∀ x, h (-x) = h x)
    (ok : ∀ x ∈ S, 0 ≤ h x ∧ h x ≤ 9/5*u^(Fintype.card I)) :
    ∃ g : Words I → ℝ, Candidate t g ∧ (∑ x, g x = τ^(Fintype.card I)) ∧
      (∀ x ∈ S, g x = h x) ∧ ∀ x ∉ S, ¬ Close x →
        1/10 * u^(Fintype.card I) ≤ g x ∧ g x ≤ 19/10 * u^(Fintype.card I) := by
  obtain ⟨P,hp⟩ := allocation (I:=I) (t:=t) (l:=t+5) (by omega) (by omega)
  have he : 0 ≤ u^(Fintype.card I) := pow_nonneg u_pos.le _
  let f := normalized t P
  have w : Witness t f := original hp hn ht
  have exists_i (x : S) : ∃ i : I, ¬ (x.val i = 0 ∨ x.val i = 1 ∨ x.val i = -1) :=
    not_forall.mp (far x x.property)
  choose i hi using exists_i
  let z : S → Words I := fun j => j.val
  let K : Matrix S S ℝ := Matrix.of fun a b => atom t (i b) (z a - z b)
  have e (a b : S) : |K a b - (if a=b then 1 else 0)| ≤ 3*u^(Fintype.card I) := by
    simp only [K,Matrix.of_apply,z,←Subtype.val_inj]
    exact close_atom hn ht (i b) a b
  have bnd (a : S) : |f a - h a| ≤ 9/5 * u^(Fintype.card I) := by
    obtain ⟨hg,hh⟩ := ok a a.property
    obtain ⟨ha,hb⟩ := w.range a (far a a.property)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨c,hc,eq⟩ := solve he e (by rwa [Fintype.card_coe]) (fun a => f a - h a) bnd
  let g := changeAt t i z c f
  have hit (x : Words I) (hx : x ∈ S) : g x = h x :=
    prescribe i c w.even even sym eq hx
  have miss (x : Words I) (hx : x ∉ S) (u0 : ¬ Close x) :
      1/10*u^(Fintype.card I) ≤ g x ∧ g x ≤ 19/10*u^(Fintype.card I) := by
    obtain ⟨a,b⟩ := w.range x u0
    have p : |g x - f x| ≤ S.card * (6*(u^(Fintype.card I))^2) :=
      small_change hn ht sym i hc f hx
    have d := mul_le_mul_of_nonneg_right size he
    have q := abs_le.mp p
    constructor <;> linarith only [q.1,q.2,a,b,he,d]
  have fixed_close (x : Words I) (hx : Close x) : g x = f x := by
    have s (j : S) : avg (atom t (i j)) (z j) x = 0 := near_zero (hi j) hx
    simp only [g,changeAt,s,mul_zero,sum_const_zero,sub_zero]
  have cost : ∑ j, 14 * |c j| ≤ 1 := by
    calc
      _ ≤ ∑ _ : S, 14 * (2*u^(Fintype.card I)) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc j) (by norm_num))
      _ ≤ _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]; linarith
  have pos : Good g := corrected hp (by omega) i z c cost
  have eq0 (A : Finset I) (v : Words I) (ha : A.card ≤ t) :
      ∑ x with ∀ j ∈ A, x j = v j, g x = τ^(Fintype.card I) / 7^A.card :=
    (unchanged i z c f A v ha).trans (w.uniform A v ha)
  have score : ∑ x, g x = τ^(Fintype.card I) := by simpa using eq0 ∅ 0 (by simp)
  refine ⟨g, ⟨(fixed_close 0 (fun _ => .inl rfl)).trans w.root,
    symmetric pos,pos,?_,?_,?_⟩,score,hit,miss⟩
  · intro x
    by_cases b : x ∈ S
    · rw [hit x b]; exact (ok _ b).1
    by_cases a : Close x
    · rw [fixed_close _ a]; exact w.nonneg _
    exact le_trans (by positivity) (miss x b a).1
  · intro x a b
    exact (fixed_close _ a).trans (w.vanish x a b)
  · intro A v ha
    rw [score]
    exact eq0 A v ha

theorem eliminate (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (S : Finset (Words I)) (far : ∀ x ∈ S, ¬ Close x)
    (sym : ∀ x ∈ S, -x ∈ S) (size : S.card * u^(Fintype.card I) ≤ 1/256) :
    IsGreatest {m : ℝ | ∃ g : Words I → ℝ, Candidate t g ∧ (∀ x ∈ S, g x = 0) ∧ m = ∑ x, g x}
      (τ^(Fintype.card I)) := by
  have he : 0 ≤ u^(Fintype.card I) := pow_nonneg u_pos.le _
  obtain ⟨f,hf,m,h,_⟩ := interpolate hn ht S far sym size (fun _ => 0)
    (fun _ => rfl) (fun _ _ => ⟨le_rfl,by positivity⟩)
  refine ⟨⟨f,hf,h,m.symm⟩,?_⟩
  rintro _ ⟨g,hg,_,rfl⟩
  exact upper hg

end

end SevenCycle.FlatSparse

#print axioms SevenCycle.FlatSparse.original
#print axioms SevenCycle.FlatSparse.interpolate
#print axioms SevenCycle.FlatSparse.eliminate
