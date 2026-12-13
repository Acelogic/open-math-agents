import FlatLift
/-!
Exact marginals after lifting. Any product with a nonconstant centered
factor in a free position contributes zero to the requested sum.
-/
namespace SevenCycle.FlatMarginal
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def event (A : Finset I) (v x : Words I) : ℝ :=
  if ∀ i ∈ A, x i = v i then 1 else 0

def test (A : Finset I) (v : Words I) (i : I) (a : Letter) : ℝ :=
  if i ∈ A then (if a = v i then 1 else 0) else 1

theorem split (A : Finset I) (v x : Words I) :
    event A v x = ∏ i, test A v i (x i) := by
  by_cases w : ∀ i ∈ A, x i = v i
  · rw [event,if_pos w]
    symm
    apply prod_eq_one
    intro i _
    by_cases e : i ∈ A
    · simp [test,e,w i e]
    · simp [test,e]
  rw [event,if_neg w]
  push Not at w
  obtain ⟨i,hi,g⟩ := w
  exact (prod_eq_zero (mem_univ i) (by simp [test,hi,g])).symm

theorem event_total (A : Finset I) (v : Words I) :
    ∑ x, event A v x = 7^(Fintype.card I-A.card) := by
  simp_rw [split]
  rw [←Fintype.prod_sum (test A v)]
  have e (i : I) : (∑ a, test A v i a) = if i ∈ A then 1 else 7 := by
    by_cases h : i ∈ A <;> simp [test,h,Letter,ZMod.card]
  simp_rw [e]
  rw [←prod_sdiff (subset_univ A)]
  have p : (∏ i ∈ A, if i ∈ A then (1:ℝ) else 7) = 1 :=
    prod_eq_one (fun i hi => if_pos hi)
  rw [p,mul_one]
  calc
    _ = ∏ _i ∈ univ \ A, (7:ℝ) := by
      apply prod_congr rfl
      intro i hi
      exact if_neg (mem_sdiff.mp hi).2
    _ = _ := by rw [prod_const,card_sdiff_of_subset (subset_univ A),card_univ]

theorem select (A : Finset I) (f : I → ℝ) :
    ∏ i ∈ A, f i = ∏ i, (if i ∈ A then f i else 1) := by
  rw [←prod_filter]
  simp

theorem kill (A B E : Finset I) (v : Words I)
    (h : A.card < (B ∪ E).card) (hd : Disjoint B E)
    (f g : Letter → ℝ) (hf : ∑ a, f a = 0) (hg : ∑ a, g a = 0) :
    ∑ x : Words I, event A v x * ((∏ i ∈ B, f (x i)) * ∏ i ∈ E, g (x i)) = 0 := by
  have ns : ¬ B ∪ E ⊆ A := fun he => (not_le.mpr h) (card_le_card he)
  obtain ⟨j,hj,ha⟩ := not_subset.mp ns
  let F (i : I) (a : Letter) :=
    test A v i a * ((if i ∈ B then f a else 1) * (if i ∈ E then g a else 1))
  have eq (x : Words I) : event A v x * ((∏ i ∈ B, f (x i)) * ∏ i ∈ E, g (x i)) =
      ∏ i, F i (x i) := by
    rw [split,select B,select E,←prod_mul_distrib,←prod_mul_distrib]
  simp_rw [eq]
  rw [←Fintype.prod_sum F]
  apply prod_eq_zero (mem_univ j)
  rcases mem_union.mp hj with b|e
  · have ne : j ∉ E := disjoint_left.mp hd b
    simp [F,test,b,ne,ha,hf]
  · have nb : j ∉ B := disjoint_right.mp hd e
    simp [F,test,e,nb,ha,hg]

theorem diff_kill (A B E : Finset I) (v : Words I)
    (h : A.card < (B ∪ E).card) (hd : Disjoint B E) :
    ∑ x : Words I, event A v x * (diff B x * hh E x) = 0 := by
  have p := kill A B E v h hd T H T_sum H_sum
  have q := kill A B E v h hd H H H_sum H_sum
  simp only [diff,tt,hh,sub_mul,mul_sub,sum_sub_distrib,p,q,sub_self]


theorem chunk_vanish (A : Finset I) (v : Words I) {k : ℕ} (hk : A.card < k) :
    ∑ x, event A v x * chunk k x = 0 := by
  simp only [chunk,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro B hB
  have hb : A.card < (B ∪ ∅).card := by rw [union_empty,FlatPadding.mem.mp hB]; exact hk
  simpa only [hh,prod_empty,mul_one] using diff_kill A B ∅ v hb (by simp)

theorem new_vanish {k l : ℕ} {p : Finset I → Finset I} (hp : Valid k l p)
    (A : Finset I) (v : Words I) (hl : A.card < l) :
    ∑ x, event A v x * newChunk k l p x = 0 := by
  simp only [newChunk,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro B hB
  have hb : A.card < (B ∪ (p B \ B)).card := by
    rw [show B ∪ (p B \ B) = p B by ext i; have e := (hp.1 B hB).1; simp; grind,FlatPadding.mem.mp (hp.1 B hB).2]
    exact hl
  simp only [move,←mul_div_assoc,←sum_div,diff_kill A B (p B \ B) v hb
    (by exact disjoint_sdiff_self_right),zero_div]

theorem lift_event {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (A : Finset I) (v : Words I) (ha : A.card ≤ t) :
    ∑ x, event A v x * lift t P x = 7^(Fintype.card I-A.card) * τ^(Fintype.card I) := by
  have left : ∑ x, event A v x * (∑ k ∈ high I t, chunk k x) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    have e := (mem_sdiff.mp hi).2
    rw [mem_range] at e
    exact chunk_vanish A v (by omega)
  have right : ∑ x, event A v x * (∑ k ∈ range (t+1), newChunk k (t+5) (P k) x) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    exact new_vanish (hp i (Nat.le_of_lt_succ (mem_range.mp hi))) A v (by omega)
  simp only [lift,mul_add,sum_add_distrib,left,right,add_zero,←sum_mul,event_total]

end

end SevenCycle.FlatMarginal

#print axioms SevenCycle.FlatMarginal.split
#print axioms SevenCycle.FlatMarginal.event_total
#print axioms SevenCycle.FlatMarginal.select
#print axioms SevenCycle.FlatMarginal.kill
#print axioms SevenCycle.FlatMarginal.diff_kill
#print axioms SevenCycle.FlatMarginal.chunk_vanish
#print axioms SevenCycle.FlatMarginal.new_vanish
#print axioms SevenCycle.FlatMarginal.lift_event
