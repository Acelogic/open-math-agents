import PairKernel

/-!
A cylinder fixes some letters to arbitrary adjacent pairs. Its other
letters are free. Outside the active set we store the word with zeroes.
-/
namespace SevenCycle.PairBox
open Finset Function SevenCycle.PairSeed SevenCycle.PairKernel
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]
def edge (t : Letter) : Finset Letter := {t,t+1}
def allowed (E : Finset I) (v : Vec I) (i : I) : Finset Letter :=
  if i ∈ E then edge (v i) else univ

def box (A E : Finset I) (v : Vec I) : Finset (Vec I) :=
  Fintype.piFinset fun i => if i ∈ A then allowed E v i else {0}

def fixed (A E : Finset I) := (A.filter (· ∈ E)).card
def free (A E : Finset I) := (A.filter (· ∉ E)).card

omit [Fintype I] in
theorem size (A E : Finset I) : fixed A E + free A E = A.card :=
  card_filter_add_card_filter_not (s:=A) (· ∈ E)

omit [Fintype I] in
theorem counts {A E : Finset I} {i : I} (hi : i ∈ A) (he : i ∈ E) :
    fixed A E = fixed (A.erase i) E + 1 ∧ free A E = free (A.erase i) E := by
  unfold fixed free
  rw [filter_erase,filter_erase,
    card_erase_add_one (mem_filter.mpr ⟨hi,he⟩),
    erase_eq_of_notMem (by simp [he] : i ∉ A.filter (· ∉ E))]
  exact ⟨rfl,rfl⟩

omit [Fintype I] in
theorem counts_free {A E : Finset I} {i : I} (hi : i ∈ A) (he : i ∉ E) :
    fixed A E = fixed (A.erase i) E ∧ free A E = free (A.erase i) E + 1 := by
  unfold fixed free
  rw [filter_erase,filter_erase,
    card_erase_add_one (mem_filter.mpr ⟨hi,he⟩),
    erase_eq_of_notMem (by simp [he] : i ∉ A.filter (· ∈ E))]
  exact ⟨rfl,rfl⟩

theorem sep (t : Letter) : t ≠ t+1 := by
  revert t; decide

theorem card_edge (t : Letter) : (edge t).card = 2 := by
  rw [edge,card_insert_of_notMem (by simpa using sep t),card_singleton]

theorem card_box (A E : Finset I) (v : Vec I) :
    (box A E v).card = 2^fixed A E * 7^free A E := by
  rw [box,Fintype.card_piFinset]
  have h (i : I) : (if i ∈ A then allowed E v i else {0}).card =
      if i ∈ A then (if i ∈ E then 2 else 7) else 1 := by
    simp only [allowed]
    split_ifs <;> simp [card_edge,ZMod.card]
  simp_rw [h]
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_ite]
  simp [fixed,free]

theorem mem_box (A E : Finset I) (v x : Vec I) :
    x ∈ box A E v ↔ ∀ i, (if i ∈ A then x i ∈ allowed E v i else x i = 0) := by
  simp only [box,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  split <;> simp_all

theorem slice {A : Finset I} (E : Finset I) (v : Vec I) {i : I} (hi : i ∈ A)
    (f : Vec I → ℝ) :
    ∑ x ∈ box A E v, f x =
    ∑ t ∈ allowed E v i, ∑ x ∈ box (A.erase i) E v, f (update x i t) := by
  rw [← sum_product _ _ (fun p => f (update p.2 i p.1))]
  refine sum_bij' (fun x _ => (x i,update x i 0)) (fun p _ => update p.2 i p.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_box] at hx
    rw [mem_product,mem_box]
    refine ⟨by simpa [hi] using hx i, ?_⟩
    intro j
    by_cases h : j=i
    · simp [h]
    · simpa [h] using hx j
  · rintro ⟨t,x⟩ hx
    rw [mem_product,mem_box] at hx
    rw [mem_box]
    intro j
    by_cases h : j=i
    · simpa [hi,h] using hx.1
    · simpa [h] using hx.2 j
  · intro x _
    simp
  · rintro ⟨t,x⟩ hx
    rw [mem_product,mem_box] at hx
    have h : x i = 0 := by simpa using hx.2 i
    simp [←h]
  · intro x _
    simp

def mass (n : ℕ) (A E : Finset I) (v : Vec I) : ℝ :=
  ∑ x ∈ box A E v, K n A x

def off (B : Finset Letter) := ∑ t ∈ B, if t = 0 then (0:ℝ) else D t

theorem off_all : off univ = τ - 1 := by
  have h : off univ + 1 = ∑ t, D t := by
    have e : (1:ℝ) = ∑ t : Letter, if t = 0 then D t else 0 := by simp [D_zero]
    rw [e,off,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  linarith [sum_D]

theorem off_edge (t : Letter) (h : 0 ∈ edge t) : off (edge t) = 0 := by
  rw [edge,mem_insert,mem_singleton] at h
  rw [off,edge,sum_insert (by simpa using sep t),sum_singleton]
  rcases h with h|h
  · subst t; simp [D_one]
  · have he : t = -1 := by rw [←add_eq_zero_iff_eq_neg]; exact h.symm
    rw [he]; simp [D_neg_one]

theorem off_le (t : Letter) : off (edge t) ≤ r := by
  apply le_trans _ (D_edge t)
  rw [off,edge,sum_insert (by simpa using sep t),sum_singleton]
  exact add_le_add (by split; exact D_nonneg _; exact le_rfl)
    (by split; exact D_nonneg _; exact le_rfl)

def component (n : ℕ) (A E : Finset I) (v : Vec I) (i : I) :=
  (if 0 ∈ allowed E v i then mass n (A.erase i) E v else 0) +
  off (allowed E v i)*u^n*(box (A.erase i) E v).card

theorem recurrence (n : ℕ) (A E : Finset I) (v : Vec I) :
    mass (n+1) A E v = (∑ i ∈ A, component n A E v i) / (n+1:ℝ) := by
  unfold mass
  simp only [K,←sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [slice E v hi]
  have h (t : Letter) (x : Vec I) :
      K n (A.erase i) (update x i t) = K n (A.erase i) x := by
    exact depends _ _ _ _ (fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
  have e (t : Letter) :
      (∑ x ∈ box (A.erase i) E v,
        if update x i t i = 0 then K n (A.erase i) (update x i t)
        else D (update x i t i) * u^n) =
      (if t = 0 then mass n (A.erase i) E v else 0) +
      (if t = 0 then 0 else D t) * u^n * (box (A.erase i) E v).card := by
    by_cases ht : t = 0
    · simp [ht,h,mass]
    · simp [ht,mul_comm]
  simp_rw [e]
  simp only [component,off,sum_add_distrib,sum_ite_eq',sum_mul]

end

end SevenCycle.PairBox

#print axioms SevenCycle.PairBox.size
#print axioms SevenCycle.PairBox.counts
#print axioms SevenCycle.PairBox.counts_free
#print axioms SevenCycle.PairBox.sep
#print axioms SevenCycle.PairBox.card_edge
#print axioms SevenCycle.PairBox.card_box
#print axioms SevenCycle.PairBox.mem_box
#print axioms SevenCycle.PairBox.slice
#print axioms SevenCycle.PairBox.off_all
#print axioms SevenCycle.PairBox.off_edge
#print axioms SevenCycle.PairBox.off_le
#print axioms SevenCycle.PairBox.recurrence
