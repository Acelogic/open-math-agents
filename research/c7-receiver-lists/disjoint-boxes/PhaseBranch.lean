import PhaseCore

/-!
Every hit of an admissible product test has exponentially many companions.
This uses the same parity subset for all tests and every choice of pins.
-/
namespace SevenCycle.PhaseBranch
open Finset Classical SevenCycle.PhaseCore
noncomputable section

variable {I : Type} [Fintype I]
def hits (S : Finset (Point I)) (g : Table I) := S.filter fun x => value g x ≠ 0

theorem hit_iff {S : Finset (Point I)} {g : Table I} {x : Point I} :
    x ∈ hits S g ↔ x ∈ S ∧ ∀ i, g i (x i) ≠ 0 := by
  simp only [hits,mem_filter,value,prod_ne_zero_iff,mem_univ,forall_const]

theorem second {S : Finset (Point I)} {g : Table I} {x : Point I} {t : ℕ}
    (p : EvenTests S t) (b : (pins g).card ≤ t) (m : x ∈ hits S g) :
    ∃ y ∈ hits S g, y ≠ x := by
  by_contra! h
  obtain ⟨s,u⟩ := mem_filter.mp m
  apply u
  rw [← p g b]
  symm
  apply sum_eq_single_of_mem _ s
  intro y hy ne
  by_contra q
  exact ne (h y (mem_filter.mpr ⟨hy,q⟩))

def fixAt (g : Table I) (i : I) (a : L) : Table I :=
  fun j b => if j = i then (if b = a then 1 else 0) else g j b

theorem fixed {g : Table I} {i : I} {x : Point I} {S : Finset (Point I)}
    (h : x ∈ hits S g) : x ∈ hits S (fixAt g i (x i)) := by
  obtain ⟨m,q⟩ := hit_iff.mp h
  refine hit_iff.mpr ⟨m,fun j => ?_⟩
  by_cases e : j = i
  · simp [fixAt,e]
  · simpa only [fixAt,if_neg e] using q j

theorem fixed_slice {g : Table I} {i : I} {a : L} {S : Finset (Point I)}
    (h : g i a ≠ 0) {x : Point I} (m : x ∈ hits S (fixAt g i a)) :
    x ∈ hits S g ∧ x i = a := by
  obtain ⟨s,q⟩ := hit_iff.mp m
  have e : x i = a := by
    by_contra e
    exact q i (by simp [fixAt,e])
  refine ⟨hit_iff.mpr ⟨s,fun j => ?_⟩,e⟩
  by_cases eq : j = i
  · simpa [eq,e] using h
  · simpa only [fixAt,if_neg eq] using q j

theorem one_more (g : Table I) (i : I) (a : L) :
    (pins (fixAt g i a)).card ≤ (pins g).card + 1 := by
  have u : pins (fixAt g i a) ⊆ insert i (pins g) := by
    intro j hj
    by_cases e : j = i
    · exact mem_insert.mpr (Or.inl e)
    · apply mem_insert_of_mem
      have q : ∑ v, fixAt g i a j v ≠ 0 := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [fixAt,if_neg e] using q⟩
  exact (card_le_card u).trans (card_insert_le _ _)

theorem branches {S : Finset (Point I)} {t : ℕ} (p : EvenTests S t) (r : ℕ)
    {g : Table I} (b : (pins g).card + r ≤ t) {x : Point I} (m : x ∈ hits S g) :
    2^(r+1) ≤ (hits S g).card := by
  induction r generalizing g x with
  | zero =>
    obtain ⟨y,n,ne⟩ := second p b m
    have two : ({y,x} : Finset (Point I)) ⊆ hits S g :=
      insert_subset n (singleton_subset_iff.mpr m)
    simpa [ne] using card_le_card two
  | succ r ih =>
    obtain ⟨y,n,ne⟩ := second p (by omega) m
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext ne)
    let A := hits S (fixAt g i (x i))
    let D := hits S (fixAt g i (y i))
    have ex : ∀ u ∈ A, u ∈ hits S g ∧ u i = x i :=
      fun _ => fixed_slice ((hit_iff.mp m).2 i)
    have ey : ∀ u ∈ D, u ∈ hits S g ∧ u i = y i :=
      fun _ => fixed_slice ((hit_iff.mp n).2 i)
    have dis : Disjoint A D := disjoint_left.mpr fun u hu hv =>
      hi ((ey u hv).2.symm.trans (ex u hu).2)
    have sub : A ∪ D ⊆ hits S g :=
      union_subset (fun u hu => (ex u hu).1) (fun u hu => (ey u hu).1)
    have bd (a : L) : (pins (fixAt g i a)).card + r ≤ t := by
      have q := one_more g i a
      omega
    have l : 2^(r+1) ≤ A.card := ih (bd _) (fixed m)
    have k : 2^(r+1) ≤ D.card := ih (bd _) (fixed n)
    rw [pow_succ _ (r+1),mul_two]
    exact (Nat.add_le_add l k).trans ((card_union_of_disjoint dis).symm.le.trans (card_le_card sub))

end

end SevenCycle.PhaseBranch

#print axioms SevenCycle.PhaseBranch.hit_iff
#print axioms SevenCycle.PhaseBranch.second
#print axioms SevenCycle.PhaseBranch.fixed
#print axioms SevenCycle.PhaseBranch.fixed_slice
#print axioms SevenCycle.PhaseBranch.one_more
#print axioms SevenCycle.PhaseBranch.branches
