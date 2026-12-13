import FlatDual

/-!
What a two-part PSD splitting must say on one coordinate at equality.
The other coordinates are averaged with the Lovász kernel. The result
forces the ordinary one-letter difference profile even after one
arbitrary additional word is specified.
-/
namespace SevenCycle.FlatCross
open Finset Matrix SevenCycle.PairSeed SevenCycle.PairTheta
  SevenCycle.FlatProduct SevenCycle.FlatDual
noncomputable section

def β := 1/(a+1)
theorem beta_big : 1/2 < β := by
  unfold β
  rw [lt_div_iff₀ (by linarith [a_pos])]
  linarith [a_bounds.2]

theorem beta_pos : 0 < β := by linarith [beta_big]

theorem adjacent : H 1 = β := by
  unfold H β
  rw [mul_one,mul_one]
  change (a*a+b*b-a*b)/den = _
  rw [div_eq_div_iff den_pos.ne' (by linarith [a_pos] : a+1≠0)]
  unfold den r b
  linear_combination a^2*cubic

theorem h_nn (x : Letter) : 0 ≤ H x := by
  by_cases h : x=0 ∨ x=1 ∨ x= -1
  · rcases h with rfl|rfl|rfl
    · rw [H_zero]; norm_num
    · rw [adjacent]; exact beta_pos.le
    · rw [symm,adjacent]; exact beta_pos.le
  rw [PairTheta.H_far x h]

theorem step (x t : Letter) :
    H (x-t) = (if x=t then 1 else 0) + (if x=t-1 then β else 0) +
      (if x=t+1 then β else 0) := by
  have e : x=t ↔ x-t=0 := sub_eq_zero.symm
  have l : x=t-1 ↔ x-t= -1 := by constructor <;> intro h <;> linear_combination h
  have r : x=t+1 ↔ x-t=1 := by constructor <;> intro h <;> linear_combination h
  simp only [e,l,r]
  by_cases h : x-t=0 ∨ x-t=1 ∨ x-t= -1
  · rcases h with h|h|h
    · rw [h,H_zero,if_pos rfl,if_neg (by decide : (0:Letter) ≠ -1),
        if_neg (by decide : (0:Letter) ≠ 1)]; ring
    · rw [h,adjacent,if_neg (by decide : (1:Letter) ≠ 0),
        if_neg (by decide : (1:Letter) ≠ -1),if_pos rfl]; ring
    · rw [h,FlatDual.symm,adjacent,if_neg (by decide : (-1:Letter) ≠ 0),
        if_pos rfl,if_neg (by decide : (-1:Letter) ≠ 1)]; ring
  rw [PairTheta.H_far _ h,if_neg (by tauto : ¬x-t=0),
    if_neg (by tauto : ¬x-t= -1),if_neg (by tauto : ¬x-t=1)]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def tail (i : I) (x : Words I) := ∏ j ∈ univ.erase i, H (x j)
def mark (i : I) (t : Letter) : Words I := fun j => if j=i then t else 0

theorem tail_nn (i : I) (x : Words I) : 0 ≤ tail i x :=
  prod_nonneg (fun _ _ => h_nn _)

theorem factor (i : I) (x : Words I) (t : Letter) :
    G (x-mark i t) = tail i x * H (x i-t) := by
  rw [G,←prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [mark,(mem_erase.mp hj).1]
  · simp [mark]

def row (A : Matrix (Words I) (Words I) ℝ) (x : Words I) (i : I) (t : Letter) :=
  ∑ z with z i = t, A x z * tail i z

theorem recurrence {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i : I) (d : Letter) :
    row A x i d + row A x i (d-1)*β + row A x i (d+1)*β = f x := by
  have h := contact hf hm ha x (mark i d)
  simp only [factor, step, mul_add, mul_ite, mul_one, mul_zero,
    ←mul_assoc, sum_add_distrib,←sum_filter,←sum_mul] at h
  exact h


theorem outside {i : I} (x : Words I) (h : x i = 0 ∨ x i = 1 ∨ x i = -1)
    (g : ¬ Close x) : tail i x = 0 := by
  rw [Close,not_forall] at g
  obtain ⟨j,hj⟩ := g
  have ne : j≠i := by rintro rfl; exact hj h
  exact prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) (PairTheta.H_far _ hj)

theorem row_zero {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (ha : Split f A) (x : Words I) (i : I) :
    row A x i 0 = f x := by
  rw [row,sum_eq_single (0:Words I)]
  · simp [ha.root,tail,H_zero]
  · intro z hz h
    by_cases k : Close z
    · rw [ha.vanish x z k h,zero_mul]
    rw [outside (i:=i) z (.inl (mem_filter.mp hz).2) k,mul_zero]
  · simp

theorem row_one {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (ha : Split f A) (x : Words I) (i : I) :
    row A x i 1 = 0 := by
  apply sum_eq_zero
  intro z hz
  have e := (mem_filter.mp hz).2
  have ne : z≠0 := by rintro rfl; exact (by decide : (0:Letter) ≠ 1) e
  by_cases k : Close z
  · rw [ha.vanish x z k ne,zero_mul]
  rw [outside (i:=i) z (.inr (.inl e)) k,mul_zero]

theorem row_two {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i : I) :
    row A x i 2 = a * f x := by
  have w := recurrence hf hm ha x i 1
  rw [sub_self,one_add_one_eq_two,row_zero ha,row_one ha,β] at w
  have h : 0 < a+1 := by linarith [a_pos]
  field_simp at w
  linarith only [w]

theorem row_three {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i : I) :
    row A x i 3 = b * f x := by
  have w := recurrence hf hm ha x i 2
  rw [show (2:Letter)-1=1 by decide,show (2:Letter)+1=3 by decide,
    row_one ha,row_two hf hm ha,β] at w
  have h : 0 < a+1 := by linarith [a_pos]
  field_simp at w
  unfold b
  linarith only [w]

theorem lower {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (ha : Split f A) (x : Words I) (i : I) :
    f x * tail i x ≤ row A x i (x i) := by
  rw [←ha.diag x]
  exact single_le_sum (f:=fun z => A x z * tail i z)
    (fun z _ => mul_nonneg (ha.nn _ _) (tail_nn _ _))
    (mem_filter.mpr ⟨mem_univ x,rfl⟩)


theorem two_missing {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i : I) (hi : x i = 2)
    (h : a < tail i x) : f x = 0 := by
  have g := lower ha x i
  rw [hi,row_two hf hm ha,mul_comm a] at g
  by_contra e
  exact (not_lt.mpr g) (mul_lt_mul_of_pos_left h (lt_of_le_of_ne (hf.nonneg x) (Ne.symm e)))

theorem three_missing {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i : I) (hi : x i = 3)
    (h : b < tail i x) : f x = 0 := by
  have g := lower ha x i
  rw [hi,row_three hf hm ha,mul_comm b] at g
  by_contra e
  exact (not_lt.mpr g) (mul_lt_mul_of_pos_left h (lt_of_le_of_ne (hf.nonneg x) (Ne.symm e)))

theorem one_site (i : I) (d : Letter) : tail i (mark i d) = 1 := by
  apply prod_eq_one
  intro j hj
  simp [mark,(mem_erase.mp hj).1,H_zero]

theorem forbidden {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (i : I) :
    f (mark i 2) = 0 ∧ f (mark i 3) = 0 := by
  constructor
  · apply two_missing hf hm ha _ i (by simp [mark])
    rw [one_site]
    linarith [a_bounds.2]
  · apply three_missing hf hm ha _ i (by simp [mark])
    rw [one_site]
    unfold b
    nlinarith [a_pos]

theorem additional {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x : Words I) (i j : I) (hne : i ≠ j)
    (hi : x i = 3) (hj : x j = 1 ∨ x j = -1)
    (hr : ∀ k : I, k ≠ i → k ≠ j → x k = 0) : f x = 0 := by
  apply three_missing hf hm ha x i hi
  have e : tail i x = β := by
    rw [tail,prod_eq_single j]
    · rcases hj with t|t
      · rw [t,adjacent]
      rw [t,FlatDual.symm,adjacent]
    · intro k hk kj
      rw [hr k (mem_erase.mp hk).1 kj,H_zero]
    · simp [hne.symm]
  rw [e]
  unfold b
  nlinarith [beta_big,a_bounds.1]

theorem no_extension [Nonempty I] {t : ℕ} {f : Words I → ℝ}
    (h : FlatWitness.Witness t f) :
    ¬ ∃ A, Split f A := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rintro ⟨A,ha⟩
  have w := (forbidden (FlatMaximum.to_candidate h) h.score ha i).1
  have g : ¬ Close (mark i 2) := by
    intro n
    have e := n i
    simp only [mark,if_true] at e
    exact (by decide : ¬ ((2:Letter)=0 ∨ (2:Letter)=1 ∨ (2:Letter)= -1)) e
  have u := (h.range _ g).1
  rw [w] at u
  have v := u_pos
  exact (not_lt.mpr u) (by positivity)

end

end SevenCycle.FlatCross

#print axioms SevenCycle.FlatCross.beta_big
#print axioms SevenCycle.FlatCross.beta_pos
#print axioms SevenCycle.FlatCross.adjacent
#print axioms SevenCycle.FlatCross.h_nn
#print axioms SevenCycle.FlatCross.step
#print axioms SevenCycle.FlatCross.tail_nn
#print axioms SevenCycle.FlatCross.factor
#print axioms SevenCycle.FlatCross.recurrence
#print axioms SevenCycle.FlatCross.outside
#print axioms SevenCycle.FlatCross.row_zero
#print axioms SevenCycle.FlatCross.row_one
#print axioms SevenCycle.FlatCross.row_two
#print axioms SevenCycle.FlatCross.row_three
#print axioms SevenCycle.FlatCross.lower
#print axioms SevenCycle.FlatCross.two_missing
#print axioms SevenCycle.FlatCross.three_missing
#print axioms SevenCycle.FlatCross.one_site
#print axioms SevenCycle.FlatCross.forbidden
#print axioms SevenCycle.FlatCross.additional
#print axioms SevenCycle.FlatCross.no_extension
