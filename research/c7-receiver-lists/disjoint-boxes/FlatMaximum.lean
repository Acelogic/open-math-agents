import FlatWitness
import PairTheta

/-!
Match the new lower witness with the old Lovász upper test. This
supremum is over real functions, without an integrality requirement.
-/
namespace SevenCycle.FlatMaximum
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatWitness SevenCycle.PairRelaxation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

structure Candidate (t : ℕ) (f : Words I → ℝ) : Prop where
  root : f 0 = 1
  even : ∀ x, f (-x) = f x
  positive : Good f
  nonneg : ∀ x, 0 ≤ f x
  vanish : ∀ x, Close x → x ≠ 0 → f x = 0
  uniform : ∀ (A : Finset I) (v : Words I), A.card ≤ t →
    ∑ x with ∀ i ∈ A, x i = v i, f x = (∑ x, f x) / 7^A.card

theorem positive {f : Words I → ℝ} (hf : Good f) :
    PSD (fun x y : Words I => f (x-y)) := by
  intro v
  have g := Matrix.PosSemidef.dotProduct_mulVec_nonneg hf v
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,mul_sum] at g
  apply le_trans g
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem to_candidate {t : ℕ} {f : Words I → ℝ} (h : Witness t f) : Candidate t f := by
  refine ⟨h.root,h.even,h.positive,h.nonneg,h.vanish,?_⟩
  rw [h.score]
  exact h.uniform

theorem upper {t : ℕ} {f : Words I → ℝ} (h : Candidate t f) :
    (∑ x, f x) ≤ τ^(Fintype.card I) := by
  let X (x y : Words I) := f (x-y)
  have s := (PairTheta.tensor (positive h.positive) (id : Words I → Words I) univ).2
  have e : score (PairTheta.lift X (id : Words I → Words I) univ) =
      Fintype.card (Words I) := by
    have row (x : Words I) :
        ∑ y, PairTheta.lift X id univ x y = 1 := by
      rw [sum_eq_single x]
      · simp [PairTheta.lift,X,h.root,PairTheta.H_zero]
      · intro y _ hy
        by_cases a : Close (x-y)
        · simp [PairTheta.lift,X,h.vanish _ a (sub_ne_zero.mpr (Ne.symm hy))]
        unfold Close at a
        rw [not_forall] at a
        obtain ⟨i,hi⟩ := a
        rw [PairTheta.lift,prod_eq_zero (mem_univ i) (PairTheta.H_far _ hi),mul_zero]
      · simp
    simp only [score,row,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have d : score X = (Fintype.card (Words I):ℝ) * ∑ x, f x := by
    have r (x : Words I) : (∑ y, X x y) = ∑ y, f y :=
      (Equiv.subLeft x).sum_comp f
    simp only [score,r,sum_const,card_univ,nsmul_eq_mul]
  change score X ≤ τ^((univ : Finset I).card) * score (PairTheta.lift X id univ) at s
  rw [d,e,card_univ,mul_comm (τ^_)] at s
  exact le_of_mul_le_mul_left s (by exact_mod_cast Fintype.card_pos)

theorem optimum {t : ℕ} (hn : 2200 ≤ Fintype.card I)
    (ht : 22*t ≤ 7*Fintype.card I) :
    IsGreatest {m : ℝ | ∃ f : Words I → ℝ, Candidate t f ∧ m = ∑ x, f x}
      (τ^(Fintype.card I)) := by
  obtain ⟨f,hf⟩ := result hn ht
  refine ⟨⟨f,to_candidate hf,hf.score.symm⟩,?_⟩
  rintro m ⟨g,hg,rfl⟩
  exact upper hg

end

end SevenCycle.FlatMaximum

#print axioms SevenCycle.FlatMaximum.positive
#print axioms SevenCycle.FlatMaximum.to_candidate
#print axioms SevenCycle.FlatMaximum.upper
#print axioms SevenCycle.FlatMaximum.optimum
