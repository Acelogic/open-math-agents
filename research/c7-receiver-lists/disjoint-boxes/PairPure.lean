import PairTheta

/-!
Any verified set of cylinder inequalities for the unscaled kernel
gives an exact optimum on the whole word space.
-/
namespace SevenCycle.PairPure
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairBox
  SevenCycle.PairMixture SevenCycle.PairRelaxation
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

theorem exact_value (U : ℕ → ℝ)
    (hw : ∀ (E : Finset I) (v : Vec I), 1 ≤ fixed univ E →
      mass (Fintype.card I) univ E v ≤ U (free univ E)) :
    ∃ X, Feasible (id : Vec I → Vec I) U X ∧ score X = τ^Fintype.card I := by
  have hv : (0:ℝ) < Fintype.card (Vec I) := by exact_mod_cast Fintype.card_pos
  have h : Feasible (id : Vec I → Vec I) U (candidate id 1) := by
    constructor
    · intro i j
      rw [candidate,candidate,←neg_sub (id j) (id i),reverse]
    · intro f
      apply le_trans _ (quadratic Function.injective_id zero_le_one le_rfl f)
      have hp := u_pos
      positivity
    · exact fun i j => div_nonneg (mixed_nonneg zero_le_one le_rfl _) hv.le
    · simp [candidate,mixed_zero]
    · intro i j h hn
      rw [candidate,id_eq,id_eq,mixed_near _ _ (sub_ne_zero.mpr h) hn,zero_div]
    · intro i E v he
      simp only [candidate,←sum_div,sub_self,mixed_zero,←mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_right _ hv.le
      apply le_trans (rows_bound Function.injective_id zero_le_one le_rfl i E v)
      simpa only [mixed,sub_self,ite_self,one_mul,zero_add,mass] using hw E v he
  refine ⟨_,h,le_antisymm (PairTheta.upper h) ?_⟩
  have e := quadratic (z:=(id : Vec I → Vec I)) Function.injective_id zero_le_one
    le_rfl (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at e
  apply le_trans _ e
  have hm : (Fintype.card (Vec I) : ℝ) = 7^Fintype.card I := by
    simp [Vec,Letter,ZMod.card]
  rw [hm,u,div_pow]
  exact le_of_eq (by field_simp)

end

end SevenCycle.PairPure

#print axioms SevenCycle.PairPure.exact_value
