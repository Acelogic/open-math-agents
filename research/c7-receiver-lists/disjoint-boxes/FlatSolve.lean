import Mathlib

/-!
Interpolation on a small set. Control the norm with a row estimate
and use injectivity in finite dimension to obtain the coefficients.
-/
namespace SevenCycle.FlatSolve
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem row_control {K : Matrix V V ℝ} {e : ℝ} (he : 0 ≤ e)
    (hk : ∀ i j, |K i j - (if i=j then 1 else 0)| ≤ 3*e)
    (hs : (Fintype.card V : ℝ)*e ≤ 1/256)
    (c : V → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |(K *ᵥ c) i| ≤ 9/5*b) (v : V) :
    |c v| ≤ 2*b := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |c j|) ⟨v,mem_univ v⟩
  have r : |(K *ᵥ c) i - c i| ≤ 3/256 * |c i| := by
    have eq : (K *ᵥ c) i - c i =
        ∑ j, (K i j - (if i=j then 1 else 0)) * c j := by
      simp [mulVec,dotProduct,sub_mul,sum_sub_distrib]
    rw [eq]
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _ : V, 3*e*|c i| := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hk i j) (hi j hj) (abs_nonneg _) (by positivity)
      _ = 3*((Fintype.card V:ℝ)*e)*|c i| := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr; linarith
  apply le_trans (hi v (mem_univ _))
  have q := abs_sub_le (c i) ((K *ᵥ c) i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at q
  linarith only [q,h i,r,hb]

theorem solve {K : Matrix V V ℝ} {e : ℝ} (he : 0 ≤ e)
    (hk : ∀ i j, |K i j - (if i=j then 1 else 0)| ≤ 3*e)
    (hs : (Fintype.card V : ℝ)*e ≤ 1/256)
    (f : V → ℝ) (hf : ∀ i, |f i| ≤ 9/5*e) :
    ∃ c : V → ℝ, (∀ i, |c i| ≤ 2*e) ∧ ∀ i, ∑ j, K i j*c j = f i := by
  have inj : Function.Injective K.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    rw [mulVecLin_apply] at hc
    funext i
    have d := row_control he hk hs c (b:=0) le_rfl (by simp [hc]) i
    simpa using d
  obtain ⟨c,h⟩ := LinearMap.injective_iff_surjective.mp inj f
  rw [mulVecLin_apply] at h
  exact ⟨c,row_control he hk hs c he (h ▸ hf),fun i => congrFun h i⟩

end

end SevenCycle.FlatSolve

#print axioms SevenCycle.FlatSolve.row_control
#print axioms SevenCycle.FlatSolve.solve
