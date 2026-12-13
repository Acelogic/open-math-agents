import ThreeQuad

/-!
Convert the finite quadratic form estimates into matrix statements.
Two centering operations eliminate the constant direction and the
distinguished point, respectively.
-/
namespace SevenCycle.ThreeForm
open Finset Matrix SevenCycle.ThreeSpace SevenCycle.ThreeQuad
noncomputable section

variable {W : Type} [Fintype W] {A B : W → W → ℝ}

theorem symmetric (h : ∀ x y, A x y = A y x) (u v : W → ℝ) :
    (∑ x, ∑ y, u x * A x y * v y) = ∑ x, ∑ y, v x * A x y * u y := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [h y x]
  ring

theorem killed (h : ∀ x y, A x y = A y x) (w : W → ℝ)
    (hw : ∀ x, ∑ y, A x y * w y = 0) (u : W → ℝ) (c : ℝ) :
    form A (fun x => u x - c * w x) = form A u := by
  have k (v : W → ℝ) : ∑ x, ∑ y, v x * A x y * w y = 0 := by
    simp only [mul_assoc,←mul_sum,hw,mul_zero,sum_const_zero]
  have e (x y : W) :
      (u x-c*w x)*A x y*(u y-c*w y) =
        u x*A x y*u y - c*(u x*A x y*w y) - c*(w x*A x y*u y)
        + c^2*(w x*A x y*w y) := by ring
  rw [form]
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,k,symmetric h w u]
  simp [form]

theorem diff (A B : W → W → ℝ) (v : W → ℝ) :
    form (fun x y => A x y - B x y) v = form A v - form B v := by
  simp only [form,mul_sub,sub_mul,sum_sub_distrib]

theorem add (A B : W → W → ℝ) (v : W → ℝ) :
    form (fun x y => A x y + B x y) v = form A v + form B v := by
  simp only [form,mul_add,add_mul,sum_add_distrib]

theorem scale (a : ℝ) (A : W → W → ℝ) (v : W → ℝ) :
    form (fun x y => a * A x y) v = a * form A v := by
  simp only [form,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem rank_one (f v : W → ℝ) :
    form (fun x y => f x * f y) v = ip f v ^ 2 := by
  rw [form,ip,sq,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem positive (h : ∀ x y, A x y = A y x) (p : ∀ v, 0 ≤ form A v) :
    (Matrix.of A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intros x y
    simp only [Matrix.of_apply,star_trivial,h y x]
  intro v
  apply le_trans (p v)
  apply le_of_eq
  simp only [form,dotProduct,mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,mul_sum,mul_assoc]

theorem center (g u : W → ℝ) (h : 0 < ∑ x, g x) :
    ∃ c : ℝ, (∑ x, wt g (fun z => u z - c) x) = 0 ∧
      weight g (fun z => u z - c) ≤ weight g u := by
  let c := (∑ x, g x * u x) / ∑ x, g x
  have p : ∑ x, g x * u x = c * ∑ x, g x := (div_mul_cancel₀ _ h.ne').symm
  refine ⟨c,?_,?_⟩
  · simp only [wt,mul_sub,sum_sub_distrib,←sum_mul,p,mul_comm c,sub_self]
  have e (x : W) : g x * (u x - c)^2 =
      g x * u x ^ 2 - 2*c*(g x * u x) + c^2*g x := by ring
  simp only [weight,e,sum_add_distrib,sum_sub_distrib,←mul_sum,p]
  linarith only [mul_nonneg (sq_nonneg c) h.le]

end

end SevenCycle.ThreeForm

#print axioms SevenCycle.ThreeForm.symmetric
#print axioms SevenCycle.ThreeForm.killed
#print axioms SevenCycle.ThreeForm.diff
#print axioms SevenCycle.ThreeForm.add
#print axioms SevenCycle.ThreeForm.scale
#print axioms SevenCycle.ThreeForm.rank_one
#print axioms SevenCycle.ThreeForm.positive
#print axioms SevenCycle.ThreeForm.center
