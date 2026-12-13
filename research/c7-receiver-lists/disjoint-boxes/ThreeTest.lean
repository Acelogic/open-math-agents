import ThreeContract
import ThreePositive

/-!
The test uses a matrix conditional on a selected origin and a
complementary matrix. It keeps all permutations of the three words,
including repeated words, and the equations for fixed code size.
A map r may label several vertices by the same word. Such vertices
are mutually confusable.
-/
namespace SevenCycle.ThreeTest
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeEstimates
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm SevenCycle.ThreeMatrix
  SevenCycle.ThreeCounts SevenCycle.ThreePositive SevenCycle.ThreePull
  SevenCycle.ThreeContract SevenCycle.ThreeKernel
noncomputable section

variable {W I : Type} [AddGroup W] [Fintype W]

structure Test (r : W → Words I) (f : W → ℝ) (A : W → W → ℝ) : Prop where
  root : f 0 = 1
  even : ∀ x, f (-x) = f x
  separated : ∀ x y, x ≠ y → Close (r x - r y) → f (x-y) = 0
  nn : ∀ x, 0 ≤ f x
  diag : ∀ x, A x x = f x
  origin : ∀ x, A x 0 = f x
  symm : ∀ x y, A x y = A y x
  base : ∀ x y, A (-x) (y-x) = A x y
  interval : ∀ x y, 0 ≤ A x y ∧ A x y ≤ f x
  diff : ∀ x y, A x y ≤ f (x-y)
  lower : ∀ x y, f x + f y - 1 ≤ A x y
  size_eq : ∀ x, ∑ y, A x y = f x * ∑ y, f y
  pos : (Matrix.of A).PosSemidef
  neg : (Matrix.of (fun x y => f (x-y) - A x y)).PosSemidef

theorem pair {r : W → Words I} {f : W → ℝ} {A : W → W → ℝ} (h : Test r f A) :
    (Matrix.of (fun x y => f (x-y))).PosSemidef := by
  have w := h.neg.add h.pos
  convert w using 1
  ext x y
  simp only [Matrix.add_apply,Matrix.of_apply,sub_add_cancel]

variable [DecidableEq W] [Fintype I] [DecidableEq I]

theorem possible {r : W → Words I} {k : ℕ} (h : Fibers r k)
    (pos : 1 ≤ k) (hi : Invariant r) (big : 1000 * k * 5^(Fintype.card I) ≤ size W) :
    ∃ f A, Test r f A ∧ size W / (k * rate (Fintype.card I)) / 100 ≤ ∑ x, f x := by
  have d := setup h pos hi big
  obtain ⟨v,hv⟩ := balance d
  let L := (k:ℝ) * rate (Fintype.card I)
  refine ⟨freq (model r) L,joint (model r) v L,⟨at0 d,even d,?_,nonneg d,main_diag hv,
    origin hv,swap hv,reanchor hv,interval hv,pair_bound hv,complement hv,sum_row hv,
    joint_pos hv,rest_pos hv⟩,?_⟩
  · intro x y e c
    rw [freq,atZero,if_neg (sub_ne_zero.mpr e),model,hi x y,all_near _ c,sub_self,
      mul_zero,add_zero]
  · rw [amount d]
    exact scale_large d

end

end SevenCycle.ThreeTest

#print axioms SevenCycle.ThreeTest.pair
#print axioms SevenCycle.ThreeTest.possible
