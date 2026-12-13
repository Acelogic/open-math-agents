import ThreeTest

/-!
Moment constraints on the vertices themselves. The stronger small-entry
estimates in Sparse will be used to combine repeated copies of a word.
-/
namespace SevenCycle.ThreeMoment
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeEstimates
  SevenCycle.ThreeScale SevenCycle.ThreeQuad SevenCycle.ThreeForm SevenCycle.ThreeMatrix
  SevenCycle.ThreeCounts SevenCycle.ThreePositive SevenCycle.ThreePull
  SevenCycle.ThreeContract SevenCycle.ThreeKernel SevenCycle.ThreeTest
noncomputable section

variable {V I : Type} [Fintype V]

structure Core (r : V → Words I) (M : ℝ) (X : V → V → ℝ) (Y : V → V → V → ℝ) : Prop where
  sx : ∀ x y, X x y = X y x
  sy : ∀ x y z, Y x y z = Y x z y
  perm : ∀ x y z, Y x y z = Y y x z
  diag : ∀ x, X x x = 1
  duplicate : ∀ x y, Y x y y = X x y
  sep : ∀ x y, x ≠ y → Close (r x - r y) → X x y = 0
  off : ∀ x y z, X x y = 0 → Y x y z = 0
  nx : ∀ x y, 0 ≤ X x y
  ny : ∀ x y z, 0 ≤ Y x y z
  row : ∀ x, ∑ y, X x y = M
  triple : ∀ x y, ∑ z, Y x y z = M * X x y
  part : ∀ x, (Matrix.of (Y x)).PosSemidef
  rest : ∀ x, (Matrix.of (fun y z => X y z - Y x y z)).PosSemidef

structure Law (r : V → Words I) (M : ℝ) (X : V → V → ℝ) (Y : V → V → V → ℝ)
    : Prop extends Core r M X Y where
  below : ∀ x y z, Y x y z ≤ X x y
  lower : ∀ x y z, X x y + X x z - 1 ≤ Y x y z

structure Sparse (r : V → Words I) (M : ℝ) (X : V → V → ℝ) (Y : V → V → V → ℝ)
    (k : ℕ) : Prop extends Core r M X Y where
  basis : ∀ u, 1/2 * en u ≤ form X u
  single : ∀ x u, (∑ y, X x y * u y) = 0 → k * form (Y x) u ≤ 1/2 * en u
  tiny : ∀ x y, x ≠ y → k*X x y ≤ 1/2
  next : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → k*Y x y z ≤ X x y

variable {r : V → Words I} {M : ℝ} {X : V → V → ℝ} {Y : V → V → V → ℝ}

theorem repeat_first (h : Core r M X Y) (x y : V) : Y x x y = X x y := by
  rw [h.sy,h.perm,h.duplicate,h.sx]

theorem pair_pos (h : Core r M X Y) (x : V) : (Matrix.of X).PosSemidef := by
  have a := (h.rest x).add (h.part x)
  convert a using 1
  ext y z
  simp only [Matrix.of_apply,Matrix.add_apply,sub_add_cancel]

variable {W : Type} [AddGroup W] [Fintype W]
def two (f : W → ℝ) (x y : W) := f (x-y)
def three (A : W → W → ℝ) (x y z : W) := A (y-x) (z-x)

theorem to_core {p : W → Words I} {f : W → ℝ} {A : W → W → ℝ}
    (h : Test p f A) : Core p (∑ x, f x) (two f) (three A) := by
  refine ⟨?_,?_,?_,?_,?_,h.separated,?_,fun x y => h.nn _,fun x y z => (h.interval _ _).1,
    fun _ => conv_const f _,?_,?_,?_⟩
  · intro x y
    rw [two,two,←neg_sub x y,h.even]
  · intro x y z
    exact h.symm _ _
  · intro x y z
    rw [three,three,←h.base (y-x) (z-x),neg_sub,sub_sub_sub_cancel_right]
  · intro x
    rw [two,sub_self,h.root]
  · intro x y
    rw [three,h.diag,two,←neg_sub x y,h.even]
  · intro x y z hx
    have e : f (y-x) = 0 := by rw [←neg_sub x y,h.even]; exact hx
    exact le_antisymm ((h.interval _ _).2.trans e.le) (h.interval _ _).1
  · intro x y
    have e : ∑ z, three A x y z = ∑ z, A (y-x) z :=
      Equiv.sum_comp (Equiv.subRight x) (A (y-x))
    rw [e,h.size_eq,two,←neg_sub x y,h.even,mul_comm]
  · intro x
    exact h.pos.submatrix (fun y => y-x)
  · intro x
    have b := h.neg.submatrix (fun y => y-x)
    convert b using 1
    ext y z
    simp only [Matrix.of_apply,Matrix.submatrix_apply,three,two,sub_sub_sub_cancel_right]

end

end SevenCycle.ThreeMoment

#print axioms SevenCycle.ThreeMoment.repeat_first
#print axioms SevenCycle.ThreeMoment.pair_pos
#print axioms SevenCycle.ThreeMoment.to_core
