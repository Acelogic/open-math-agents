import ThreeBlock

/-!
Linear aggregation of pair and triple matrices. We use one common
normalizing divisor, the size of a fiber. A slice at an aggregated
coordinate includes every old slice over that coordinate.
-/
namespace SevenCycle.ThreeFibers
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeQuad
  SevenCycle.ThreeForm SevenCycle.ThreeMoment
noncomputable section
variable {W V I : Type} [Fintype W] {r : W → Words I} {M : ℝ}
  {X : W → W → ℝ} {Y : W → W → W → ℝ} {k : ℕ}
open SevenCycle.ThreeBlock

variable [DecidableEq V] {p : W → V}

def block (p : W → V) (i : V) : Finset W := univ.filter (fun x => p x = i)
def shrink (p : W → V) (k : ℕ) (X : W → W → ℝ) (i j : V) : ℝ :=
  (∑ x ∈ block p i, ∑ y ∈ block p j, X x y) / k
def slice (p : W → V) (k : ℕ) (Y : W → W → W → ℝ) (a : V) : V → V → ℝ :=
  shrink p k (total (block p a) Y)

theorem belongs {i : V} {x : W} : x ∈ block p i ↔ p x = i := by simp [block]

theorem distinct {i j : V} {x y : W} (hx : x ∈ block p i) (hy : y ∈ block p j)
    (e : i ≠ j) : x ≠ y := by
  rintro rfl
  exact e ((belongs.mp hx).symm.trans (belongs.mp hy))

theorem sub (p : W → V) (k : ℕ) (A B : W → W → ℝ) (i j : V) :
    shrink p k A i j - shrink p k B i j =
      shrink p k (fun x y => A x y - B x y) i j := by
  simp only [shrink,sum_sub_distrib,sub_div]

theorem expand (p : W → V) (k : ℕ) (Y : W → W → W → ℝ) (i j l : V) :
    slice p k Y i j l =
      (∑ x ∈ block p i, ∑ y ∈ block p j, ∑ z ∈ block p l, Y x y z) / k := by
  rw [slice,shrink]
  apply congrArg (· / (k:ℝ))
  rw [sum_comm (s:=block p i) (t:=block p j)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  rfl

theorem positive [Fintype V] (p : W → V) (k : ℕ) (h : (Matrix.of X).PosSemidef) :
    (Matrix.of (shrink p k X)).PosSemidef := by
  let B : Matrix W V ℝ := Matrix.of fun x i => if p x = i then 1 else 0
  have e (i : V) (y : W) :
      (B.conjTranspose * Matrix.of X) i y = ∑ x ∈ block p i, X x y := by
    simp only [Matrix.mul_apply,B,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial,
      ite_mul,one_mul,zero_mul,block,sum_filter]
  have d : Matrix.of (shrink p k X) = (k:ℝ)⁻¹ • (B.conjTranspose * Matrix.of X * B) := by
    ext i j
    rw [Matrix.smul_apply,Matrix.of_apply,shrink,div_eq_inv_mul,sum_comm,Matrix.mul_apply]
    simp only [e,smul_eq_mul,B,Matrix.of_apply,mul_ite,mul_one,mul_zero,block,sum_filter]
  rw [d]
  exact (h.conjTranspose_mul_mul_same B).smul (by positivity)

theorem positive_sum (h : Core r M X Y) (S : Finset W) :
    (Matrix.of (total S Y)).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    convert (Matrix.PosSemidef.zero (n:=W) (R:=ℝ)) using 1
    ext
    simp [total]
  | @insert x s hx ih =>
    convert (h.part x).add ih using 1
    ext
    simp [total,hx]

theorem sum_shrink [Fintype V] (p : W → V) (k : ℕ) (X : W → W → ℝ) (i : V) :
    ∑ j, shrink p k X i j = (∑ x ∈ block p i, ∑ y, X x y) / k := by
  simp only [shrink,←sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => sum_fiberwise univ p (X x)

theorem sum_slice [Fintype V] (p : W → V) (k : ℕ) (Y : W → W → W → ℝ) (i j : V) :
    ∑ l, slice p k Y i j l = (∑ x ∈ block p i, ∑ y ∈ block p j, ∑ z, Y x y z) / k := by
  simp only [expand,←sum_div]
  rw [sum_comm]
  apply congrArg (· / (k:ℝ))
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_fiberwise univ p (Y x y)

end

end SevenCycle.ThreeFibers

#print axioms SevenCycle.ThreeFibers.belongs
#print axioms SevenCycle.ThreeFibers.distinct
#print axioms SevenCycle.ThreeFibers.sub
#print axioms SevenCycle.ThreeFibers.expand
#print axioms SevenCycle.ThreeFibers.positive
#print axioms SevenCycle.ThreeFibers.positive_sum
#print axioms SevenCycle.ThreeFibers.sum_shrink
#print axioms SevenCycle.ThreeFibers.sum_slice
