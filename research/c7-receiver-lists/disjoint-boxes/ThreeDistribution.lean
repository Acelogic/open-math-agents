import ThreeMoment

/-!
A regular family of genuine codes gives a feasible moment table.
The same equations that constrain the constructed tables are checked
on indicator vectors, including the two matrix inequalities.
-/
namespace SevenCycle.ThreeDistribution
open Finset SevenCycle.FlatProduct SevenCycle.ThreeMoment SevenCycle.ThreeForm
noncomputable section
variable {V I T : Type} [Fintype T] [Fintype V] {r : V → Words I}
  {f : T → V → ℝ} {M d : ℝ}

structure Family (r : V → Words I) (f : T → V → ℝ) (M d : ℝ) : Prop where
  binary : ∀ t x, f t x = 0 ∨ f t x = 1
  separate : ∀ t x y, x ≠ y → Close (r x - r y) → f t x * f t y = 0
  count : ∀ t, ∑ x, f t x = M
  regular : ∀ x, ∑ t, f t x = d
  pos : 0 < d

def two (f : T → V → ℝ) (d : ℝ) (x y : V) :=
  (∑ t, f t x * f t y) / d
def three (f : T → V → ℝ) (d : ℝ) (x y z : V) :=
  (∑ t, f t x * f t y * f t z) / d

omit [Fintype T] in
theorem rank (a : ℝ) (ha : 0 ≤ a) (g : V → ℝ) :
    (Matrix.of (fun x y => a * (g x * g y))).PosSemidef := by
  apply positive (by intro x y; rw [mul_comm (g x)])
  intro v
  rw [ThreeForm.scale,rank_one]
  exact mul_nonneg ha (sq_nonneg _)

theorem gram (a : T → ℝ) (ha : ∀ t, 0 ≤ a t) (f : T → V → ℝ) (hd : 0 < d) :
    (Matrix.of (fun x y => (∑ t, a t * (f t x * f t y)) / d)).PosSemidef := by
  classical
  have s (S : Finset T) :
      (Matrix.of (fun x y => ∑ t ∈ S, a t * (f t x * f t y))).PosSemidef := by
    induction S using Finset.induction_on with
    | empty =>
      convert (Matrix.PosSemidef.zero (n:=V) (R:=ℝ)) using 1
      ext
      simp
    | @insert t s ht ih =>
      convert (rank (a t) (ha t) (f t)).add ih using 1
      ext
      simp [ht]
  convert (s univ).smul (show 0 ≤ d⁻¹ by positivity) using 1
  ext
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,div_eq_inv_mul]

theorem nn (h : Family r f M d) (t : T) (x : V) : 0 ≤ f t x := by
  rcases h.binary t x with e|e <;> simp [e]

theorem le (h : Family r f M d) (t : T) (x : V) : f t x ≤ 1 := by
  rcases h.binary t x with e|e <;> simp [e]

theorem below (h : Family r f M d) (x y z : V) :
    three f d x y z ≤ two f d x y := by
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact sum_le_sum fun t _ => mul_le_of_le_one_right
    (mul_nonneg (nn h t x) (nn h t y)) (le h t z)

theorem lower (h : Family r f M d) (x y z : V) :
    two f d x y + two f d x z - 1 ≤ three f d x y z := by
  have o : 1 = (∑ t, f t x) / d := by rw [h.regular,div_self h.pos.ne']
  rw [two,two,o,←add_div,←sub_div,←sum_add_distrib,←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ h.pos.le
  apply sum_le_sum
  intro t _
  linarith only [mul_nonneg (nn h t x)
    (mul_nonneg (sub_nonneg.mpr (le h t y)) (sub_nonneg.mpr (le h t z)))]

theorem necessary (h : Family r f M d) : Law r M (two f d) (three f d) := by
  have idm (t : T) (x : V) : f t x * f t x = f t x := by
    rcases h.binary t x with e|e <;> simp [e]
  have ny (x y z : V) : 0 ≤ three f d x y z := div_nonneg
    (sum_nonneg fun t _ => mul_nonneg (mul_nonneg (nn h t x) (nn h t y)) (nn h t z)) h.pos.le
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,ny,?_,?_,?_,?_⟩,below h,lower h⟩
  · intro x y
    simp only [two,mul_comm (f _ x)]
  · intro x y z
    simp only [three,mul_right_comm (f _ x) (f _ y) (f _ z)]
  · intro x y z
    simp only [three,mul_comm (f _ x) (f _ y)]
  · intro x
    simp only [two,idm,h.regular,div_self h.pos.ne']
  · intro x y
    simp only [three,two,mul_assoc,idm]
  · intro x y e c
    simp [two,fun t => h.separate t x y e c]
  · intro x y z e
    exact le_antisymm ((below h x y z).trans e.le) (ny _ _ _)
  · intro x y
    exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (nn h t x) (nn h t y)) h.pos.le
  · intro x
    simp only [two,←sum_div]
    rw [sum_comm]
    simp only [←mul_sum,h.count,←sum_mul,h.regular,mul_div_cancel_left₀ M h.pos.ne']
  · intro x y
    simp only [three,←sum_div]
    rw [sum_comm]
    simp only [two,←mul_sum,h.count,←sum_mul,mul_comm M,mul_div_right_comm]
  · intro x
    unfold three
    simpa only [mul_assoc] using gram (fun t => f t x) (fun t => nn h t x) f h.pos
  · intro x
    convert gram (fun t => 1-f t x) (fun t => sub_nonneg.mpr (le h t x)) f h.pos using 1
    ext y z
    simp only [Matrix.of_apply,three,two,sub_mul,one_mul,mul_assoc,sum_sub_distrib,sub_div]

end

end SevenCycle.ThreeDistribution

#print axioms SevenCycle.ThreeDistribution.rank
#print axioms SevenCycle.ThreeDistribution.gram
#print axioms SevenCycle.ThreeDistribution.nn
#print axioms SevenCycle.ThreeDistribution.le
#print axioms SevenCycle.ThreeDistribution.below
#print axioms SevenCycle.ThreeDistribution.lower
#print axioms SevenCycle.ThreeDistribution.necessary
