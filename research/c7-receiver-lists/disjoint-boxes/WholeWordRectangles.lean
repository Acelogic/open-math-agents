import Mathlib

/-! Finite counting inequalities for the four-word seven-cycle certificate. -/
namespace SevenCycle.WholeWordRectangles

open Finset
noncomputable section

/-- A product draw hits a rectangular word box with the product of its local masses. -/
theorem box_mass {I Y : Type*} [Fintype I] [DecidableEq I]
    (box : I → Finset Y) (p : I → Y → ℝ) :
    (∑ w ∈ Fintype.piFinset box, ∏ i, p i (w i)) = ∏ i, ∑ y ∈ box i, p i y :=
  (Finset.prod_univ_sum box p).symm

/-- Fixing the previously recovered words gives a fresh subprobability on codewords. -/
theorem decoded_row {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (code : Finset X) (box : X → Finset Y)
    (disjoint : (code : Set X).PairwiseDisjoint box)
    (p : Y → ℝ) (nonneg : ∀ y, 0 ≤ p y) (total : ∑ y, p y ≤ 1) :
    ∑ x ∈ code, ∑ y ∈ box x, p y ≤ 1 := by
  calc
    _ = ∑ y ∈ code.biUnion box, p y := (sum_biUnion disjoint).symm
    _ ≤ ∑ y, p y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => nonneg y)
    _ ≤ 1 := total

/-- Sum of success scores for k further whole words after a given decoding history. -/
def continuations {X : Type*} (code : Finset X) (row : List X → X → ℝ) :
    ℕ → List X → ℝ
  | 0, _ => 1
  | n+1, history => ∑ x ∈ code, row history x * continuations code row n (x :: history)

theorem continuations_le_one {X : Type*} (code : Finset X) (row : List X → X → ℝ)
    (nonneg : ∀ h x, 0 ≤ row h x) (rows : ∀ h, ∑ x ∈ code, row h x ≤ 1)
    (k : ℕ) (h : List X) : continuations code row k h ≤ 1 := by
  induction k generalizing h with
  | zero => simp [continuations]
  | succ n ih =>
    calc
      _ ≤ ∑ x ∈ code, row h x * 1 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ih (x :: h)) (nonneg h x)
      _ ≤ 1 := by simpa using rows h

/-- The entire four-word experiment has mass at most one, also for adaptive draws. -/
theorem four_word_mass {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (code : Finset X) (box : X → Finset Y)
    (disjoint : (code : Set X).PairwiseDisjoint box)
    (p : List X → Y → ℝ) (nonneg : ∀ h y, 0 ≤ p h y) (total : ∀ h, ∑ y, p h y ≤ 1) :
    continuations code (fun h x => ∑ y ∈ box x, p h y) 4 [] ≤ 1 := by
  exact continuations_le_one _ _ (fun h x => sum_nonneg fun y _ => nonneg h y)
    (fun h => decoded_row code box disjoint (p h) (nonneg h) (total h)) _ _

/-- Averaging the rotated and reflected experiments gives a simultaneous count bound
if every rectangle's average success score is at least u. -/
theorem count_of_average_score {X I : Type*} [Fintype I] (rect : Finset X)
    (p : I → X → ℝ) (u : ℝ)
    (rows : ∀ i, ∑ x ∈ rect, p i x ≤ 1)
    (score : ∀ x ∈ rect, (Fintype.card I : ℝ) * u ≤ ∑ i, p i x) :
    (rect.card : ℝ) * ((Fintype.card I : ℝ) * u) ≤ Fintype.card I := by
  calc
    _ = ∑ _x ∈ rect, (Fintype.card I : ℝ) * u := by simp
    _ ≤ ∑ x ∈ rect, ∑ i, p i x := sum_le_sum score
    _ = ∑ i, ∑ x ∈ rect, p i x := sum_comm
    _ ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum fun i _ => rows i
    _ = _ := by simp

/-- An edge-cost certificate can be evaluated on the given margins, without
assuming that the full configuration frequencies are known. -/
theorem edge_majorant {X E : Type*} [Fintype X] [Fintype E]
    (w loss : X → ℝ) (edge : X → E → ℝ) (q cost : E → ℝ) (err : ℝ)
    (nonneg : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (margin : ∀ e, ∑ x, w x * edge x e = q e)
    (bound : ∀ x, loss x ≤ err + ∑ e, edge x e * cost e) :
    ∑ x, w x * loss x ≤ err + ∑ e, q e * cost e := by
  calc
    _ ≤ ∑ x, w x * (err + ∑ e, edge x e * cost e) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg x)
    _ = err + ∑ x, ∑ e, (w x * edge x e) * cost e := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc]
      rw [← Finset.sum_mul, mass, one_mul]
    _ = err + ∑ e, q e * cost e := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← Finset.sum_mul, margin]

/-- When the wildcard is one third of its coarse cell, each fine guess has
a fixed success multiplier relative to the corresponding raw probability. -/
theorem marked_chart_calibration (a b w : ℝ) (hw : 2*w = a+b) (pos : 0 < a+b) :
    (a+b+w) * (a/(a+b)) = 3*a/2 ∧
    (a+b+w) * (b/(a+b)) = 3*b/2 ∧ a+b+w = 3*w := by
  have tot : a+b+w = (3/2)*(a+b) := by linarith
  constructor
  · rw [tot]
    field_simp [ne_of_gt pos]
  constructor
  · rw [tot]
    field_simp [ne_of_gt pos]
  · linarith

/-- Average log success on uniformly chosen qualifying tuples cannot exceed
the negative logarithm of their count. This allows an average predictive gain. -/
theorem uniform_log_score {X : Type*} (tuples : Finset X) (p : X → ℝ)
    (size : 0 < tuples.card) (pos : ∀ x ∈ tuples, 0 < p x)
    (budget : ∑ x ∈ tuples, p x ≤ 1) :
    ∑ x ∈ tuples, Real.log ((tuples.card : ℝ)*p x) ≤ 0 := by
  have hsize : (0 : ℝ) < tuples.card := by exact_mod_cast size
  calc
    _ ≤ ∑ x ∈ tuples, ((tuples.card : ℝ)*p x - 1) := sum_le_sum fun x hx =>
      Real.log_le_sub_one_of_pos (mul_pos hsize (pos x hx))
    _ = (tuples.card : ℝ) * (∑ x ∈ tuples, p x) - tuples.card := by
      simp [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left budget hsize.le]

theorem one_in_seventy_gain :
    (1076671 : ℝ)/10000000000 < 2*(15/56)*(1/70)^2 := by norm_num

#print axioms SevenCycle.WholeWordRectangles.box_mass
#print axioms SevenCycle.WholeWordRectangles.decoded_row
#print axioms SevenCycle.WholeWordRectangles.continuations_le_one
#print axioms SevenCycle.WholeWordRectangles.four_word_mass
#print axioms SevenCycle.WholeWordRectangles.count_of_average_score
#print axioms SevenCycle.WholeWordRectangles.edge_majorant
#print axioms SevenCycle.WholeWordRectangles.marked_chart_calibration
#print axioms SevenCycle.WholeWordRectangles.uniform_log_score
#print axioms SevenCycle.WholeWordRectangles.one_in_seventy_gain

end
end SevenCycle.WholeWordRectangles
