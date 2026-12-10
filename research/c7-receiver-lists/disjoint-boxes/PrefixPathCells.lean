import RotationPackets

/-! Finite estimates and the local seven-cycle graphs for shared prefix observations. -/
namespace SevenCycle.PrefixPathCells

open Finset

/-- A common path output on the prefix forces path separation in the suffix. -/
theorem cell_separation {A B : Type*} (F : Set (A × B)) (cell : Set A)
    (p : A → A → Prop) (q : B → B → Prop)
    (compatible : ∀ a ∈ cell, ∀ b ∈ cell, p a b)
    (separates : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → p x.1 y.1 → ¬q x.2 y.2)
    (x y : A × B) (hx : x ∈ F) (hy : y ∈ F) (hc : x.1 ∈ cell) (hd : y.1 ∈ cell)
    (different : x ≠ y) : ¬q x.2 y.2 :=
  separates x hx y hy different (compatible _ hc _ hd)

/-- Averaging the number of compatible codewords can be done one word at a time. -/
theorem cell_incidence {Z W : Type*} (obs : Finset Z) (words : Finset W)
    (prob : Z → ℝ) (meets : Z → W → ℝ) (hit : ℝ)
    (uniform : ∀ x ∈ words, ∑ z ∈ obs, prob z * meets z x = hit) :
    ∑ z ∈ obs, prob z * (∑ x ∈ words, meets z x) = words.card * hit := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ words, hit := sum_congr rfl uniform
    _ = _ := by simp

/-- Each next checksum symbol has a nonnegative weight. A uniform scalar
bound on all its remaining continuations can be multiplied into the bin bound. -/
theorem weighted_continuations {I : Type*} (choices : Finset I) (w tail : I → ℝ)
    (bin rest : ℝ) (positive : ∀ i ∈ choices, 0 ≤ w i)
    (tail_bound : ∀ i ∈ choices, tail i ≤ rest) (rest_nonneg : 0 ≤ rest)
    (bin_bound : ∑ i ∈ choices, w i ≤ bin) :
    ∑ i ∈ choices, w i * tail i ≤ bin * rest := by
  calc
    _ ≤ ∑ i ∈ choices, w i * rest :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (tail_bound i hi) (positive i hi)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right bin_bound rest_nonneg

/-- Charging a prediction to a random incident edge box costs at most one
unit of probability in an ordinary-independent class. -/
theorem prediction_charge {I : Type*} (success : Finset I) (energy prob : I → ℝ)
    (cost : ℝ) (hn : 0 ≤ cost) (bound : ∀ i ∈ success, energy i ≤ cost * prob i)
    (disjoint : ∑ i ∈ success, prob i ≤ 1) : ∑ i ∈ success, energy i ≤ cost := by
  calc
    _ ≤ ∑ i ∈ success, cost * prob i := sum_le_sum bound
    _ = cost * (∑ i ∈ success, prob i) := (mul_sum ..).symm
    _ ≤ cost * 1 := mul_le_mul_of_nonneg_left disjoint hn
    _ = _ := mul_one _

/-- A few rich classes and many classes with small lists bound the row sum. -/
theorem classified_row {I : Type*} [DecidableEq I] (labels rich : Finset I)
    (inside : rich ⊆ labels) (mass : I → ℝ) (big small : ℝ)
    (hr : ∀ i ∈ rich, mass i ≤ big) (hs : ∀ i ∈ labels \ rich, mass i ≤ small) :
    ∑ i ∈ labels, mass i ≤ rich.card * big + (labels \ rich).card * small := by
  have part := sum_sdiff (f := mass) inside
  have first := sum_le_sum hr
  have second := sum_le_sum hs
  simp only [sum_const, nsmul_eq_mul] at first second
  linarith

/-- Combine a hereditary energy lower bound with all contributions to a poor row. -/
theorem exceptional_size (size handle offType guessed few rich : ℝ) (positive : 0 < size)
    (lower : size^2 ≤ handle * (size * (offType + guessed + few + rich))) :
    size ≤ handle * (offType + guessed + few + rich) := by
  apply (mul_le_mul_iff_right₀ positive).mp
  nlinarith only [lower]

abbrev moved (x : Fin 7) (s : Fin 3) : Fin 7 :=
  if s = 0 then x else if s = 1 then x+1 else x-1

abbrev cycleNear (x y : Fin 7) : Prop := x = y ∨ x+1 = y ∨ y+1 = x

abbrev cutNear (e x y : Fin 7) : Prop :=
  cycleNear x y ∧ ¬((x = e ∧ y = e+1) ∨ (y = e ∧ x = e+1))

abbrev opposed (s t : Fin 3) : Prop := (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 1)

/-- At a center away from both cut endpoints, precisely opposite signs separate. -/
theorem interior_moves : ∀ (e x : Fin 7) (s t : Fin 3), x ≠ e → x ≠ e+1 →
    (cutNear e (moved x s) (moved x t) ↔ ¬opposed s t) := by decide

/-- At the two cut endpoints the isolated sign is respectively forward or backward. -/
theorem endpoint_moves : ∀ (e : Fin 7) (s t : Fin 3),
    (cutNear e (moved e s) (moved e t) ↔ (s = 1 ↔ t = 1)) ∧
    (cutNear e (moved (e+1) s) (moved (e+1) t) ↔ (s = 2 ↔ t = 2)) := by decide

/-- For the ordinary cycle the two opposite signs alone separate in the star. -/
theorem ordinary_moves : ∀ (x : Fin 7) (s t : Fin 3),
    (cycleNear (moved x s) (moved x t) ↔ ¬opposed s t) := by decide

/-- If two nonconfusable letters share a neighbor, that neighbor is unique.
Thus only one side of a complete cross-confusion rectangle can separate here. -/
theorem unique_cross_center : ∀ (a b x y : Fin 7), ¬cycleNear a b →
    cycleNear a x → cycleNear b x → cycleNear a y → cycleNear b y → x = y := by decide

/-- The two independent edge-box distributions on the active coordinates
of a complete rectangle give a product Kraft bound. -/
theorem rectangle_kraft {I J : Type*} (left : Finset I) (right : Finset J)
    (p : I → ℝ) (q : J → ℝ) (nonneg : ∀ j ∈ right, 0 ≤ q j)
    (hp : ∑ i ∈ left, p i ≤ 1) (hq : ∑ j ∈ right, q j ≤ 1) :
    ∑ i ∈ left, ∑ j ∈ right, p i * q j ≤ 1 := by
  simp_rw [← mul_sum]
  rw [← sum_mul]
  calc
    _ ≤ 1 * (∑ j ∈ right, q j) := mul_le_mul_of_nonneg_right hp (sum_nonneg nonneg)
    _ ≤ _ := by simpa using hq

#print axioms SevenCycle.PrefixPathCells.cell_separation
#print axioms SevenCycle.PrefixPathCells.cell_incidence
#print axioms SevenCycle.PrefixPathCells.weighted_continuations
#print axioms SevenCycle.PrefixPathCells.prediction_charge
#print axioms SevenCycle.PrefixPathCells.classified_row
#print axioms SevenCycle.PrefixPathCells.exceptional_size
#print axioms SevenCycle.PrefixPathCells.interior_moves
#print axioms SevenCycle.PrefixPathCells.endpoint_moves
#print axioms SevenCycle.PrefixPathCells.ordinary_moves
#print axioms SevenCycle.PrefixPathCells.unique_cross_center
#print axioms SevenCycle.PrefixPathCells.rectangle_kraft

end SevenCycle.PrefixPathCells
