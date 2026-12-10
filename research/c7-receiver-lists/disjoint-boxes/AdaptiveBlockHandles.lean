import OneEdgeRepair

/-! Finite inequalities for covering a seven-cycle code with vector tests. -/
namespace SevenCycle.AdaptiveBlockHandles

open Finset

/-- Summing the covering constraints gives a lower bound for the total
weight. The same statement with score budget one bounds an independent set. -/
theorem weighted_cover_bound {V T : Type*} (words : Finset V) (tests : Finset T)
    (weight : T → ℝ) (score : T → V → ℝ) (D : ℝ)
    (nonneg : ∀ j ∈ tests, 0 ≤ weight j)
    (cover : ∀ x ∈ words, 1 ≤ ∑ j ∈ tests, weight j * score j x)
    (budget : ∀ j ∈ tests, ∑ x ∈ words, score j x ≤ D) :
    (words.card : ℝ) ≤ (∑ j ∈ tests, weight j) * D := by
  classical
  calc
    (words.card : ℝ) = ∑ _x ∈ words, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ words, ∑ j ∈ tests, weight j * score j x := sum_le_sum cover
    _ = ∑ j ∈ tests, weight j * ∑ x ∈ words, score j x := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ tests, weight j * D :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (budget j hj) (nonneg j hj)
    _ = _ := by rw [sum_mul]

/-- In two different pieces of the rotation example, Bessel bounds the
two neighbor overlaps at each root. Their products have row sum at most one. -/
theorem two_block_neighbor_sum (a b c d : ℝ)
    (first : a^2 + b^2 ≤ 1) (second : c^2 + d^2 ≤ 1) :
    a*c + b*d ≤ 1 := by
  nlinarith [sq_nonneg (a-c), sq_nonneg (b-d)]

/-- Any remaining pieces can only reduce the absolute neighbor overlaps. -/
theorem contract_row (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ≤ 1) (hq : q ≤ 1) (row : a+b ≤ 1) :
    a*p + b*q ≤ 1 := by
  calc
    a*p + b*q ≤ a*1 + b*1 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = a+b := by ring
    _ ≤ 1 := row

open scoped Kronecker MatrixOrder

/-- Tensoring positive Gram bounds allows a different upper approximation
in each piece of a word. -/
theorem tensor_gram_mono {I J : Type*} [Fintype I] [Fintype J]
    (a A : Matrix I I ℝ) (b B : Matrix J J ℝ)
    (ha : a.PosSemidef) (hB : B.PosSemidef) (left : a ≤ A) (right : b ≤ B) :
    a ⊗ₖ b ≤ A ⊗ₖ B := by
  apply le_trans (OneEdgeRepair.positive_tensor_branch a b B ha right)
  have h : A ⊗ₖ B - a ⊗ₖ B = (A-a) ⊗ₖ B := by
    ext i j
    exact (sub_mul _ _ _).symm
  rw [Matrix.le_iff, h]
  exact (Matrix.le_iff.mp left).kronecker hB

/-- Half the weight of each ordinary edge covers every rotation exactly once. -/
theorem rotation_edge_cover (i : ZMod 7) :
    (∑ e : ZMod 7, if i = e ∨ i = e+1 then (1/2 : ℚ) else 0) = 1 := by
  have sep : i-1 ≠ i := by
    intro h
    have h' : i+0 = i+1 := (add_zero i).trans (sub_eq_iff_eq_add.mp h)
    have hz : (0 : ZMod 7) = 1 := add_left_cancel h'
    exact (by decide : (0 : ZMod 7) ≠ 1) hz
  have split (e : ZMod 7) :
      (if i = e ∨ i = e+1 then (1/2 : ℚ) else 0) =
      (if i = e then (1/2 : ℚ) else 0) + (if i-1 = e then (1/2 : ℚ) else 0) := by
    have heq : i = e+1 ↔ i-1 = e := sub_eq_iff_eq_add.symm
    simp only [heq]
    by_cases he : i = e
    · subst e
      simp [sep]
    · simp [he]
  simp_rw [split]
  norm_num [sum_add_distrib]

#print axioms SevenCycle.AdaptiveBlockHandles.weighted_cover_bound
#print axioms SevenCycle.AdaptiveBlockHandles.two_block_neighbor_sum
#print axioms SevenCycle.AdaptiveBlockHandles.contract_row
#print axioms SevenCycle.AdaptiveBlockHandles.tensor_gram_mono
#print axioms SevenCycle.AdaptiveBlockHandles.rotation_edge_cover

end SevenCycle.AdaptiveBlockHandles
