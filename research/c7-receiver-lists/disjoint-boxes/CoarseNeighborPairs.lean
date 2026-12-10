import Mathlib

/-! Finite counting and pin identities used for coarse patterns of adjacent codewords. -/
namespace SevenCycle.CoarseNeighborPairs

open Finset
noncomputable section

def mass {I J : Type*} (w : I → J → ℝ) (l : Finset I) (r : Finset J) : ℝ :=
  ∑ i ∈ l, ∑ j ∈ r, w i j

/-- The two side budgets bound the loss needed to obtain both minimum degrees
in the same induced bipartite graph. Indicators as weights count distinct neighbors. -/
theorem two_sided_core {I J : Type*} (left : Finset I) (right : Finset J)
    (w : I → J → ℝ) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ l ⊆ left, ∃ r ⊆ right,
      mass w left right - d * left.card - e * right.card ≤ mass w l r ∧
      (∀ i ∈ l, d ≤ ∑ j ∈ r, w i j) ∧
      (∀ j ∈ r, e ≤ ∑ i ∈ l, w i j) := by
  classical
  let score : Finset I × Finset J → ℝ :=
    fun p => mass w p.1 p.2 - d * p.1.card - e * p.2.card
  let choices := left.powerset ×ˢ right.powerset
  have orig : (left, right) ∈ choices := by simp [choices]
  obtain ⟨⟨l, r⟩, mem, best⟩ := exists_max_image choices score ⟨_, orig⟩
  have subs : l ⊆ left ∧ r ⊆ right := by simpa [choices] using mem
  refine ⟨l, subs.1, r, subs.2, ?_, ?_, ?_⟩
  · have keep := best (left, right) orig
    dsimp [score] at keep
    linarith [mul_nonneg hd (show 0 ≤ (l.card : ℝ) by positivity),
      mul_nonneg he (show 0 ≤ (r.card : ℝ) by positivity)]
  · intro i hi
    have sub : l.erase i ⊆ left := (erase_subset i l).trans subs.1
    have mem' : (l.erase i, r) ∈ choices := by simpa [choices] using And.intro sub subs.2
    have keep := best (l.erase i, r) mem'
    have row : mass w (l.erase i) r + (∑ j ∈ r, w i j) = mass w l r :=
      sum_erase_add _ _ hi
    have card : ((l.erase i).card : ℝ) + 1 = (l.card : ℝ) := by
      exact_mod_cast card_erase_add_one hi
    dsimp [score] at keep
    nlinarith only [keep, row, congrArg (fun x : ℝ => d * x) card]
  · intro j hj
    have sub : r.erase j ⊆ right := (erase_subset j r).trans subs.2
    have mem' : (l, r.erase j) ∈ choices := by simpa [choices] using And.intro subs.1 sub
    have keep := best (l, r.erase j) mem'
    have col : mass w l (r.erase j) + (∑ i ∈ l, w i j) = mass w l r := by
      unfold mass
      rw [sum_comm (s := l) (t := r.erase j), sum_comm (s := l) (t := r)]
      exact sum_erase_add _ _ hj
    have card : ((r.erase j).card : ℝ) + 1 = (r.card : ℝ) := by
      exact_mod_cast card_erase_add_one hj
    dsimp [score] at keep
    nlinarith only [keep, col, congrArg (fun x : ℝ => e * x) card]

/-- Coarse conditioning preserves the marked-cell calibration whenever its
weights agree on the two specified letters and the wildcard. -/
theorem marked_mixture {I : Type*} (s : Finset I) (weight a b wildcard : I → ℝ)
    (cal : ∀ i ∈ s, 2 * wildcard i = a i + b i) :
    2 * (∑ i ∈ s, weight i * wildcard i) =
      (∑ i ∈ s, weight i * a i) + ∑ i ∈ s, weight i * b i := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  nlinarith only [congrArg (fun x : ℝ => weight i * x) (cal i hi)]

/-- The optimal pin law has the required margins and recovers the original
two singleton indicators when the unpinned flags are filled independently. -/
theorem reverse_pin_margins :
    let a : ℚ := 5/48
    let q : ℚ := 13/301
    let p00 : ℚ := 142373/165888
    let p01 : ℚ := 6235/165888
    let p11 : ℚ := 11045/165888
    p00 + 2*p01 + p11 = 1 ∧ p01+p11 = a ∧
    a + (1-a)*q = 1/7 ∧ p00*q^2 + 2*p01*q + p11 = 1/14 := by
  norm_num

#print axioms SevenCycle.CoarseNeighborPairs.two_sided_core
#print axioms SevenCycle.CoarseNeighborPairs.marked_mixture
#print axioms SevenCycle.CoarseNeighborPairs.reverse_pin_margins

end
end SevenCycle.CoarseNeighborPairs
