import Mathlib

/-! Finite arithmetic and averaging for simultaneous saturated roots in C₇ codes. -/
namespace SevenCycle.SaturatedRoots

open Finset
noncomputable section

/-- Fixing three sites in every twenty-eight to letter six leaves uniform root margins. -/
theorem root_margins :
    (25:ℚ)/28 * (4/25) = 1/7 ∧ (3:ℚ)/28 + 25/28*(1/25) = 1/7 ∧
      (6:ℚ)*(4/25)+1/25 = 1 := by norm_num

/-- Candidate-role choices may be sampled independently before counting all roots. -/
theorem independent_choices {I A : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset A) (hits : I → A → ℝ) :
    (∑ s ∈ Fintype.piFinset choices, ∏ i, hits i (s i)) =
        ∏ i, ∑ a ∈ choices i, hits i a :=
  (Finset.prod_univ_sum choices hits).symm

/-- Lower bounds for each root in the same finite experiment produce one common choice
whose total across roots is at least their target times their number. -/
theorem simultaneous_choice {A V : Type*} (choices : Finset A) (roots : Finset V)
    (nonempty : choices.Nonempty) (hits : A → V → ℝ) (target : ℝ)
    (each : ∀ v ∈ roots, (choices.card : ℝ)*target ≤ ∑ a ∈ choices, hits a v) :
    ∃ a ∈ choices, (roots.card : ℝ)*target ≤ ∑ v ∈ roots, hits a v := by
  by_contra! bad
  have small : (∑ a ∈ choices, ∑ v ∈ roots, hits a v) <
      ∑ _a ∈ choices, (roots.card : ℝ)*target := sum_lt_sum_of_nonempty nonempty bad
  have large := sum_le_sum each
  rw [sum_comm] at small
  have h₁ : (roots.card : ℝ)*((choices.card : ℝ)*target) ≤
      ∑ v ∈ roots, ∑ a ∈ choices, hits a v := by simpa using large
  have h₂ : (∑ v ∈ roots, ∑ a ∈ choices, hits a v) <
      (choices.card : ℝ)*((roots.card : ℝ)*target) := by simpa using small
  linarith only [h₁, h₂, mul_left_comm (roots.card : ℝ) (choices.card : ℝ) target]

/-- An aggregate close to saturation forces many roots in the high-degree class. -/
theorem numerous_roots {V : Type*} [DecidableEq V] (roots rich : Finset V)
    (degree : V → ℝ) (target cutoff cap : ℝ) (included : rich ⊆ roots)
    (aggregate : (roots.card : ℝ)*target ≤ ∑ v ∈ roots, degree v)
    (small : ∀ v ∈ roots \ rich, degree v ≤ cutoff)
    (large : ∀ v ∈ rich, degree v ≤ cap) :
    (roots.card : ℝ)*(target-cutoff) ≤ (rich.card : ℝ)*(cap-cutoff) := by
  have low : ∑ v ∈ roots \ rich, degree v ≤ ((roots \ rich).card : ℝ)*cutoff := by
    simpa using sum_le_sum small
  have high : ∑ v ∈ rich, degree v ≤ (rich.card : ℝ)*cap := by
    simpa using sum_le_sum large
  have card : ((roots \ rich).card : ℝ)+(rich.card : ℝ) = roots.card := by
    exact_mod_cast card_sdiff_add_card_eq_card included
  rw [← sum_sdiff included] at aggregate
  nlinarith only [aggregate, low, high, congrArg (fun x : ℝ => x*cutoff) card]

/-- Double counting all compatible schedules gives their total occupancy. -/
theorem schedule_incidence {V S : Type*} (roots : Finset V) (schedules : Finset S)
    (compatible : V → S → ℕ) (perRoot : ℕ)
    (regular : ∀ v ∈ roots, ∑ s ∈ schedules, compatible v s = perRoot) :
    (∑ s ∈ schedules, ∑ v ∈ roots, compatible v s) = roots.card*perRoot := by
  rw [sum_comm]
  calc
    _ = ∑ _v ∈ roots, perRoot := sum_congr rfl regular
    _ = _ := by simp

/-- The lower endpoint for the candidate certificate exceeds the upper endpoint for B. -/
theorem candidate_margin : (33176299 : ℚ)/10000000 < 33176345/10000000 := by norm_num

#print axioms SevenCycle.SaturatedRoots.root_margins
#print axioms SevenCycle.SaturatedRoots.independent_choices
#print axioms SevenCycle.SaturatedRoots.simultaneous_choice
#print axioms SevenCycle.SaturatedRoots.numerous_roots
#print axioms SevenCycle.SaturatedRoots.schedule_incidence
#print axioms SevenCycle.SaturatedRoots.candidate_margin

end
end SevenCycle.SaturatedRoots
