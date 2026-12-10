import Mathlib

/-! Finite affinity inequalities for the overlap lists of roots in seven-cycle codes. -/
namespace SevenCycle.SymmetricRootOverlap

open Finset
open scoped NNReal
noncomputable section

/-- Observing a common channel can only increase the affinity of two laws. -/
theorem channel_affinity {E O : Type*} (edges : Finset E) (outputs : Finset O)
    (p q : E → ℝ≥0) (channel : E → O → ℝ≥0)
    (row : ∀ e ∈ edges, ∑ o ∈ outputs, channel e o = 1) :
    (∑ e ∈ edges, NNReal.sqrt (p e)*NNReal.sqrt (q e)) ≤
      ∑ o ∈ outputs, NNReal.sqrt (∑ e ∈ edges, p e*channel e o) *
        NNReal.sqrt (∑ e ∈ edges, q e*channel e o) := by
  calc
    _ = ∑ e ∈ edges, (NNReal.sqrt (p e)*NNReal.sqrt (q e))*(∑ o ∈ outputs, channel e o) := by
      apply sum_congr rfl
      intro e he
      rw [row e he, mul_one]
    _ = ∑ o ∈ outputs, ∑ e ∈ edges,
        NNReal.sqrt (p e*channel e o) * NNReal.sqrt (q e*channel e o) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro e _
      rw [NNReal.sqrt_mul, NNReal.sqrt_mul]
      have hs := NNReal.mul_self_sqrt (channel e o)
      calc
        _ = (NNReal.sqrt (p e)*NNReal.sqrt (q e)) *
              (NNReal.sqrt (channel e o)*NNReal.sqrt (channel e o)) := by rw [hs]
        _ = _ := by ring
    _ ≤ _ := sum_le_sum fun o _ => NNReal.sum_sqrt_mul_sqrt_le _ _ _

/-- Each disjoint common box on which the densities agree contributes its whole mass
to the affinity, including boxes that allow either fine bit. -/
theorem common_box_affinity {V O : Type*} [DecidableEq O] [Fintype O]
    (common : Finset V) (box : V → Finset O) (p q : O → ℝ≥0) (u : ℝ≥0)
    (disjoint : (common : Set V).PairwiseDisjoint box)
    (mass : ∀ v ∈ common, ∑ o ∈ box v, p o = u)
    (agree : ∀ v ∈ common, ∀ o ∈ box v, p o = q o) :
    (common.card : ℝ≥0)*u ≤ ∑ o, NNReal.sqrt (p o)*NNReal.sqrt (q o) := by
  calc
    _ = ∑ _v ∈ common, u := by simp
    _ = ∑ v ∈ common, ∑ o ∈ box v, NNReal.sqrt (p o)*NNReal.sqrt (q o) := by
      apply sum_congr rfl
      intro v hv
      rw [← mass v hv]
      apply sum_congr rfl
      intro o ho
      rw [← agree v hv o ho, NNReal.mul_self_sqrt]
    _ = ∑ o ∈ common.biUnion box, NNReal.sqrt (p o)*NNReal.sqrt (q o) := (sum_biUnion disjoint).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le)

/-- The affinity sum on a product output space separates into coordinate affinities. -/
theorem product_affinity {I O : Type*} [Fintype I] [DecidableEq I]
    (allowed : I → Finset O) (p q : I → O → ℝ≥0) :
    (∑ w ∈ Fintype.piFinset allowed, ∏ i, NNReal.sqrt (p i (w i))*NNReal.sqrt (q i (w i))) =
      ∏ i, ∑ o ∈ allowed i, NNReal.sqrt (p i o)*NNReal.sqrt (q i o) :=
  (Finset.prod_univ_sum allowed (fun i o => NNReal.sqrt (p i o)*NNReal.sqrt (q i o))).symm

/-- Summing squared numbers of roots per list element forces a total overlap. -/
theorem necessary_total {H : Type*} (candidates : Finset H) (roots : H → ℝ)
    (cap total : ℝ) (bound : ∑ h ∈ candidates, roots h^2 ≤ cap*total) :
    (∑ h ∈ candidates, roots h)^2 ≤ (candidates.card : ℝ)*(cap*total) :=
  le_trans sq_sum_le_card_mul_sum_sq (mul_le_mul_of_nonneg_left bound (by positivity))

#print axioms SevenCycle.SymmetricRootOverlap.channel_affinity
#print axioms SevenCycle.SymmetricRootOverlap.common_box_affinity
#print axioms SevenCycle.SymmetricRootOverlap.product_affinity
#print axioms SevenCycle.SymmetricRootOverlap.necessary_total

end
end SevenCycle.SymmetricRootOverlap
