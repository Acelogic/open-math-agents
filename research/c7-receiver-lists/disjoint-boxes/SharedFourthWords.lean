import Mathlib

/-! Finite overlap and multiplicity inequalities for the shared fourth word in C₇. -/
namespace SevenCycle.SharedFourthWords

open Finset
noncomputable section

/-- The weighted common-neighbor count is the sum of squared degrees on the word side. -/
theorem overlap_square {H V : Type*} (histories : Finset H) (words : Finset V)
    (edge : H → V → ℝ) :
    (∑ h ∈ histories, ∑ k ∈ histories, ∑ v ∈ words, edge h v * edge k v) =
      ∑ v ∈ words, (∑ h ∈ histories, edge h v) ^ 2 := by
  calc
    _ = ∑ h ∈ histories, ∑ v ∈ words, ∑ k ∈ histories, edge h v * edge k v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ v ∈ words, ∑ h ∈ histories, ∑ k ∈ histories, edge h v * edge k v := sum_comm
    _ = _ := by simp_rw [← mul_sum, ← sum_mul, sq]

/-- Cauchy's inequality forces multiplicity even after a bounded number of collisions
between roles is discarded. -/
theorem distinct_fork_lower {V : Type*} (words : Finset V) (degree : V → ℝ)
    (forks collisions : ℝ) (decompose : ∑ v ∈ words, degree v ^ 2 ≤ forks + collisions) :
    (∑ v ∈ words, degree v)^2 ≤ (words.card : ℝ) * (forks + collisions) :=
  le_trans sq_sum_le_card_mul_sum_sq (mul_le_mul_of_nonneg_left decompose (by positivity))

/-- Any pointwise ceiling for the number of seventh words is also a ceiling on their sum. -/
theorem pool_ceiling {H : Type*} (pairs : Finset H) (degree : H → ℝ) (cap : ℝ)
    (bounded : ∀ x ∈ pairs, degree x ≤ cap) :
    ∑ x ∈ pairs, degree x ≤ (pairs.card : ℝ) * cap := by
  simpa using (sum_le_sum bounded)

/-- Truncating each multiplicity at a threshold gives a lower estimate on the number of
rich pairs whenever the observed total exceeds the small-pair contribution. -/
theorem rich_pairs {H : Type*} [DecidableEq H] (pairs rich : Finset H) (degree : H → ℝ)
    (cut cap : ℝ) (hcut : 0 ≤ cut) (included : rich ⊆ pairs)
    (small : ∀ x ∈ pairs \ rich, degree x ≤ cut) (large : ∀ x ∈ rich, degree x ≤ cap) :
    ∑ x ∈ pairs, degree x ≤ (pairs.card : ℝ)*cut + (rich.card : ℝ)*cap := by
  rw [← sum_sdiff included]
  have card_le : ((pairs \ rich).card : ℝ) ≤ pairs.card := by
    exact_mod_cast card_le_card (sdiff_subset : pairs \ rich ⊆ pairs)
  exact add_le_add ((pool_ceiling _ _ _ small).trans (mul_le_mul_of_nonneg_right card_le hcut))
    (pool_ceiling _ _ _ large)

/-- Two masks that each capture many sites from the same small set must intersect. -/
theorem shared_mask {I : Type*} [DecidableEq I] (a b s t z : Finset I)
    (az : a ⊆ z) (bz : b ⊆ z) (hs : a ⊆ s) (ht : b ⊆ t) :
    a.card + b.card ≤ z.card + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset az bz)) (card_le_card (inter_subset_inter hs ht))

/-- With x and y square roots of probabilities, the squared coordinate gap of their
probabilities is at most four times the squared gap of their roots. -/
theorem probability_root_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    (x^2-y^2)^2 ≤ 4*(x-y)^2 := by
  have lower : 0 ≤ 2-(x+y) := by linarith
  have upper : 0 ≤ 2+(x+y) := by linarith
  have hsum : (x+y)^2 ≤ 4 := by nlinarith [mul_nonneg lower upper]
  calc
    _ = (x+y)^2 * (x-y)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- Uniform quadratic separation of two signatures gives a loss in their affinity. -/
theorem signature_affinity {I : Type*} (s : Finset I) (x y : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (mass_x : ∑ i ∈ s, x i ^ 2 = 1) (mass_y : ∑ i ∈ s, y i ^ 2 = 1) :
    ∑ i ∈ s, (x i ^ 2-y i ^ 2)^2 ≤ 8*(1 - ∑ i ∈ s, x i*y i) := by
  have h : ∑ i ∈ s, (x i-y i)^2 = 2-2*∑ i ∈ s, x i*y i := by
    calc
      _ = ∑ i ∈ s, (x i^2+y i^2-2*(x i*y i)) := sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, mass_x, mass_y]; ring
  calc
    _ ≤ ∑ i ∈ s, 4*(x i-y i)^2 := sum_le_sum fun i hi =>
      probability_root_gap _ _ (hx i hi).1 (hy i hi).1 (hx i hi).2 (hy i hi).2
    _ = _ := by rw [← mul_sum, h]; ring

/-- Updating the distribution of a hidden cycle edge preserves the chart identity. -/
theorem calibrated_mixture {E : Type*} (edges : Finset E) (weight a b w : E → ℝ)
    (each : ∀ e ∈ edges, 2*w e = a e+b e) :
    2*(∑ e ∈ edges, weight e*w e) =
      (∑ e ∈ edges, weight e*a e) + ∑ e ∈ edges, weight e*b e := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  calc
    2*(weight e*w e) = weight e*(2*w e) := by ring
    _ = _ := by rw [each e he, mul_add]

/-- A common bound on one shared word's degree controls every rooted moment. -/
theorem rooted_moments {V : Type*} (words : Finset V) (degree : V → ℝ) (bound : ℝ)
    (nonneg : ∀ v ∈ words, 0 ≤ degree v) (upper : ∀ v ∈ words, degree v ≤ bound) (r : ℕ) :
    ∑ v ∈ words, degree v ^ r ≤ (words.card : ℝ)*bound^r :=
  pool_ceiling _ _ _ fun v hv => pow_le_pow_left₀ (nonneg v hv) (upper v hv) r

/-- A global count with strictly smaller exponential base contradicts the necessary
high-rate fork bound and gives the target strict gap. -/
theorem strict_gap_of_fork_cut (c B theta R f : ℝ) (Blt : B < theta)
    (forced : B ≤ c → R^2/B ≤ f) (cut : f < R^2/B) : c < theta := by
  exact lt_trans (lt_of_not_ge fun hc => (not_le_of_gt cut) (forced hc)) Blt

#print axioms SevenCycle.SharedFourthWords.overlap_square
#print axioms SevenCycle.SharedFourthWords.distinct_fork_lower
#print axioms SevenCycle.SharedFourthWords.pool_ceiling
#print axioms SevenCycle.SharedFourthWords.rich_pairs
#print axioms SevenCycle.SharedFourthWords.shared_mask
#print axioms SevenCycle.SharedFourthWords.probability_root_gap
#print axioms SevenCycle.SharedFourthWords.signature_affinity
#print axioms SevenCycle.SharedFourthWords.calibrated_mixture
#print axioms SevenCycle.SharedFourthWords.rooted_moments
#print axioms SevenCycle.SharedFourthWords.strict_gap_of_fork_cut

end
end SevenCycle.SharedFourthWords
