import Mathlib

namespace SevenCycle.DisjunctiveRank

/-- The only translated scalar fitting cost in (98/9, 11.01) on at most 49 words. -/
theorem only_scalar_parameters {r u : ℕ} (size : u ≤ 49)
    (above : 2 * u < 9 * r) (below : 4900 * r < 1101 * u) :
    r = 11 ∧ u = 49 := by
  have step : 9 * r ≤ 2 * u + 1 := by omega
  omega

/-- There is no scalar fitting cost strictly between 11 and 11.01 on this board. -/
theorem no_scalar_above_eleven {r u : ℕ} (size : u ≤ 49)
    (above : 11 * u < 49 * r) (below : 4900 * r < 1101 * u) : False := by
  omega

/-- Translating the 53-site product code gives this upper bound on the source cost. -/
def sourceCover : ℚ := 7^53 / (367^10 * 3^3)

/-- Fractional Haemers cost of the 33-site check graph. -/
def checkCost : ℚ := (7/2)^33

/-- The direct fractional Haemers homomorphism comparison passes at every positive scale. -/
theorem systematic_margin {t : ℕ} (positive : 0 < t) {source target : ℚ}
    (cover : source ≤ sourceCover^t) (checks : checkCost^t ≤ target) :
    (87/50 : ℚ)^t * source < target := by
  have base : (87/50 : ℚ) * sourceCover < checkCost := by
    norm_num [sourceCover, checkCost]
  calc
    (87/50 : ℚ)^t * source ≤ (87/50 : ℚ)^t * sourceCover^t :=
      mul_le_mul_of_nonneg_left cover (by positivity)
    _ = ((87/50 : ℚ) * sourceCover)^t := (mul_pow _ _ _).symm
    _ < checkCost^t := pow_lt_pow_left₀ base (by norm_num [sourceCover]) positive.ne'
    _ ≤ target := checks

end SevenCycle.DisjunctiveRank

#print axioms SevenCycle.DisjunctiveRank.only_scalar_parameters
#print axioms SevenCycle.DisjunctiveRank.no_scalar_above_eleven
#print axioms SevenCycle.DisjunctiveRank.systematic_margin
