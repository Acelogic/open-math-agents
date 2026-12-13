import PhaseRegions

/-!
Exact regional label costs for blocks of 53k input and 33k check
coordinates. A single common deletion meets all three targets.
-/
namespace SevenCycle.PhaseBudget
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseGrid
  SevenCycle.PhaseMatching SevenCycle.PhaseRegions
noncomputable section
variable {I : Type} [Fintype I]

def base : ℚ := 7^53 * 2^86 * (20/21)

theorem scaled {D q : ℚ} {a b t k : ℕ} (hD : 0 ≤ D) (hq : 0 < q) (hq' : q ≤ 1)
    (bpos : b ≠ 0) (cost : D^b ≤ base^b * q^a) (h : b*t ≤ a*k) :
    D^k ≤ base^k * q^t := by
  have hp : 0 < base := by unfold base; positivity
  apply (pow_le_pow_iff_left₀ (pow_nonneg hD k) (by positivity) bpos).mp
  rw [mul_pow,← pow_mul D,mul_comm k b,pow_mul D,←pow_mul base,mul_comm k b,
    pow_mul base,←pow_mul q,mul_comm t b]
  have u := pow_le_pow_left₀ (pow_nonneg hD b) cost k
  rw [mul_pow,← pow_mul q] at u
  exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq' h) (by positivity))

theorem bound {k a b m d t : ℕ} {R : Finset I} (r : R.card = m*k)
    (rest : Fintype.card I - R.card = d*k) {q : ℚ} (hq : 0 < q) (hq' : q ≤ 1)
    (bpos : b ≠ 0) (price : ((6+q)^m * 7^d)^b ≤ base^b * q^a) (h : b*t ≤ a*k) :
    ((region R t).card : ℚ) ≤ base^k := by
  have e := regional_cost R t q hq hq'
  rw [rest,r,pow_mul,pow_mul _ d,← mul_pow] at e
  exact le_of_mul_le_mul_right (e.trans (scaled (by positivity) hq hq' bpos price h))
    (by positivity : 0 < q^t)

set_option maxRecDepth 3000 in
theorem data (R : Finset I) {k : ℕ} (n : Fintype.card I = 86*k) (r : R.card = 53*k) :
    ((region R (7*k/6)).card : ℚ) ≤ base^k := by
  apply bound (a:=7) (b:=6) (d:=33) (q:=2/15) r (by omega) (by norm_num) (by norm_num)
    (by decide) _ (by omega)
  norm_num [base]

set_option maxRecDepth 3000 in
theorem checks (R : Finset I) {k : ℕ} (n : Fintype.card I = 86*k) (r : R.card = 33*k) :
    ((region R (k/12)).card : ℚ) ≤ base^k := by
  apply bound (a:=1) (b:=12) (d:=53) (q:=1/66) r (by omega) (by norm_num) (by norm_num)
    (by decide) _ (by omega)
  norm_num [base]

set_option maxRecDepth 3000 in
theorem whole (I : Type) [Fintype I] {k : ℕ} (n : Fintype.card I = 86*k) :
    ((region (univ : Finset I) (11*k/3)).card : ℚ) ≤ base^k := by
  apply bound (a:=11) (b:=3) (d:=0) (q:=4/15) (card_univ.trans n)
    (by simp) (by norm_num) (by norm_num) (by decide) _ (by omega)
  norm_num [base]

end

end SevenCycle.PhaseBudget

#print axioms SevenCycle.PhaseBudget.scaled
#print axioms SevenCycle.PhaseBudget.bound
#print axioms SevenCycle.PhaseBudget.data
#print axioms SevenCycle.PhaseBudget.checks
#print axioms SevenCycle.PhaseBudget.whole
