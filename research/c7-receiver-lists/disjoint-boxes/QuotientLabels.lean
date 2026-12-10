import SummaryBudget

namespace SevenCycle.QuotientLabels
open Finset SevenCycle.ReceiverLists SevenCycle.SummaryBudget
open SevenCycleFourier (theta theta_pos)
open SevenCycle.SeparatorColours (theta_window)

/-- If h blocks retain 41 choices and the others retain 42, the capacity
bound forces more than 17 percent of the 10t blocks into the first class. -/
theorem exceptional_count {t h : ℕ} (positive : 0<t) (within : h ≤ 10*t)
    (cap : (343:ℝ)^t * 42^(10*t-h) * 41^h ≤ theta^(36*t)) : 17*t < 10*h := by
  have threshold : theta^360 < (343:ℝ)^10 * 42^83 * 41^17 :=
    (pow_le_pow_left₀ theta_pos.le theta_window.2.le 360).trans_lt (by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      exact_mod_cast (show (33176673:ℕ)^360 < 343^10 * 42^83 * 41^17 * 10000000^360
        by decide +kernel))
  have upper := Real.log_le_log (by positivity) cap
  have lower := Real.log_lt_log (pow_pos theta_pos 360) threshold
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at upper lower
  simp only [Real.log_pow, Nat.cast_sub within, Nat.cast_mul, Nat.cast_ofNat] at upper lower
  have difference := Real.log_lt_log (by norm_num : (0:ℝ)<41) (by norm_num : (41:ℝ)<42)
  have pos : 0<(t:ℝ) := by exact_mod_cast positive
  by_contra! bad
  have bad' : 10*(h:ℝ) ≤ 17*t := by exact_mod_cast bad
  nlinarith only [upper,mul_lt_mul_of_pos_right lower pos,
    mul_nonneg (sub_nonneg.mpr bad') (sub_nonneg.mpr difference.le)]

abbrev Selected (t h : ℕ) := (Fin h → Fin 41) × (Fin (10*t-h) → Fin 42)

/-- The counting theorem applies to any retained label combinations with
near raw representatives, whatever function the final decoder computes. -/
theorem record_obstruction {A : Type*} {t h : ℕ} (positive : 0<t) (within : h ≤ 10*t)
    (rawNear : A → A → Prop) (summary : A → Records (Selected t h) 1 (3*t))
    (out : Records (Selected t h) 1 (3*t) → Word (33*t))
    (works : ∀ x y, rawNear x y → wn (out (summary x)) (out (summary y)) → x=y)
    (witness : ∀ a b : Records (Selected t h) 1 (3*t), wn a.2 b.2 →
      ∃ x y, summary x=a ∧ summary y=b ∧ rawNear x y) : 17*t < 10*h := by
  have upper := records_bound rawNear summary out works witness
  have C : Fintype.card (Selected t h) = 41^h * 42^(10*t-h) := by simp [Selected]
  rw [C, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    pow_mul, show (7:ℝ)^3=343 by norm_num, show 3*t+33*t=36*t by omega] at upper
  exact exceptional_count positive within (by linarith only [upper])

/-- A total deficit of at most 49 among 37 or more isolated labels forces
at least thirteen individual fibers to have 391 or more words. -/
theorem thirteen_fibers {I : Type*} [Fintype I] (size : I → ℕ) (many : 37 ≤ Fintype.card I)
    (deficit : ∑ i, (392-size i) ≤ 49) : 13 ≤ (univ.filter (fun i => 391 ≤ size i)).card := by
  classical
  let B := univ.filter (fun i => ¬391 ≤ size i)
  have cost : B.card * 2 ≤ ∑ i, (392-size i) := calc
    _ = ∑ _i ∈ B, 2 := by simp
    _ ≤ ∑ i ∈ B, (392-size i) := sum_le_sum fun i hi => by
      have low := (mem_filter.mp (show i ∈ univ.filter (fun j => ¬391 ≤ size j) from hi)).2
      omega
    _ ≤ _ := sum_le_sum_of_subset (subset_univ B)
  have split := card_filter_add_card_filter_not (s:=(univ : Finset I)) (fun i => 391 ≤ size i)
  change (univ.filter (fun i => 391 ≤ size i)).card + B.card = _ at split
  rw [card_univ] at split
  omega

/-- Once every fixed five-input summary has complementary theta at least
418429/10000, the original raw and check dimensions limit how often it can occur. -/
theorem fixed_summary_budget {t q d : ℕ} (positive : 0<t) (length : d+5*q=53*t)
    (cap : (418429/10000:ℝ)^q * (7/theta)^d ≤ theta^(33*t)) : 6*q < 29*t := by
  let S : ℝ := 418429/10000
  have sp : 0<S := by norm_num [S]
  have base : (7:ℝ)^5 < S*theta^5 :=
    (by norm_num [S] : (7:ℝ)^5 < S*(3317667/1000000:ℝ)^5).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) theta_window.1.le _) sp.le)
  have cross : theta^371 < S^29 * 7^173 :=
    (pow_le_pow_left₀ theta_pos.le theta_window.2.le 371).trans_lt (by
      change (33176673/10000000:ℝ)^371 < (418429/10000:ℝ)^29 * 7^173
      rw [div_pow,div_pow,div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show (33176673:ℕ)^371 * 10000^29 < 418429^29 * 7^173 * 10000000^371
        by decide +kernel))
  change S^q * (7/theta)^d ≤ theta^(33*t) at cap
  have ratio_pos : 0 < 7/theta := div_pos (by norm_num) theta_pos
  have bounds := Real.log_le_log (mul_pos (pow_pos sp _) (pow_pos ratio_pos _)) cap
  have gb := Real.log_lt_log (by positivity) base
  have cb := Real.log_lt_log (pow_pos theta_pos _) cross
  rw [Real.log_mul (pow_pos sp _).ne' (pow_pos ratio_pos _).ne'] at bounds
  rw [Real.log_mul sp.ne' (pow_pos theta_pos _).ne'] at gb
  rw [Real.log_mul (by positivity) (by positivity)] at cb
  simp only [Real.log_pow,Real.log_div (by norm_num : (7:ℝ)≠0) theta_pos.ne',
    Nat.cast_mul,Nat.cast_ofNat] at bounds gb cb
  have dims : (d:ℝ)+5*q=53*t := by exact_mod_cast length
  have compare : (q:ℝ)*(Real.log S + 5*Real.log theta - 5*Real.log 7) ≤
      t*(86*Real.log theta - 53*Real.log 7) := by
    nlinarith only [bounds,congrArg (fun x : ℝ => x*Real.log theta) dims,
      congrArg (fun x : ℝ => x*Real.log 7) dims]
  have gain : 0 < Real.log S + 5*Real.log theta - 5*Real.log 7 := by linarith only [gb]
  have gap : 6*(86*Real.log theta - 53*Real.log 7) <
      29*(Real.log S + 5*Real.log theta - 5*Real.log 7) := by linarith only [cb]
  by_contra! bad
  have bad' : 29*(t:ℝ) ≤ 6*q := by exact_mod_cast bad
  have tp : (0:ℝ)<t := by exact_mod_cast positive
  nlinarith only [compare,mul_lt_mul_of_pos_right gap tp,mul_nonneg (sub_nonneg.mpr bad') gain.le]

/-- Disjoint raw blocks that are individually interchangeable in every
context can all be replaced by their labels in the same decoder. -/
theorem simultaneous_decoder {q : ℕ} {X Z Y : Type*} {I : Fin q → Type*}
    (F : (Fin q → X) → Z → Y) (label : (i : Fin q) → X → I i)
    (onto : ∀ i, Function.Surjective (label i))
    (invariant : ∀ (i : Fin q) (x : Fin q → X) (u : X), label i (x i)=label i u →
      ∀ z, F (Function.update x i u) z=F x z) :
    ∃ D : ((i : Fin q) → I i) → Z → Y, ∀ x z, D (fun i => label i (x i)) z=F x z := by
  classical
  choose rep correct using onto
  refine ⟨fun y z => F (fun i => rep i (y i)) z, ?_⟩
  intro x z
  let canon (i : Fin q) := rep i (label i (x i))
  let hybrid (S : Finset (Fin q)) (i : Fin q) := if i∈S then canon i else x i
  have agrees (S : Finset (Fin q)) : F (hybrid S) z=F x z := by
    induction S using Finset.induction_on with
    | empty => simp [hybrid]
    | @insert i S outside ih =>
      have eq : hybrid (insert i S) = Function.update (hybrid S) i (canon i) := by
        funext j
        by_cases same : j=i
        · subst j; simp [hybrid]
        · simp [hybrid,same]
      rw [eq]
      exact (invariant i (hybrid S) (canon i) (by simpa [hybrid,outside,canon] using
        (correct i (label i (x i))).symm) z).trans ih
  simpa [hybrid,canon] using agrees univ

/-- If the remaining raw tail selects among K tuples of ten local maps
per scale, its number of distinct choices must grow exponentially. -/
theorem tail_selection_budget {t K : ℕ} (positive : 0<t)
    (cap : (418429/10000:ℝ)^(10*t) * 7^(3*t) ≤ K * theta^(36*t)) :
    2^t < K^197 := by
  let S : ℝ := 418429/10000
  let g : ℝ := 10035285/10000000
  have gp : 0<g := by norm_num [g]
  have base : theta^36 * g < S^10 * 343 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ theta_pos.le theta_window.2.le 36) gp.le).trans_lt
      (by norm_num [g,S])
  have binary : 2 < g^197 := by
    change 2 < (10035285/10000000:ℝ)^197
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 2*(10000000:ℕ)^197 < 10035285^197 by decide +kernel)
  have mulcap := pow_lt_pow_left₀ base (mul_nonneg (pow_nonneg theta_pos.le _) gp.le) positive.ne'
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at mulcap
  change S^(10*t) * 7^(3*t) ≤ (K:ℝ) * theta^(36*t) at cap
  rw [pow_mul (7:ℝ),show (7:ℝ)^3=343 by norm_num] at cap
  have gt : g^t < (K:ℝ) := by
    have combine := mulcap.trans_le cap
    rw [mul_comm (K:ℝ)] at combine
    exact lt_of_mul_lt_mul_left combine (pow_nonneg theta_pos.le _)
  have bin := pow_lt_pow_left₀ binary (by norm_num) positive.ne'
  have number := pow_lt_pow_left₀ gt (pow_nonneg gp.le _) (by decide : 197≠0)
  rw [←pow_mul] at bin number
  rw [Nat.mul_comm 197 t] at bin
  exact_mod_cast bin.trans number

end SevenCycle.QuotientLabels

#print axioms SevenCycle.QuotientLabels.exceptional_count
#print axioms SevenCycle.QuotientLabels.record_obstruction
#print axioms SevenCycle.QuotientLabels.thirteen_fibers
#print axioms SevenCycle.QuotientLabels.fixed_summary_budget
#print axioms SevenCycle.QuotientLabels.simultaneous_decoder
#print axioms SevenCycle.QuotientLabels.tail_selection_budget
