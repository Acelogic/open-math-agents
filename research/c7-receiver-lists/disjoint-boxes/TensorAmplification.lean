import TensorSampling

/-!
Amplify the numerator on the left and right by diagonal integer matrices.
Then restrict coordinates with probabilities inversely proportional to
the squared amplifiers. The off-diagonal error cost remains uniform.
-/
namespace SevenCycle.TensorAmplification
open Finset SevenCycle.TensorCuts SevenCycle.TensorInformation SevenCycle.TensorDecoder
  SevenCycle.TensorSampling
noncomputable section
open Classical

variable {I : Type} [Fintype I] {m : ℕ}

theorem amplifier (a : ℝ) (ha : |a| ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k:ℝ)^2 * |a| ≤ 1) ∧ |a| ≤ 4*(k:ℝ)^2*a^2 := by
  by_cases hz : a = 0
  · exact ⟨1,by simp [hz]⟩
  have hpos := abs_pos.mpr hz
  let u := Real.sqrt (1/|a|)
  have e : u^2 = 1/|a| := Real.sq_sqrt (by positivity)
  have h : 1 ≤ u := Real.one_le_sqrt.mpr ((le_div_iff₀ hpos).mpr (by simpa))
  let k := ⌊u⌋₊
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr h
  have hl : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (k:ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu' : u ≤ 2*(k:ℝ) := by linarith [show u < (k:ℝ)+1 from Nat.lt_floor_add_one u]
  refine ⟨k,hk,?_,?_⟩
  · rw [←le_div_iff₀ hpos,←e]
    exact (sq_le_sq₀ (by positivity) (by linarith)).mpr hu
  · have q := (sq_le_sq₀ (by linarith : 0 ≤ u) (by positivity)).mpr hu'
    rw [e,div_le_iff₀ hpos] at q
    have t := mul_le_mul_of_nonneg_right q hpos.le
    nlinarith only [t,congrArg (fun z : ℝ => (k:ℝ)^2 * z) (sq_abs a)]

def stretch (M : Matrix I I ℤ) (s : I → ℕ) : Matrix I I ℤ :=
  Matrix.diagonal (fun i => (s i:ℤ)) * M * Matrix.diagonal (fun i => (s i:ℤ))

theorem stretch_rank (M : Matrix I I ℤ) (s : I → ℕ) : (stretch M s).rank ≤ M.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem stretch_fit {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E) (s : I → ℕ) :
    Fits lab (stretch M s) b (fun i => (s i:ℝ)^2 * a i)
      (fun i j => s i * G i j * s j) (fun i j => s i * E i j * s j) := by
  intro i j h
  rw [stretch,Matrix.mul_diagonal,Matrix.diagonal_mul]
  push_cast
  have q := congrArg (fun z : ℝ => (s i:ℝ) * z * s j) (fit _ _ h)
  by_cases e : i = j
  · subst j
    simp only [if_true] at q ⊢
    linarith only [q]
  · simp only [if_neg e] at q ⊢
    linarith only [q]

def mass (a : I → ℝ) : ℝ := ∑ i, |a i|

theorem amplify {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (ha : ∀ i, |a i| ≤ 1) (zero : ∀ i, E i i = 0)
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    t * mass a / 8 - 2*t^2*total E ≤ (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  choose s hs hhi hlo using fun i => amplifier _ (ha i)
  let p (i : I) := t / (s i:ℝ)^2
  have hs' (i : I) : 1 ≤ (s i:ℝ) := by exact_mod_cast hs i
  have hp (i : I) : 0 < (s i:ℝ) := lt_of_lt_of_le zero_lt_one (hs' i)
  have prob (i : I) : 0 ≤ p i ∧ p i ≤ 1 := by
    unfold p
    exact ⟨div_nonneg ht.1 (sq_nonneg _),(div_le_one (sq_pos_of_pos (hp i))).mpr
      (ht.2.trans (one_le_pow₀ (hs' i)))⟩
  have h := weighted_bound (stretch_fit fit s)
    (fun i => by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]; exact hhi i)
    (fun i => by simp [zero]) p prob
  have r : ((stretch M s).rank:ℝ) ≤ M.rank := Nat.cast_le.mpr (stretch_rank M s)
  apply le_trans _ (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (2:ℝ)^m*((b:ℝ)+1)))
  apply le_trans _ h
  rw [score,mass,total, mul_sum, sum_div,mul_sum]
  refine sub_le_sub (sum_le_sum ?_) (sum_le_sum ?_)
  · intro i _
    have hsi := hp i
    unfold p
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hsi)]
    linarith only [mul_le_mul_of_nonneg_left (hlo i)
      (show 0 ≤ t*(s i:ℝ)^2 from mul_nonneg ht.1 (sq_nonneg _))]
  · intro i _
    rw [mul_sum]
    refine sum_le_sum fun j _ => le_of_eq ?_
    have hsi := hp i
    have hsj := hp j
    unfold p
    field_simp


theorem recenter (e : ℝ) :
    ∃ u : ℤ, |1 - e + 2*u| ≤ 1 ∧ 1 - e^2 ≤ 2 * |1 - e + 2*u| := by
  by_cases h : 1 ≤ e^2
  · refine ⟨⌊e/2⌋,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith [Int.lt_floor_add_one (e/2)]
    · linarith [Int.floor_le (e/2)]
    · exact (sub_nonpos.mpr h).trans (by positivity)
  have he := sq_lt_sq.mp (by simpa using (not_le.mp h) : e^2 < (1:ℝ)^2)
  rw [abs_one,abs_lt] at he
  by_cases s : 0 ≤ e
  · refine ⟨0,?_,?_⟩
    · push_cast
      rw [abs_le]
      constructor <;> linarith
    · push_cast
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - e + 2*0)]
      linarith [sq_nonneg (e-1)]
  · refine ⟨-1,?_,?_⟩
    · push_cast
      rw [abs_le]
      constructor <;> linarith
    · push_cast
      rw [abs_of_nonpos (by linarith : 1 - e + 2*(-1) ≤ 0)]
      linarith [sq_nonneg (e+1)]

def off (E : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else E i j

theorem split_error (E : I → I → ℝ) :
    total E = (∑ i, E i i^2) + total (off E) := by
  unfold total
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : ∑ j, (if i = j then E i i^2 else 0) = E i i^2 := by simp
  calc
    _ = ∑ j, ((if i = j then E i i^2 else 0) + off E i j ^ 2) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [off,h]
    _ = _ := by rw [sum_add_distrib,e]

theorem linear_defect {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b (fun _ => 1) G E) :
    (Fintype.card I:ℝ) - total E ≤ 512 * ((2:ℝ)^m * ((b:ℝ)+1) * M.rank) := by
  choose u hu h using fun i => recenter (E i i)
  let a (i : I) := 1 - E i i + 2*(u i:ℝ)
  let G' (i j : I) := G i j + if i = j then u i else 0
  have q : Fits lab M b a G' (off E) := by
    intro i j hij
    have eq := fit i j hij
    by_cases e : i = j
    · subst j
      simp only [G',a,off,if_true,Int.cast_add,pow_succ] at eq ⊢
      linarith only [eq]
    · simpa [G',off,e] using eq
  have s := amplify q hu (by simp [off]) (1/32) (by norm_num)
  have z : ∑ i, (1 - E i i^2) ≤ 2 * mass a := by
    rw [mass,mul_sum]
    exact sum_le_sum fun i _ => h i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at z
  rw [split_error]
  linarith only [s,z]

theorem relative_error {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b (fun _ => 1) G E)
    {d : ℕ} (hc : Fintype.card I = 7^m*d) {e : ℝ} (he : total E ≤ e^2 * Fintype.card I) :
    (7/2:ℝ)^m * ((1-e^2)*d) ≤ 512 * ((b:ℝ)+1) * M.rank := by
  have q := linear_defect fit
  rw [hc] at q he
  push_cast at q he
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [q,he]

end

end SevenCycle.TensorAmplification

#print axioms SevenCycle.TensorAmplification.amplifier
#print axioms SevenCycle.TensorAmplification.stretch_rank
#print axioms SevenCycle.TensorAmplification.stretch_fit
#print axioms SevenCycle.TensorAmplification.amplify
#print axioms SevenCycle.TensorAmplification.recenter
#print axioms SevenCycle.TensorAmplification.split_error
#print axioms SevenCycle.TensorAmplification.linear_defect
#print axioms SevenCycle.TensorAmplification.relative_error
