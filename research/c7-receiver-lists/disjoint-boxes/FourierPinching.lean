import Mathlib

/-! A Fourier certificate for strong powers of the seven-cycle and the
    moment obstruction for positive matrices. -/
namespace SevenCycle.FourierPinching

open Finset

abbrev Letter := ZMod 7

def near (a b : Letter) : Prop := a = b ∨ a + 1 = b ∨ b + 1 = a

def separated {n : ℕ} (C : Finset (Fin n → Letter)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, ¬near (x i) (y i)

variable {D : Type} {n : ℕ}

abbrev Site {D : Type} := Letter → Letter → Letter → D → D → ℂ
abbrev Blocks (C : Finset (Fin n → Letter)) (D : Type) :=
  Matrix (↥C × (Fin n → D)) (↥C × (Fin n → D)) ℂ

noncomputable def term (C : Finset (Fin n → Letter)) (h : Site (D := D)) (k : Fin n → Letter) :
    Blocks C D :=
  Matrix.of fun x y => ∏ i, h (k i) (x.1.val i) (y.1.val i) (x.2 i) (y.2 i)

noncomputable def diagonal (C : Finset (Fin n → Letter)) (A : D → D → ℂ) :
    Blocks C D := by
  classical
  exact Matrix.of fun x y => if x.1 = y.1 then ∏ i, A (x.2 i) (y.2 i) else 0

/-- The Fourier sum on an independent code is a direct sum, one block per word.
The hypotheses are single-coordinate Fourier identities. -/
theorem code_diagonal (C : Finset (Fin n → Letter)) (ind : separated C)
    (h : Site (D := D)) (A : D → D → ℂ)
    (same : ∀ a i j, ∑ k, h k a a i j = A i j)
    (zero : ∀ a b, ¬near a b → ∀ i j, ∑ k, h k a b i j = 0) :
    ∑ k : Fin n → Letter, term C h k = diagonal C A := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [term, diagonal, Matrix.of_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter)
    (fun i k => h k (x.1.val i) (y.1.val i) (x.2 i) (y.2 i))]
  split_ifs with hxy
  · rw [hxy]
    exact prod_congr rfl fun i _ => same _ _ _
  · obtain ⟨i, hi⟩ := ind _ x.1.property _ y.1.property (fun e => hxy (Subtype.ext e))
    exact prod_eq_zero (mem_univ i) (zero _ _ hi _ _)

/-- Tensorization of the scalar costs of all the Fourier terms. -/
theorem tensor_mass (m : Letter → ℝ) (n : ℕ) :
    ∑ k : Fin n → Letter, ∏ i, m (k i) = (∑ j, m j)^n := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter) (fun _ j => m j)]
  simp

/-- A certificate needs only a subadditive cost and its values on the
diagonal and the rank-one character terms. -/
theorem fourier_bound (C : Finset (Fin n → Letter)) (ind : separated C)
    (h : Site (D := D)) (A : D → D → ℂ)
    (same : ∀ a i j, ∑ k, h k a a i j = A i j)
    (zero : ∀ a b, ¬near a b → ∀ i j, ∑ k, h k a b i j = 0)
    (cost : Blocks C D → ℝ) (empty : cost 0 = 0)
    (subadd : ∀ M N, cost (M+N) ≤ cost M + cost N)
    (s a : ℝ) (m : Letter → ℝ)
    (direct : cost (diagonal C A) = (C.card : ℝ) * a^n)
    (character : ∀ k, cost (term C h k) = (C.card : ℝ)^s * ∏ i, m (k i)) :
    (C.card : ℝ) * a^n ≤ (C.card : ℝ)^s * (∑ j, m j)^n := by
  classical
  have many (t : Finset (Fin n → Letter)) :
      cost (∑ k ∈ t, term C h k) ≤ ∑ k ∈ t, cost (term C h k) := by
    induction t using Finset.induction_on with
    | empty => simp [empty]
    | @insert x t hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (subadd _ _).trans (add_le_add le_rfl ih)
  have bound := many univ
  rw [code_diagonal C ind h A same zero, direct] at bound
  simp_rw [character] at bound
  rw [← mul_sum, tensor_mass] at bound
  exact bound

/-- The finite comparison yields an exponential bound with no length loss. -/
theorem extract_rate (N a b t s : ℝ) (n : ℕ) (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hs : s < 1)
    (bound : N * a^n ≤ N^s * t^n)
    (nonneg : 0 ≤ t) (threshold : t ≤ b^(1-s) * a) : N ≤ b^n := by
  apply (Real.rpow_le_rpow_iff hN.le (by positivity : 0 ≤ b^n) (by linarith : 0 < 1-s)).mp
  have ht := pow_le_pow_left₀ nonneg threshold n
  rw [mul_pow, ← Real.rpow_mul_natCast hb.le, mul_comm (1-s),
      Real.rpow_natCast_mul hb.le] at ht
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < a^n)).mp
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN s)).mp
  rw [← mul_assoc, ← Real.rpow_add hN, add_sub_cancel, Real.rpow_one]
  exact bound.trans (mul_le_mul_of_nonneg_left ht (by positivity))

/-- Scalar minorant of the concave power, with equality at zero and one. -/
theorem power_minorant (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) (hs' : s < 1) :
    (2-s)*x - (1-s)*x^2 ≤ x^s := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [Real.zero_rpow hs.ne']
  have hb := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith)
    (p := 1-s) (by linarith) (by linarith)
  rw [show 1+(x-1) = x by ring] at hb
  have h1 := mul_le_mul_of_nonneg_left hb h.le
  have h2 : 2*x ≤ x^s + x*x^(1-s) := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos h s)).mp
    have e : x^s * (x*x^(1-s)) = x*x := by
      rw [mul_left_comm, ← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
    rw [mul_add, e]
    nlinarith [sq_nonneg (x^s - x)]
  nlinarith only [h1,h2]

/-- Spectral distributions of K/2 have equal first and second moments
or a smaller second moment, forcing the desired fractional moment. -/
theorem spectral_floor {I : Type*} (t : Finset I) (x w : I → ℝ)
    (hx : ∀ i ∈ t, 0 ≤ x i) (hw : ∀ i ∈ t, 0 ≤ w i)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (moment : ∑ i ∈ t, w i * x i ^ 2 ≤ ∑ i ∈ t, w i * x i) :
    ∑ i ∈ t, w i * x i ≤ ∑ i ∈ t, w i * (x i)^s := by
  calc
    _ ≤ (2-s)*(∑ i ∈ t, w i * x i) - (1-s)*(∑ i ∈ t, w i * x i ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left moment (by linarith : 0 ≤ 1-s)]
    _ ≤ _ := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro i hi
      calc
        _ = w i * ((2-s)*x i - (1-s)*x i^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (power_minorant _ _ (hx i hi) hs hs') (hw i hi)

/-- A small common shift to the positive cone cannot circumvent the moment floor. -/
theorem shift_obstruction (a f shift floor target : ℝ)
    (positive : 0 ≤ floor) (diag : a ≤ f + shift)
    (pencil : floor * f ≤ target + shift) :
    floor * a - target ≤ (1+floor)*shift := by
  nlinarith only [pencil, mul_le_mul_of_nonneg_left diag positive]

/-- Each separated family of scalar translates pays the same support cost.
This specializes to the rows of a matrix after fixing a second frequency. -/
theorem slice_cost {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J → ℝ) (g : I → ℝ) (v r : ℝ) (hr : 0 ≤ r)
    (inside : ∀ i, r * g i ≤ ∑ j, f i j) (outside : r * v ≤ ∑ i, g i) :
    r^2 * v ≤ ∑ ij : I × J, f ij.1 ij.2 := by
  rw [Fintype.sum_prod_type, sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left outside hr).trans (by
    rw [mul_sum]
    exact sum_le_sum fun i _ => inside i)

/-- Once the two neighbors are orthogonal, the sum of squared overlaps
with their spans is bounded by the squared norm of the test vector. -/
theorem neighbor_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x l r : E) (orth : inner ℝ l r = 0)
    (left : inner ℝ x l = ‖l‖^2) (right : inner ℝ x r = ‖r‖^2) :
    ‖l‖^2 + ‖r‖^2 ≤ ‖x‖^2 := by
  have slack := sq_nonneg ‖x - (l+r)‖
  rw [norm_sub_sq_real, inner_add_right, norm_add_sq_real, left, right, orth] at slack
  linarith

#print axioms SevenCycle.FourierPinching.code_diagonal
#print axioms SevenCycle.FourierPinching.tensor_mass
#print axioms SevenCycle.FourierPinching.fourier_bound
#print axioms SevenCycle.FourierPinching.extract_rate
#print axioms SevenCycle.FourierPinching.power_minorant
#print axioms SevenCycle.FourierPinching.spectral_floor
#print axioms SevenCycle.FourierPinching.shift_obstruction
#print axioms SevenCycle.FourierPinching.slice_cost
#print axioms SevenCycle.FourierPinching.neighbor_energy

end SevenCycle.FourierPinching
