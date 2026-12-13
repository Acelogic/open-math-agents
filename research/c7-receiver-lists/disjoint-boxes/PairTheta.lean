import PairRelaxation

/-!
An upper certificate for the same pair relaxation. The two missing
nonconstant real frequency spaces are obtained from the primal kernel
by multiplying the input by two and by three.
-/
namespace SevenCycle.PairTheta
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairRelaxation
noncomputable section

def den := r-a*b
def H (x : Letter) :=
  (a*D (2*x)+b*D (3*x)-a*b)/den

theorem den_pos : 0 < den := by
  unfold den r b
  have h : 0 ≤ (1-a)*(1-a^2) := mul_nonneg (by linarith [a_bounds.2])
    (by nlinarith [a_bounds.2,a_pos])
  linarith [a_pos]

theorem identity : (u*r-a*b)*τ = den := by
  unfold den u τ r b
  linear_combination (-4*a^3+6*a^2+2*a-2)/7 * cubic

theorem expand (x : Letter) :
    H x = 1/τ + a/den * (D (2*x)-u) + b/den * (D (3*x)-u) := by
  have hd := den_pos
  have ht := τ_pos
  have h := identity
  rw [r] at h
  rw [H]
  field_simp
  linarith only [h]

theorem H_zero : H 0 = 1 := by
  simp only [H,mul_zero,D_zero,mul_one]
  exact div_self den_pos.ne'

theorem H_far (x : Letter) (h : ¬ (x=0 ∨ x=1 ∨ x= -1)) : H x = 0 := by
  apply div_eq_zero_iff.mpr
  left
  rcases seven x with e|e|e|e|e|e|e <;> subst x
  · exact (h (.inl rfl)).elim
  · exact (h (.inr (.inl rfl))).elim
  · change a*b+b*0-a*b = 0; ring
  · change a*0+b*a-a*b = 0; ring
  · change a*0+b*a-a*b = 0; ring
  · change a*b+b*0-a*b = 0; ring
  · exact (h (.inr (.inr rfl))).elim

variable {V I : Type} [Fintype V]

theorem centered_mul {X : V → V → ℝ} (hx : PSD X) (z : V → Letter) (f : V → ℝ) :
    0 ≤ ∑ i, ∑ j, f i*f j*(X i j * (D (z i-z j)-u)) := by
  have h : 0 < (7-τ)/2 := by linarith [bounds.2]
  apply nonneg_of_mul_nonneg_right _ h
  simp only [mul_sum]
  have e (i j : V) :
      (7-τ)/2 * (f i*f j*(X i j * (D (z i-z j)-u))) =
      ∑ k, (f i*(D (k-z i)-u))*(f j*(D (k-z j)-u))*X i j := by
    calc
      _ = f i*f j*X i j * ∑ k, (D (k-z i)-u)*(D (k-z j)-u) := by rw [gram]; ring
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intros; ring
  simp_rw [e]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun k _ => hx (fun i => f i*(D (k-z i)-u))

theorem charge {X : V → V → ℝ} (hx : PSD X) (z : V → Letter) (f : V → ℝ) :
    (∑ i, ∑ j, f i*f j*X i j)/τ ≤
      ∑ i, ∑ j, f i*f j*(X i j * H (z i-z j)) := by
  have ha : 0 ≤ a/den := div_nonneg (by linarith [a_pos]) den_pos.le
  have hb : 0 ≤ b/den := div_nonneg (by unfold b; nlinarith [a_bounds.2,a_pos]) den_pos.le
  have ca := mul_nonneg ha (centered_mul hx (fun i => 2*z i) f)
  have cb := mul_nonneg hb (centered_mul hx (fun i => 3*z i) f)
  have e (i j : V) :
      f i*f j*(X i j * H (z i-z j)) =
      f i*f j*X i j/τ +
      a/den * (f i*f j*(X i j * (D (2*z i-2*z j)-u))) +
      b/den * (f i*f j*(X i j * (D (3*z i-3*z j)-u))) := by
    rw [expand,mul_sub (2:Letter) (z i) (z j),mul_sub (3:Letter) (z i) (z j)]
    ring1
  simp_rw [e]
  simp only [sum_add_distrib,←sum_div,←mul_sum]
  linarith only [ca,cb]

def lift (X : V → V → ℝ) (z : V → Vec I) (A : Finset I) (i j : V) :=
  X i j * ∏ t ∈ A, H (z i t-z j t)

theorem tensor {X : V → V → ℝ} (hx : PSD X) (z : V → Vec I) (A : Finset I) :
    PSD (lift X z A) ∧ score X ≤ τ^A.card * score (lift X z A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have e : lift X z ∅ = X := by funext i j; simp [lift]
    simpa [e] using hx
  | @insert k A hn ih =>
    have e (i j : V) : lift X z (insert k A) i j = lift X z A i j * H (z i k-z j k) := by
      rw [lift,lift,prod_insert hn]; ring
    constructor
    · intro f
      simp_rw [e]
      exact (div_nonneg (ih.1 f) τ_pos.le).trans (charge ih.1 (fun i => z i k) f)
    · have h := charge ih.1 (fun i => z i k) (fun _ => 1)
      simp only [one_mul] at h
      apply le_trans ih.2
      rw [card_insert_of_notMem hn,pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg τ_pos.le _)
      rw [mul_comm,← div_le_iff₀ τ_pos]
      simp only [score,e]
      exact h

variable [Fintype I] [DecidableEq I]

theorem upper {X : V → V → ℝ} {z : V → Vec I} {U : ℕ → ℝ}
    (h : Feasible z U X) : score X ≤ τ^Fintype.card I := by
  have e : score (lift X z univ) = 1 := by
    rw [score,←h.trace]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp [lift,H_zero]
    · intro j _ hj
      by_cases near : Near (z i-z j)
      · simp [lift,h.zero i j (Ne.symm hj) near]
      · unfold Near at near
        rw [not_forall] at near
        obtain ⟨k,hk⟩ := near
        rw [lift,prod_eq_zero (mem_univ k) (H_far _ hk),mul_zero]
    · simp
  simpa only [card_univ,e,mul_one] using (tensor h.pos z univ).2

end

end SevenCycle.PairTheta

#print axioms SevenCycle.PairTheta.den_pos
#print axioms SevenCycle.PairTheta.identity
#print axioms SevenCycle.PairTheta.expand
#print axioms SevenCycle.PairTheta.H_zero
#print axioms SevenCycle.PairTheta.H_far
#print axioms SevenCycle.PairTheta.centered_mul
#print axioms SevenCycle.PairTheta.charge
#print axioms SevenCycle.PairTheta.tensor
#print axioms SevenCycle.PairTheta.upper
