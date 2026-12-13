import Mathlib

/-!
The real seven-letter kernel at the Lovász value.  Its centered part
is a positive multiple of its own Gram product.  Explicit real bounds
are used for the estimates on products of edges.
-/
namespace SevenCycle.PairSeed
open Finset
noncomputable section

abbrev Letter := ZMod 7
def a := 2 * Real.cos (Real.pi / 7) - 1
def b := 1 - a^2
def r := a + b
def τ := 1 + 2*r
def u := τ / 7
def p := 2*u

theorem a_pos : 7/10 < a := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (x:=Real.pi/7) (y:=Real.pi/6) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at h
  unfold a
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]

theorem cubic : a^3 + 2*a^2 - a - 1 = 0 := by
  have h := Real.cos_pi_sub (3 * (Real.pi/7))
  rw [show Real.pi - 3 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring,
    Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h
  have h' : (a + 3)*(a^3 + 2*a^2 - a - 1) = 0 := by
    unfold a
    linear_combination 2*h
  exact (mul_eq_zero.mp h').resolve_left (by linarith [a_pos])

theorem a_bounds : 8019377/10000000 < a ∧ a < 8019378/10000000 := by
  have mono (x y : ℝ) (hx : 7/10 ≤ x) (hxy : x ≤ y) :
      x^3 + 2*x^2 - x - 1 ≤ y^3 + 2*y^2 - y - 1 := by
    have ht : 0 ≤ y^2 + y*x + x^2 + 2*(y+x) - 1 := by
      nlinarith [sq_nonneg x,sq_nonneg y]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) ht]
  constructor
  · by_contra! h
    linarith [mono _ _ a_pos.le h,cubic]
  · by_contra! h
    linarith [mono _ _ (by norm_num) h,cubic]

theorem value : τ = 7 * Real.cos (Real.pi/7) / (1 + Real.cos (Real.pi/7)) := by
  have h : Real.cos (Real.pi/7) = (a+1)/2 := by unfold a; ring
  rw [h,eq_div_iff (by linarith [a_pos] : (1+(a+1)/2) ≠ 0)]
  unfold τ r b
  linear_combination -cubic

theorem bounds : 3317667/1000000 < τ ∧ τ < 3317668/1000000 := by
  obtain ⟨hl,hu⟩ := a_bounds
  unfold τ r b
  constructor <;> nlinarith

theorem r_big : 1 < r := by have h := bounds.1; unfold τ at h; linarith
theorem r_small : r < 29/25 := by have h := bounds.2; unfold τ at h; linarith
theorem τ_pos : 0 < τ := by linarith [bounds.1]
theorem u_pos : 0 < u := by unfold u; exact div_pos τ_pos (by norm_num)
theorem p_pos : 0 < p := by unfold p; linarith [u_pos]
theorem p_small : p < 1 := by unfold p u; linarith [bounds.2]
theorem prod_small : (τ*p)^2 ≤ 10 := by
  have h : τ*p ≤ 3162/1000 := by unfold p u; nlinarith [bounds.2,τ_pos]
  nlinarith [mul_pos τ_pos p_pos]

def D (t : Letter) : ℝ := ![1,0,a,b,b,a,0] t

theorem seven (t : Letter) : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by
  revert t; decide

theorem sum_seven (f : Letter → ℝ) :
    ∑ t, f t = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [← (ZMod.finEquiv 7).toEquiv.sum_comp f]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem D_zero : D 0 = 1 := rfl
theorem D_one : D 1 = 0 := rfl
theorem D_neg_one : D (-1) = 0 := rfl
theorem D_symm (t : Letter) : D (-t) = D t := by
  rcases seven t with h|h|h|h|h|h|h <;> subst t <;> rfl

theorem D_nonneg (t : Letter) : 0 ≤ D t := by
  have ha : 0 ≤ a := by linarith [a_pos]
  have hb : 0 ≤ b := by unfold b; nlinarith [a_bounds.2]
  rcases seven t with h|h|h|h|h|h|h <;> subst t <;>
    first | exact ha | exact hb | exact le_rfl | exact zero_le_one

theorem sum_D : ∑ t, D t = τ := by
  rw [sum_seven]
  change 1 + (0 + (a + (b + (b + (a + 0))))) = _
  unfold τ r; ring

theorem D_edge (t : Letter) : D t + D (t+1) ≤ r := by
  have ha : 0 ≤ a := by linarith [a_pos]
  have hb : 0 ≤ b := by unfold b; nlinarith [a_bounds.2]
  have hba : b ≤ a := by unfold b; nlinarith [a_pos]
  have h := r_big
  unfold r at *
  rcases seven t with ht|ht|ht|ht|ht|ht|ht <;> subst t
  · change (1:ℝ)+0 ≤ _; linarith
  · change 0+a ≤ _; linarith
  · exact le_rfl
  · change b+b ≤ _; linarith
  · change b+a ≤ _; linarith
  · change a+0 ≤ _; linarith
  · change (0:ℝ)+1 ≤ _; linarith


set_option maxHeartbeats 1000000 in
theorem center (t : Letter) :
    ∑ z, (D z - u)*(D (z+t) - u) = (7-τ)/2*(D t-u) := by
  rw [sum_seven]
  rcases seven t with h|h|h|h|h|h|h <;> subst t
  · change (1-u)*(1-u) + ((0-u)*(0-u) + ((a-u)*(a-u) + ((b-u)*(b-u) + ((b-u)*(b-u) + ((a-u)*(a-u) + ((0-u)*(0-u))))))) = (7-τ)/2*(1-u)
    unfold u τ r b
    linear_combination (8*a - 4)/7 * cubic
  · change (1-u)*(0-u) + ((0-u)*(a-u) + ((a-u)*(b-u) + ((b-u)*(b-u) + ((b-u)*(a-u) + ((a-u)*(0-u) + ((0-u)*(1-u))))))) = (7-τ)/2*(0-u)
    unfold u τ r b
    linear_combination (1*a - 4)/7 * cubic
  · change (1-u)*(a-u) + ((0-u)*(b-u) + ((a-u)*(b-u) + ((b-u)*(a-u) + ((b-u)*(0-u) + ((a-u)*(1-u) + ((0-u)*(0-u))))))) = (7-τ)/2*(a-u)
    unfold u τ r b
    linear_combination (-6*a + 3)/7 * cubic
  · change (1-u)*(b-u) + ((0-u)*(b-u) + ((a-u)*(a-u) + ((b-u)*(0-u) + ((b-u)*(1-u) + ((a-u)*(0-u) + ((0-u)*(a-u))))))) = (7-τ)/2*(b-u)
    unfold u τ r b
    linear_combination (1*a + 3)/7 * cubic
  · change (1-u)*(b-u) + ((0-u)*(a-u) + ((a-u)*(0-u) + ((b-u)*(1-u) + ((b-u)*(0-u) + ((a-u)*(a-u) + ((0-u)*(b-u))))))) = (7-τ)/2*(b-u)
    unfold u τ r b
    linear_combination (1*a + 3)/7 * cubic
  · change (1-u)*(a-u) + ((0-u)*(0-u) + ((a-u)*(1-u) + ((b-u)*(0-u) + ((b-u)*(a-u) + ((a-u)*(b-u) + ((0-u)*(b-u))))))) = (7-τ)/2*(a-u)
    unfold u τ r b
    linear_combination (-6*a + 3)/7 * cubic
  · change (1-u)*(0-u) + ((0-u)*(1-u) + ((a-u)*(0-u) + ((b-u)*(a-u) + ((b-u)*(b-u) + ((a-u)*(b-u) + ((0-u)*(a-u))))))) = (7-τ)/2*(0-u)
    unfold u τ r b
    linear_combination (1*a - 4)/7 * cubic

theorem gram (x y : Letter) :
    ∑ z, (D (z-x) - u)*(D (z-y) - u) = (7-τ)/2*(D (x-y)-u) := by
  rw [←center,← (Equiv.subRight x).sum_comp (fun z => (D z - u)*(D (z+(x-y)) - u))]
  simp only [Equiv.subRight_apply, sub_add_sub_cancel]

/-- A quadratic form on arbitrary labels, allowing repetitions. -/
def Pos {W : Type} (L : W → W → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (z : V → W) (f : V → ℝ),
    0 ≤ ∑ i, ∑ j, f i * f j * L (z i) (z j)

theorem square {V : Type} [Fintype V] (f g : V → ℝ) :
    0 ≤ ∑ i, ∑ j, f i*f j*(g i*g j) := by
  apply le_of_le_of_eq (sq_nonneg (∑ i, f i*g i))
  symm
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem D_pos : Pos (fun x y => D (x-y)-u) := by
  intro V _ z f
  have h : 0 < (7-τ)/2 := by linarith [bounds.2]
  apply nonneg_of_mul_nonneg_right _ h
  simp only [mul_sum, ←mul_assoc]
  simp_rw [show ∀ i j, (7-τ)/2*f i*f j*(D (z i-z j)-u) =
    f i*f j * ∑ k, (D (k-z i)-u)*(D (k-z j)-u) by
      intro i j; rw [gram]; ring]
  simp only [mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg (fun k _ => square f (fun i => D (k-z i)-u))

end

end SevenCycle.PairSeed

#print axioms SevenCycle.PairSeed.a_pos
#print axioms SevenCycle.PairSeed.cubic
#print axioms SevenCycle.PairSeed.a_bounds
#print axioms SevenCycle.PairSeed.value
#print axioms SevenCycle.PairSeed.bounds
#print axioms SevenCycle.PairSeed.r_big
#print axioms SevenCycle.PairSeed.r_small
#print axioms SevenCycle.PairSeed.τ_pos
#print axioms SevenCycle.PairSeed.u_pos
#print axioms SevenCycle.PairSeed.p_pos
#print axioms SevenCycle.PairSeed.p_small
#print axioms SevenCycle.PairSeed.prod_small
#print axioms SevenCycle.PairSeed.seven
#print axioms SevenCycle.PairSeed.sum_seven
#print axioms SevenCycle.PairSeed.D_zero
#print axioms SevenCycle.PairSeed.D_one
#print axioms SevenCycle.PairSeed.D_neg_one
#print axioms SevenCycle.PairSeed.D_symm
#print axioms SevenCycle.PairSeed.D_nonneg
#print axioms SevenCycle.PairSeed.sum_D
#print axioms SevenCycle.PairSeed.D_edge
#print axioms SevenCycle.PairSeed.center
#print axioms SevenCycle.PairSeed.gram
#print axioms SevenCycle.PairSeed.square
#print axioms SevenCycle.PairSeed.D_pos
