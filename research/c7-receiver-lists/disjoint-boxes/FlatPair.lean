import PairSeed

/-!
Positive semidefinite kernels on differences.  T and H have zero row sum,
and H is constant on near letters.  The difference of their products will
supply a pair distribution with a nearly constant value at far words.
-/
namespace SevenCycle.FlatPair
open Finset SevenCycle.PairSeed
noncomputable section

variable {W : Type} [AddCommGroup W]
def Good (f : W → ℝ) : Prop :=
  Matrix.PosSemidef (Matrix.of (fun x y : W => f (x-y)))

theorem add {f g : W → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x + g x) := Matrix.PosSemidef.add hf hg

theorem mul {f g : W → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x * g x) := Matrix.PosSemidef.hadamard hf hg

theorem scale {f : W → ℝ} (hf : Good f) {c : ℝ} (hc : 0 ≤ c) :
    Good (fun x => c * f x) := by
  exact Matrix.PosSemidef.smul hf hc

theorem zero : Good (fun _ : W => (0:ℝ)) := by
  exact Matrix.PosSemidef.zero

theorem pull {V : Type} [AddCommGroup V] {f : V → ℝ}
    (hf : Good f) (p : W →+ V) : Good (fun x => f (p x)) := by
  unfold Good
  simp only [map_sub]
  exact Matrix.PosSemidef.submatrix hf p

theorem total {I : Type} (A : Finset I) (f : I → W → ℝ)
    (h : ∀ i ∈ A, Good (f i)) : Good (fun x => ∑ i ∈ A, f i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (W:=W))
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

def point (x : Letter) : ℝ := if x=0 then 1 else 0
def T (x : Letter) : ℝ := 7*point x-1
def H (x : Letter) : ℝ := T x - 7*(D x-u)
def cone := τ-1

theorem cone_big : 2 < cone := by unfold cone; linarith [bounds.1]

theorem near (x : Letter) (hx : x=0 ∨ x=1 ∨ x= -1) : H x = cone := by
  rcases hx with rfl|rfl|rfl <;>
    simp only [H,T,D_zero,D_one,D_neg_one,point,if_true,show (1:Letter) ≠ 0 by decide,
      show (-1:Letter) ≠ 0 by decide,if_false,cone,u] <;> ring

theorem T_sum : ∑ x, T x = 0 := by
  simp [T,point,sum_sub_distrib,Letter,ZMod.card]

theorem H_sum : ∑ x, H x = 0 := by
  simp only [H,sum_sub_distrib,T_sum,←mul_sum,sum_D,sum_const,card_univ,
    Letter,ZMod.card,nsmul_eq_mul,u]
  norm_num
  ring

theorem T_abs (x : Letter) : |T x| ≤ 6 := by
  unfold T point
  split <;> norm_num

theorem H_abs (x : Letter) : |H x| ≤ 3/2*cone := by
  have hb : 35/100 < b ∧ b < 36/100 := by
    unfold b; constructor <;> nlinarith [a_bounds.1,a_bounds.2]
  rcases seven x with h|h|h|h|h|h|h <;> subst x
  · rw [near _ (.inl rfl),abs_of_pos (by linarith [cone_big])]; linarith [cone_big]
  · rw [near _ (.inr (.inl rfl)),abs_of_pos (by linarith [cone_big])]; linarith [cone_big]
  · change |7*0-1-7*(a-u)| ≤ _
    unfold cone u; rw [abs_le]; constructor <;> linarith [a_bounds.1,a_bounds.2,bounds.1,bounds.2]
  · change |7*0-1-7*(b-u)| ≤ _
    unfold cone u; rw [abs_le]; constructor <;> linarith [bounds.1,bounds.2]
  · change |7*0-1-7*(b-u)| ≤ _
    unfold cone u; rw [abs_le]; constructor <;> linarith [bounds.1,bounds.2]
  · change |7*0-1-7*(a-u)| ≤ _
    unfold cone u; rw [abs_le]; constructor <;> linarith [a_bounds.1,a_bounds.2,bounds.1,bounds.2]
  · rw [near _ (.inr (.inr (by decide))),abs_of_pos (by linarith [cone_big])]; linarith [cone_big]


theorem const_good [Fintype W] (c : ℝ) (hc : 0 ≤ c) : Good (fun _ : W => c) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro x y
    simp
  intro x
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,←mul_sum,←sum_mul]
  nlinarith [mul_nonneg hc (sq_nonneg (∑ i, x i))]

theorem centered (j : Letter) : Good (fun x => D (j*x)-u) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro x y
    simp only [Matrix.of_apply,star_trivial]
    rw [←neg_sub x y,mul_neg,D_symm]
  intro x
  have g := D_pos Letter (fun i => j*i) x
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,mul_sum,mul_sub]
  apply le_trans g
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem expand (x : Letter) :
    (7-τ)*T x = 14*((D (1*x)-u) + (D (2*x)-u) + (D (3*x)-u)) := by
  rcases seven x with h|h|h|h|h|h|h <;> subst x
  · change _ * (7*1-1) = 14*((1-u)+(1-u)+(1-u))
    unfold u; ring
  · change _ * (7*0-1) = 14*((0-u)+(a-u)+(b-u))
    unfold u τ r; ring
  · change _ * (7*0-1) = 14*((a-u)+(b-u)+(0-u))
    unfold u τ r; ring
  · change _ * (7*0-1) = 14*((b-u)+(0-u)+(a-u))
    unfold u τ r; ring
  · change _ * (7*0-1) = 14*((b-u)+(0-u)+(a-u))
    unfold u τ r; ring
  · change _ * (7*0-1) = 14*((a-u)+(b-u)+(0-u))
    unfold u τ r; ring
  · change _ * (7*0-1) = 14*((0-u)+(a-u)+(b-u))
    unfold u τ r; ring

theorem good_minus : Good (fun x => T x-H x) := by
  have hh : (fun x => T x - H x) = (fun x => 7*(D (1*x)-u)) := by
    funext x
    simp [H]
  rw [hh]
  exact scale (centered 1) (by norm_num)

theorem good_plus : Good (fun x => 6/7*T x+H x) := by
  have hd : 0 < 7-τ := by linarith [bounds.2]
  have h1 : 0 ≤ 26/(7-τ) - 7 := by
    rw [sub_nonneg,le_div_iff₀ hd]
    linarith [bounds.1]
  have h2 := div_nonneg (by norm_num : (0:ℝ) ≤ 26) hd.le
  have eq : (fun x => 6/7*T x+H x) =
      fun x => (26/(7-τ)-7)*(D (1*x)-u) +
        26/(7-τ)*((D (2*x)-u)+(D (3*x)-u)) := by
    funext x
    have h := expand x
    rw [one_mul] at h ⊢
    unfold H
    field_simp
    linarith only [h]
  rw [eq]
  exact add (scale (centered 1) h1) (scale (add (centered 2) (centered 3)) h2)

end

end SevenCycle.FlatPair

#print axioms SevenCycle.FlatPair.add
#print axioms SevenCycle.FlatPair.mul
#print axioms SevenCycle.FlatPair.scale
#print axioms SevenCycle.FlatPair.zero
#print axioms SevenCycle.FlatPair.pull
#print axioms SevenCycle.FlatPair.total
#print axioms SevenCycle.FlatPair.cone_big
#print axioms SevenCycle.FlatPair.near
#print axioms SevenCycle.FlatPair.T_sum
#print axioms SevenCycle.FlatPair.H_sum
#print axioms SevenCycle.FlatPair.T_abs
#print axioms SevenCycle.FlatPair.H_abs
#print axioms SevenCycle.FlatPair.const_good
#print axioms SevenCycle.FlatPair.centered
#print axioms SevenCycle.FlatPair.expand
#print axioms SevenCycle.FlatPair.good_minus
#print axioms SevenCycle.FlatPair.good_plus
