import ThreeKernel
import ThreeForm

/-!
Pull the signed kernel back along a map of bounded multiplicity.
The norm bound grows at most in proportion to that multiplicity.
-/
namespace SevenCycle.ThreePull
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.ThreeSpace SevenCycle.ThreeQuad SevenCycle.ThreeKernel
noncomputable section

variable {W I : Type} [Fintype W] [Fintype I]

def Fibers (r : W → Words I) (k : ℕ) : Prop :=
  ∀ v, (univ.filter (fun x => r x = v)).card ≤ k

def same (r : W → Words I) (x y : W) : ℝ := if r x = r y then 1 else 0

theorem total {r : W → Words I} {k : ℕ} (h : Fibers r k) (x : W) :
    ∑ y, same r x y ≤ k := by
  have eq : (∑ y, same r x y) = ((univ.filter (fun y => r y = r x)).card:ℝ) := by
    simp [same,@eq_comm _ (r x)]
  rw [eq]
  exact_mod_cast h (r x)

theorem loss {r : W → Words I} {k : ℕ} (h : Fibers r k) (v : W → ℝ) :
    form (same r) v ≤ k*en v := by
  have col (y : W) : ∑ x, same r x y ≤ k := by
    simpa only [same,@eq_comm _ (r y)] using total h y
  have u : (∑ x, ∑ y, same r x y * v x ^ 2) ≤ k*en v := by
    rw [en,mul_sum]
    simp only [←sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (total h x) (sq_nonneg _)
  have w : (∑ x, ∑ y, same r x y * v y ^ 2) ≤ k*en v := by
    rw [sum_comm]
    rw [en,mul_sum]
    simp only [←sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (col y) (sq_nonneg _)
  have t : 2*form (same r) v ≤
      (∑ x, ∑ y, same r x y * v x ^ 2) + ∑ x, ∑ y, same r x y * v y ^ 2 := by
    simp only [form,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    unfold same
    split <;> nlinarith [sq_nonneg (v x-v y)]
  linarith

omit [Fintype I] in
theorem pull_nonneg {f : Words I → ℝ} (hf : Good f) (r : W → Words I) (v : W → ℝ) :
    0 ≤ form (fun x y => f (r x - r y)) v := by
  have w := (Matrix.PosSemidef.submatrix hf r).dotProduct_mulVec_nonneg v
  simpa only [form,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,mul_sum,
    Matrix.submatrix_apply,Matrix.of_apply,mul_assoc] using w

theorem bound_raw {r : W → Words I} {k : ℕ} (h : Fibers r k) (v : W → ℝ) :
    |form (fun x y => raw (r x-r y)) v| ≤ k*en v := by
  have d := pull_nonneg (dual (I:=I)).low r v
  have a := pull_nonneg (both (dual (I:=I))) r v
  simp only [sub_eq_zero] at a d
  rw [ThreeForm.diff] at d
  rw [ThreeForm.add] at a
  have w : form (fun x y => if r x=r y then 1 else 0) v ≤ k*en v := loss h v
  rw [abs_le]
  constructor <;> linarith

theorem rate_pos (n : ℕ) : 0 < rate n := pow_pos (div_pos (by norm_num) τ_pos) _

theorem bound_body {r : W → Words I} {k : ℕ} (h : Fibers r k) (v : W → ℝ) :
    |form (fun x y => body (r x-r y)) v| ≤ (k*rate (Fintype.card I))*en v := by
  simp only [ThreeKernel.normalize,ThreeForm.scale,abs_mul,abs_of_pos (rate_pos _)]
  rw [mul_comm (k:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound_raw h v) (rate_pos _).le

theorem push [DecidableEq I] {r : W → Words I} {k : ℕ} (h : Fibers r k)
    (f : Words I → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x, f (r x) ≤ k * ∑ y, f y := by
  rw [←sum_fiberwise _ r (fun i => f (r i)),mul_sum]
  apply sum_le_sum
  intro y _
  have eq : (∑ x with r x = y, f (r x)) = ∑ _x with r _x = y, f y := by
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h y) (hf y)

end

end SevenCycle.ThreePull

#print axioms SevenCycle.ThreePull.total
#print axioms SevenCycle.ThreePull.loss
#print axioms SevenCycle.ThreePull.pull_nonneg
#print axioms SevenCycle.ThreePull.bound_raw
#print axioms SevenCycle.ThreePull.rate_pos
#print axioms SevenCycle.ThreePull.bound_body
#print axioms SevenCycle.ThreePull.push
