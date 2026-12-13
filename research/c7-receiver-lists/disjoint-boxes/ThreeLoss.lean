import ThreeCollision
import ThreeWhole

/-!
A nonlinear restriction invisible to the real three-point constraints.
Concentrating neither pairs nor triples makes even the zero-shift
identity for translated code counts impossible.
-/
namespace SevenCycle.ThreeLoss
open Finset SevenCycle.ThreeCollision SevenCycle.PairSeed
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def consistent (M : ℝ) (f : G → ℝ) (T : G → G → ℝ) :=
  ∑ x, ∑ y, T x y ^ 2 = M * ∑ x, f x ^ 3

theorem necessary (g : G → ℝ) (M : ℝ) (hm : 0 < M) :
    consistent M (fun x => pair g x / M) (fun x y => tri g x y / M) := by
  simp only [consistent,div_pow,←sum_div,energy]
  field_simp

variable {M t : ℝ} {f : G → ℝ} {T : G → G → ℝ}

structure Diffuse (M t : ℝ) (f : G → ℝ) (T : G → G → ℝ) : Prop where
  root : f 0 = 1
  nn : ∀ x, 0 ≤ f x
  mass : ∑ x, f x = M
  cap : ∀ x, x ≠ 0 → f x ≤ 2*t
  nonneg : ∀ x y, 0 ≤ T x y
  sum : ∀ x, ∑ y, T x y = M*f x
  diag : ∀ x, T x x = f x
  left : ∀ x, T x 0 = f x
  right : ∀ x, T 0 x = f x
  top : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → T x y ≤ 16*t^2

theorem small_row (h : Diffuse M t f T) (x : G) (hx : x ≠ 0) :
    ∑ y, T x y ^ 2 ≤ (4*t+16*t^2*M)*f x := by
  classical
  have e (y : G) : T x y ^ 2 ≤ 16*t^2*T x y +
      (if y = 0 then f x ^ 2 else 0) + (if y = x then f x ^ 2 else 0) := by
    have d := mul_nonneg (by positivity : 0 ≤ 16*t^2) (h.nonneg x y)
    by_cases a : y = 0
    · rw [if_pos a,if_neg (fun e => hx (e.symm.trans a)),a,h.left]
      rw [a,h.left] at d
      linarith only [d]
    by_cases b : y = x
    · rw [if_neg a,if_pos b,b,h.diag]
      rw [b,h.diag] at d
      linarith only [d]
    rw [if_neg a,if_neg b,add_zero,add_zero,sq]
    exact mul_le_mul_of_nonneg_right (h.top x y hx a (Ne.symm b)) (h.nonneg x y)
  apply le_trans (sum_le_sum (fun y _ => e y))
  simp only [sum_add_distrib,←mul_sum,h.sum,sum_ite_eq',mem_univ,if_true]
  linarith only [mul_le_mul_of_nonneg_right (h.cap x hx) (h.nn x)]

theorem root_row (h : Diffuse M t f T) (ht : 0 ≤ t) :
    ∑ y, T 0 y ^ 2 ≤ 1+2*t*M := by
  classical
  have e (y : G) : T 0 y ^ 2 ≤ (if y = 0 then (1:ℝ) else 0) + 2*t*f y := by
    rw [h.right]
    by_cases a : y = 0
    · rw [if_pos a,a,h.root]
      linarith
    rw [if_neg a,zero_add,sq]
    exact mul_le_mul_of_nonneg_right (h.cap y a) (h.nn y)
  apply le_trans (sum_le_sum (fun y _ => e y))
  simp only [sum_add_distrib,←mul_sum,h.mass,sum_ite_eq',mem_univ,if_true,le_refl]

theorem upper (h : Diffuse M t f T) (ht : 0 ≤ t) (hm : 0 ≤ M) :
    ∑ x, ∑ y, T x y ^ 2 ≤ 1+(6*t+16*t^2*M)*M := by
  classical
  have e (x : G) : ∑ y, T x y ^ 2 ≤ (if x = 0 then 1+2*t*M else 0) +
      (4*t+16*t^2*M)*f x := by
    by_cases a : x = 0
    · rw [if_pos a,a,h.root]
      exact (root_row h ht).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg a,zero_add]
    exact small_row h x a
  apply le_trans (sum_le_sum (fun x _ => e x))
  simp only [sum_add_distrib,←mul_sum,h.mass,sum_ite_eq',mem_univ,if_true]
  exact le_of_eq (by ring)

theorem lower (h : Diffuse M t f T) (hm : 0 ≤ M) (hc : consistent M f T) :
    M ≤ ∑ x, ∑ y, T x y ^ 2 := by
  rw [hc]
  apply le_mul_of_one_le_right hm
  exact le_trans (show 1 ≤ f 0 ^ 3 by rw [h.root,one_pow])
    (single_le_sum (f:=fun x => f x^3) (fun x _ => pow_nonneg (h.nn x) _) (mem_univ 0))

theorem barrier {n : ℕ} (hn : 21 ≤ n) (hlo : 4 ≤ M) (hhi : M ≤ τ^n)
    (h : Diffuse M ((τ/7)^n) f T) : ¬ consistent M f T := by
  have ht := τ_pos
  have hm : 0 < M := by linarith
  have a : τ/7 ≤ (1:ℝ)/2 := by linarith [PairSeed.bounds.2]
  have u : (τ/7)^n ≤ (1/2:ℝ)^21 :=
    (pow_le_pow_left₀ (by positivity) a n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have b : ((τ/7)^n)^2*M ≤ (5/6:ℝ)^21 := by
    apply le_trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))
    rw [←pow_mul,mul_comm n, pow_mul,←mul_pow]
    have w : (τ/7)^2*τ ≤ (5/6:ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2) ht.le)
      linarith [PairSeed.bounds.2]
    exact (pow_le_pow_left₀ (by positivity) w n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have d : 6*(τ/7)^n+16*((τ/7)^n)^2*M ≤ (1:ℝ)/2 := by linarith only [u,b]
  intro e
  have t := (lower h hm.le e).trans (upper h (by positivity) hm.le)
  linarith only [t,hlo,mul_le_mul_of_nonneg_right d hm.le]

end

end SevenCycle.ThreeLoss

#print axioms SevenCycle.ThreeLoss.necessary
#print axioms SevenCycle.ThreeLoss.small_row
#print axioms SevenCycle.ThreeLoss.root_row
#print axioms SevenCycle.ThreeLoss.upper
#print axioms SevenCycle.ThreeLoss.lower
#print axioms SevenCycle.ThreeLoss.barrier
