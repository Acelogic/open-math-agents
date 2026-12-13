import Mathlib

/-!
Real sums on a finite additive group. The scale is counting measure.
A bound on the centered convolution will control both interpolation
and the positive semidefinite tests at three points.
-/
namespace SevenCycle.ThreeSpace
open Finset
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W]

def size (W : Type) [Fintype W] : ℝ := Fintype.card W
def en (v : W → ℝ) := ∑ x, (v x)^2
def ip (u v : W → ℝ) := ∑ x, u x * v x
def conv (f v : W → ℝ) (x : W) := ∑ y, f (x-y) * v y
def deficit (g : W → ℝ) (x : W) := 1 - g x
def weight (g v : W → ℝ) := ∑ x, g x * (v x)^2
def wt (g v : W → ℝ) (x : W) := g x * v x
def mass (g v : W → ℝ) := ∑ x, g x * |v x|

omit [AddGroup W] in
theorem en_nn (v : W → ℝ) : 0 ≤ en v := sum_nonneg (fun _ _ => sq_nonneg _)

theorem size_pos (W : Type) [AddGroup W] [Fintype W] : 0 < size W := by
  unfold size
  exact_mod_cast Fintype.card_pos

omit [AddGroup W] in
theorem cs (u v : W → ℝ) : ip u v ^ 2 ≤ en u * en v :=
  sum_mul_sq_le_sq_mul_sq univ u v

omit [AddGroup W] in
theorem ip_flip (u v : W → ℝ) : ip u v = ip v u := by
  simp only [ip,mul_comm]

omit [AddGroup W] in
theorem mass_bound (g v : W → ℝ) : mass g v ^ 2 ≤ size W * en (wt g v) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : W => (1:ℝ)) (fun x => g x * |v x|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_pow,sq_abs] at h
  simpa only [size,en,mass,wt,mul_pow] using h

theorem conv_flip {f : W → ℝ} (h : ∀ x, f (-x) = f x) (u v : W → ℝ) :
    ip u (conv f v) = ip v (conv f u) := by
  simp only [ip,conv,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [←neg_sub x y,h]
  ring

theorem zero_mean (g u : W → ℝ) (x : W) :
    conv g u x = (∑ y, u y) - conv (deficit g) u x := by
  simp only [conv,deficit,sub_mul,one_mul,sum_sub_distrib,sub_sub_cancel]

theorem ip_center (g v : W → ℝ) :
    ip v (conv g v) = (∑ y, v y)^2 - ip v (conv (deficit g) v) := by
  simp only [ip,zero_mean g v,mul_sub,sum_sub_distrib,←sum_mul,sq]

theorem conv_const (f : W → ℝ) (x : W) : ∑ y, f (x-y) = ∑ y, f y :=
  (Equiv.subLeft x).sum_comp f

theorem square_shift (f : W → ℝ) (x : W) : ∑ y, f (x-y)^2 = en f :=
  (Equiv.subLeft x).sum_comp (fun y => f y ^ 2)

theorem point (u : W → ℝ) (x : W) : |conv u u x| ≤ en u := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun y => u (x-y)) u
  rw [square_shift] at h
  apply le_of_sq_le_sq _ (en_nn u)
  rw [sq_abs,sq (en _)]
  exact h

def bias (g : W → ℝ) := ∑ x, deficit g x

structure Setup (g : W → ℝ) (L : ℝ) : Prop where
  symm : ∀ x, g (-x) = g x
  nn : ∀ x, 0 ≤ g x
  bound : ∀ x, g x ≤ 2
  zero : g 0 = 0
  large : 1 ≤ L
  small : 1000*L ≤ size W
  total : bias g ≤ L
  spread : en (deficit g) ≤ size W / 1000
  contract : ∀ v, en (conv (deficit g) v) ≤ L^2 * en v

variable {g : W → ℝ} {L : ℝ}

theorem wt_nn (h : Setup g L) (v : W → ℝ) : 0 ≤ weight g v :=
  sum_nonneg fun x _ => mul_nonneg (h.nn x) (sq_nonneg _)

theorem wt_bound (h : Setup g L) (v : W → ℝ) : en (wt g v) ≤ 2 * weight g v := by
  rw [weight,mul_sum]
  apply sum_le_sum
  intro x _
  rw [wt,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h.nn x,h.bound x]) (sq_nonneg _)

theorem rows (_h : Setup g L) : ∑ x, g x = size W - bias g := by
  simp only [size,bias,deficit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  ring

theorem quad (h : Setup g L) (u v : W → ℝ) (hvu : en u ≤ en v) :
    |ip u (conv (deficit g) v)| ≤ L * en v := by
  have l : 0 ≤ L := by linarith [h.large]
  apply le_of_sq_le_sq _ (mul_nonneg l (en_nn _))
  rw [sq_abs,mul_pow,sq (en _)]
  apply le_trans (cs u _)
  calc
    _ ≤ en v * (L^2 * en v) :=
      mul_le_mul hvu (h.contract v) (en_nn _) (en_nn _)
    _ = _ := by ring

theorem below (h : Setup g L) (v : W → ℝ) : -L * en v ≤ ip v (conv g v) := by
  rw [ip_center]
  linarith [sq_nonneg (∑ y, v y),(abs_le.mp (quad h v v le_rfl)).2]

end

end SevenCycle.ThreeSpace

#print axioms SevenCycle.ThreeSpace.en_nn
#print axioms SevenCycle.ThreeSpace.size_pos
#print axioms SevenCycle.ThreeSpace.cs
#print axioms SevenCycle.ThreeSpace.ip_flip
#print axioms SevenCycle.ThreeSpace.mass_bound
#print axioms SevenCycle.ThreeSpace.conv_flip
#print axioms SevenCycle.ThreeSpace.zero_mean
#print axioms SevenCycle.ThreeSpace.ip_center
#print axioms SevenCycle.ThreeSpace.conv_const
#print axioms SevenCycle.ThreeSpace.square_shift
#print axioms SevenCycle.ThreeSpace.point
#print axioms SevenCycle.ThreeSpace.wt_nn
#print axioms SevenCycle.ThreeSpace.wt_bound
#print axioms SevenCycle.ThreeSpace.rows
#print axioms SevenCycle.ThreeSpace.quad
#print axioms SevenCycle.ThreeSpace.below
