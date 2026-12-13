import Mathlib

/-!
Double counting translated triples. The identity keeps both free
shifts and applies even to real weights on an arbitrary finite
abelian group. No Fourier analysis is used.
-/
namespace SevenCycle.ThreeCollision
open Finset
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

def pair (f : G → ℝ) (x : G) := ∑ t, f t * f (t+x)
def tri (f : G → ℝ) (x y : G) := ∑ t, f t * f (t+x) * f (t+y)

theorem relative (f : G → ℝ) (t s u : G) :
    ∑ x, f (t+x) * f (s+(x+u)) = pair f (s-t+u) := by
  have w := Equiv.sum_comp (Equiv.addLeft t) (fun x => f x * f (x+(s-t+u)))
  apply Eq.trans _ w
  apply sum_congr rfl
  intro x _
  change f (t+x)*f (s+(x+u)) = f (t+x)*f (t+x+(s-t+u))
  rw [show s+(x+u) = t+x+(s-t+u) by abel]

omit [AddCommGroup G] in
theorem interchange (F : G → G → G → G → ℝ) :
    ∑ x, ∑ y, ∑ t, ∑ s, F x y t s = ∑ t, ∑ s, ∑ x, ∑ y, F x y t s := by
  rw [show ∑ x, ∑ y, ∑ t, ∑ s, F x y t s = ∑ x, ∑ t, ∑ y, ∑ s, F x y t s from
    sum_congr rfl (fun _ _ => sum_comm),sum_comm]
  apply sum_congr rfl
  intro t _
  rw [show ∑ x, ∑ y, ∑ s, F x y t s = ∑ x, ∑ s, ∑ y, F x y t s from
    sum_congr rfl (fun _ _ => sum_comm),sum_comm]

theorem difference (f w : G → ℝ) :
    ∑ t, ∑ s, f t * f s * w (s-t) = ∑ z, pair f z * w z := by
  simp only [pair,sum_mul]
  rw [sum_comm (f:=fun z t => f t * f (t+z) * w z)]
  apply sum_congr rfl
  intro t _
  symm
  have a := Equiv.sum_comp (Equiv.addLeft t) (fun s => f t * f s * w (s-t))
  apply Eq.trans _ a
  apply sum_congr rfl
  intro z _
  simp only [Equiv.coe_addLeft,add_sub_cancel_left]

theorem shifted (f : G → ℝ) (u v : G) :
    ∑ x, ∑ y, tri f x y * tri f (x+u) (y+v) =
      ∑ z, pair f z * pair f (z+u) * pair f (z+v) := by
  have e (x y t s : G) :
      f t * f (t+x) * f (t+y) * (f s * f (s+(x+u)) * f (s+(y+v))) =
        f t * f s * ((f (t+x) * f (s+(x+u))) * (f (t+y) * f (s+(y+v)))) := by ring
  simp only [tri,sum_mul_sum,e]
  rw [interchange,←show ∑ z, pair f z * (pair f (z+u) * pair f (z+v)) =
    ∑ z, pair f z * pair f (z+u) * pair f (z+v) by simp only [mul_assoc]]
  rw [←difference f (fun z => pair f (z+u) * pair f (z+v))]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  simp only [←mul_sum,←sum_mul,relative]

theorem energy (f : G → ℝ) :
    ∑ x, ∑ y, tri f x y ^ 2 = ∑ z, pair f z ^ 3 := by
  simpa only [add_zero,pow_succ,pow_zero,one_mul] using shifted f 0 0

end

end SevenCycle.ThreeCollision

#print axioms SevenCycle.ThreeCollision.relative
#print axioms SevenCycle.ThreeCollision.interchange
#print axioms SevenCycle.ThreeCollision.difference
#print axioms SevenCycle.ThreeCollision.shifted
#print axioms SevenCycle.ThreeCollision.energy
