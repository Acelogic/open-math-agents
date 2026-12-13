import ThreeSmall

/-!
Subtract all the triple slices belonging to a block of mutually
exclusive copies at once. Subtracting each separately is weaker.
-/
namespace SevenCycle.ThreeBlock
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace SevenCycle.ThreeQuad
  SevenCycle.ThreeForm SevenCycle.ThreeMoment
noncomputable section
variable {W V I : Type} [Fintype W] {r : W → Words I} {M : ℝ}
  {X : W → W → ℝ} {Y : W → W → W → ℝ} {k : ℕ}

def total (S : Finset W) (Y : W → W → W → ℝ) (y z : W) := ∑ x ∈ S, Y x y z

theorem sum_forms (S : Finset W) (Y : W → W → W → ℝ) (u : W → ℝ) :
    form (total S Y) u = ∑ x ∈ S, form (Y x) u := by
  simp only [form,total,mul_sum,sum_mul]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem ends (h : Core r M X Y) (S : Finset W)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → X x y = 0) (x : W) (hx : x ∈ S) (y : W) :
    total S Y y x = X y x := by
  rw [total,sum_eq_single_of_mem x hx]
  · rw [h.sy,repeat_first h,h.sx]
  intro z hz e
  rw [h.sy]
  exact h.off _ _ _ (hs _ hz _ hx e)

theorem remove (h : Sparse r M X Y k) (hk : 1 ≤ k)
    (S : Finset W) (hc : S.card = k)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → X x y = 0) :
    (Matrix.of (fun y z => X y z - total S Y y z)).PosSemidef := by
  classical
  let R := fun y z => X y z - total S Y y z
  have eq (x y : W) : R x y = R y x := by
    simp only [R,total,h.sx x y,h.sy _ x y]
  apply positive eq
  intro u
  let w := fun y => if y ∈ S then ∑ z, X y z * u z else 0
  have hw (y : W) : ∑ z, R y z * w z = 0 := by
    apply sum_eq_zero
    intro z _
    by_cases hz : z ∈ S
    · rw [show R y z = 0 by simp [R,ends h.toCore S hs z hz],zero_mul]
    · simp [w,hz]
  let v := fun x => u x - 1 * w x
  have hz (x : W) (hx : x ∈ S) : ∑ y, X x y * v y = 0 := by
    simp only [v,one_mul,mul_sub,sum_sub_distrib]
    rw [sum_eq_single x (s:=univ) (f:=fun y => X x y * w y)]
    · simp [h.diag x,w,hx]
    · intro y _ ne
      by_cases hy : y ∈ S
      · rw [hs x hx y hy (Ne.symm ne),zero_mul]
      · simp [w,hy]
    · simp
  have q : (k:ℝ) * form (total S Y) v ≤ k * form X v := by
    rw [sum_forms,mul_sum]
    calc
      _ ≤ ∑ _x ∈ S, form X v :=
        sum_le_sum fun x hx => (h.single x v (hz x hx)).trans (h.basis v)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
  rw [←killed eq w hw u 1]
  change 0 ≤ form (fun y z => X y z - total S Y y z) v
  rw [ThreeForm.diff,sub_nonneg]
  exact le_of_mul_le_mul_left q (by exact_mod_cast (show 0 < k from hk))

end

end SevenCycle.ThreeBlock

#print axioms SevenCycle.ThreeBlock.sum_forms
#print axioms SevenCycle.ThreeBlock.ends
#print axioms SevenCycle.ThreeBlock.remove
