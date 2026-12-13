import ThreeEstimates

/-!
The unnormalized triangle law. It vanishes on collisions or forbidden
pairs and is unchanged by changing the distinguished vertex. Its rows
sum to a single constant times the prescribed difference weights.
-/
namespace SevenCycle.ThreeWeights
open Finset SevenCycle.ThreeSpace SevenCycle.ThreeLinear SevenCycle.ThreeEstimates
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W] {g v : W → ℝ} {L : ℝ}

def factor (v : W → ℝ) (x y : W) := 1 + v x + v y + v (x-y)
def tri (g v : W → ℝ) (x y : W) := g x * g y * g (x-y) * factor v x y

theorem flip (h : Balanced g v L) (x y : W) : tri g v x y = tri g v y x := by
  simp only [tri,factor,←neg_sub x y,h.data.symm,h.even]
  ring

theorem change_root (h : Balanced g v L) (x y : W) :
    tri g v (-x) (y-x) = tri g v x y := by
  unfold tri factor
  rw [ThreeLinear.neg_shift]
  simp only [←neg_sub x y,h.data.symm,h.even]
  ring

theorem zero (h : Balanced g v L) (x : W) : tri g v x 0 = 0 := by
  simp [tri,h.data.zero]

theorem diag (h : Balanced g v L) (x : W) : tri g v x x = 0 := by
  simp [tri,h.data.zero]

theorem range (h : Balanced g v L) (x y : W) :
    0 ≤ tri g v x y ∧ tri g v x y ≤ 6 * g x := by
  have a : 0 ≤ factor v x y ∧ factor v x y ≤ 3/2 := by
    unfold factor
    have e := abs_le.mp (h.small x)
    have f := abs_le.mp (h.small y)
    have k := abs_le.mp (h.small (x-y))
    constructor <;> linarith
  have e := h.data.nn x
  have f := h.data.nn y
  have k := h.data.nn (x-y)
  have l := a.1
  constructor
  · unfold tri; positivity
  calc
    _ ≤ g x * 2 * 2 * (3/2) := by
      unfold tri
      gcongr <;> first | apply h.data.bound | exact a.2
    _ = _ := by ring

theorem row (h : Balanced g v L) (x : W) :
    ∑ y, tri g v x y = (size W - 2*bias g) * g x := by
  have eq (y : W) : tri g v x y =
      (g x*(1+v x))*(g (x-y)*g y) + g x*(g (x-y)*wt g v y) +
        g x*(g y*(g (x-y)*v (x-y))) := by
    unfold tri factor wt
    ring
  simp only [eq,sum_add_distrib,←mul_sum]
  change (g x*(1+v x))*conv g g x + g x*conv g (wt g v) x +
    g x*(∑ y, g y* wt g v (x-y)) = _
  rw [other_side h.data (wt g v) x]
  linear_combination g x * (h.eq x) + g x * (expand h.data x)

end

end SevenCycle.ThreeWeights

#print axioms SevenCycle.ThreeWeights.flip
#print axioms SevenCycle.ThreeWeights.change_root
#print axioms SevenCycle.ThreeWeights.zero
#print axioms SevenCycle.ThreeWeights.diag
#print axioms SevenCycle.ThreeWeights.range
#print axioms SevenCycle.ThreeWeights.row
