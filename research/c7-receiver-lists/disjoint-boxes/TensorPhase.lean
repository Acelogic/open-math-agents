import Mathlib

/-!
A three-state walk for the seven-cycle. The local state is a nonzero
vector of the binary plane. A near letter change rotates the three
vectors. A far change kills one and sends the other two to phase zero.
The transmitted vector has six entries.
-/

namespace SevenCycle.TensorPhase
open Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Phase := ZMod 3
abbrev Letter := ZMod 7
abbrev Port := Fin 6
def legal (d : Letter) (a : Phase) : Prop :=
  d = 0 ∨ d = 1 ∨ d = -1 ∨ a ≠ 0
instance (d : Letter) (a : Phase) : Decidable (legal d a) := by
  unfold legal
  infer_instance

def advance (d : Letter) (a : Phase) : Phase :=
  if d = 0 then a else if d = 1 then a+1 else if d = -1 then a-1 else 0

def low (x : Letter) (v : Port) : Bit :=
  if (v.val : Letter) = x ∨ (v.val : Letter) = x-1 then 1 else 0

def high (x : Letter) (v : Port) : Bit :=
  if (v.val : Letter) = x then 0 else 1

def put (x : Letter) (a : Phase) (v : Port) : Bit :=
  if a = 0 then low x v else if a = 1 then high x v else high x v + low x v

def readAt (y : Letter) (v : Port) : Bit :=
  if y = 6 ∨ (v.val : Letter) = y then 1 else 0

def test (y : Letter) (b : Phase) (v : Port) : Bit :=
  if b = 0 then readAt y v + readAt (y-1) v else
  if b = 1 then readAt y v else readAt (y-1) v

def reset (y : Letter) (v w : Port) : Bit :=
  put y 0 v * test y 1 w + put y 1 v * test y 0 w

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem local_test : ∀ (x y : Letter) (a b : Phase),
    ∑ w, test y b w * put x a w =
      if legal (y-x) a then (if advance (y-x) a = b then 0 else 1) else 0 := by
  decide

theorem local_reset (x y : Letter) (a : Phase) (v : Port) :
    ∑ w, reset y v w * put x a w =
      if legal (y-x) a then put y (advance (y-x) a) v else 0 := by
  simp only [reset,add_mul,mul_assoc,sum_add_distrib,← mul_sum,local_test]
  by_cases h : legal (y-x) a
  · rw [if_pos h,if_pos h,if_pos h]
    have aux : ∀ b : Phase, b = 0 ∨ b = 1 ∨ b = 2 := by decide
    rcases aux (advance (y-x) a) with g|g|g <;> rw [g] <;>
      simp [put, show (2:Phase) ≠ 0 by decide, show (2:Phase) ≠ 1 by decide, add_comm]
  · simp [h]

end

end SevenCycle.TensorPhase

#print axioms SevenCycle.TensorPhase.local_test
#print axioms SevenCycle.TensorPhase.local_reset
