import ThreeContract
import PairBalanced

/-!
Use the group of all coordinate permutations of a balanced word. Every
word of the same composition occurs with the same positive multiplicity.
The signed product kernel depends only on the relative permutation.
-/
namespace SevenCycle.ThreeOrbit
open Finset SevenCycle.PairSeed SevenCycle.PairBalanced SevenCycle.FlatProduct
  SevenCycle.ThreeSpace SevenCycle.ThreeKernel SevenCycle.ThreeContract SevenCycle.ThreePull
noncomputable section

abbrev Rot (n : ℕ) := Additive (Equiv.Perm (Fin n))

variable {n m : ℕ}

def turn (x : W n) (w : Rot n) : W n := fun i => x (w.toMul i)

theorem base (x : W n) : turn x 0 = x := rfl

theorem together (x : W n) (v w : Rot n) :
    turn x (v+w) = turn (turn x v) w := rfl

theorem invariant (x : W n) : Invariant (turn x) := by
  intro v w
  simp only [body,Pi.sub_apply,base]
  symm
  apply Fintype.prod_equiv w.toMul
  intro i
  change scaled (x (v.toMul i) - x (w.toMul i)) =
    scaled (x (v.toMul (w.toMul.symm (w.toMul i))) - x (w.toMul i))
  rw [Equiv.symm_apply_apply]

theorem same (x : W n) (w : Rot n) : freq (turn x w) = freq x := by
  funext a
  rw [freq,freq,card_filter,card_filter]
  exact Equiv.sum_comp w.toMul (fun i => if x i = a then (1:ℕ) else 0)

theorem cover (x y : W n) (h : freq x = freq y) :
    ∃ v, turn x v = y := by
  have e (a : Letter) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    simp only [Fintype.card_subtype]
    exact congrFun h.symm a
  let E (c : Letter) := Fintype.equivOfCardEq (e c)
  refine ⟨Additive.ofMul (Equiv.ofFiberEquiv (f:=y) (g:=x) E),?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map E i

def reps (x y : W n) := univ.filter (fun w => turn x w = y)
def times (x : W n) := (reps x x).card

theorem mem {x y : W n} {w : Rot n} : w ∈ reps x y ↔ turn x w = y := by
  simp [reps]

theorem repeats (x : W n) : 1 ≤ times x :=
  card_pos.mpr ⟨0,mem.mpr (base x)⟩

theorem equal (x y : W n) (h : freq x = freq y) :
    (reps x y).card = times x := by
  obtain ⟨v,rfl⟩ := cover x y h
  apply card_nbij' (fun w => w-v) (fun w => w+v)
  · intro w hw
    have e := mem.mp hw
    apply mem.mpr
    change turn x (w-v) = x
    rw [sub_eq_add_neg,together,e,←together,add_neg_cancel,base]
  · intro w hw
    have e := mem.mp hw
    apply mem.mpr
    rw [together,e]
  · intro w _
    exact sub_add_cancel _ _
  · intro w _
    exact add_sub_cancel_right _ _

theorem many (x : W n) : Fibers (turn x) (times x) := by
  intro y
  change (reps x y).card ≤ times x
  by_cases h : freq x = freq y
  · exact le_of_eq (equal x y h)
  have z : reps x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact h (by rw [←mem.mp hw,same])
  simp [z]

theorem in_class {x : W (7*m)} (hx : x ∈ balanced m) (v : Rot (7*m)) :
    turn x v ∈ balanced m :=
  mem_filter.mpr ⟨mem_univ _,(same x v).trans (mem_filter.mp hx).2⟩

theorem regular {x : W (7*m)} (hx : x ∈ balanced m) {y : W (7*m)} (hy : y ∈ balanced m) :
    (reps x y).card = times x :=
  equal x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem split {x : W (7*m)} (hx : x ∈ balanced m) :
    size (Rot (7*m)) = (balanced m).card * (times x : ℝ) := by
  have t := card_eq_sum_card_fiberwise (s:=(univ : Finset (Rot (7*m)))) (t:=balanced m)
    (f:=turn x) (by intro i _; exact in_class hx _)
  have e : Fintype.card (Rot (7*m)) = (balanced m).card * times x := by
    rw [←card_univ,t]
    apply Eq.trans _ (show (∑ _y ∈ balanced m, times x) = _ from by rw [sum_const,smul_eq_mul])
    exact sum_congr rfl (fun _ hy => regular hx hy)
  unfold size
  exact_mod_cast e

end

end SevenCycle.ThreeOrbit

#print axioms SevenCycle.ThreeOrbit.base
#print axioms SevenCycle.ThreeOrbit.together
#print axioms SevenCycle.ThreeOrbit.invariant
#print axioms SevenCycle.ThreeOrbit.same
#print axioms SevenCycle.ThreeOrbit.cover
#print axioms SevenCycle.ThreeOrbit.mem
#print axioms SevenCycle.ThreeOrbit.repeats
#print axioms SevenCycle.ThreeOrbit.equal
#print axioms SevenCycle.ThreeOrbit.many
#print axioms SevenCycle.ThreeOrbit.in_class
#print axioms SevenCycle.ThreeOrbit.regular
#print axioms SevenCycle.ThreeOrbit.split
