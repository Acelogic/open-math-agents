import Mathlib

/-!
Two layers of side information on the seven-cycle.

The high receiver knows both layers at adjacent vertices. The low
receiver also knows the high layer everywhere. The sharp alphabet size
for a noiseless broadcast of both layers is q^6 for symbols in any finite
abelian group with q elements. No linearity is required for the lower bound.
-/

namespace SevenCycle.TensorLayers
open Finset
noncomputable section

abbrev I := ZMod 7
abbrev Six := {i : I // i ≠ 6}
abbrev Three := {i : I // i = 0 ∨ i = 2 ∨ i = 4}
abbrev Vec (A : Type) := I → A

variable {A : Type} [AddCommGroup A]

def turn (x : Vec A) (i : I) : A :=
  x (i+1) - x (i+2) + x (i+3) - x (i+4) + x (i+5) - x (i+6)

def packet (x y : Vec A) (i : I) : A :=
  turn x i + y i - y (i+1)

def send (x y : Vec A) : Six → A := fun i => packet x y i

theorem shift_sum (x : Vec A) (t : I) : ∑ i, x (i+t) = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight t) x

theorem total (x y : Vec A) : ∑ i, packet x y i = 0 := by
  simp only [packet, turn, sum_add_distrib, sum_sub_distrib, shift_sum]
  abel

theorem restore {x y z w : Vec A} (e : send x y = send z w) :
    packet x y = packet z w := by
  have he (i : I) (hi : i ≠ 6) : packet x y i = packet z w i :=
    congrFun e ⟨i, hi⟩
  funext i
  by_cases h : i = 6
  · subst i
    have aux : ∑ i ∈ (univ.erase (6 : I)), packet x y i =
        ∑ i ∈ (univ.erase (6 : I)), packet z w i :=
      sum_congr rfl fun j hj => he j (mem_erase.mp hj).1
    have t := (total x y).trans (total z w).symm
    rw [← add_sum_erase _ _ (mem_univ (6 : I)), ← add_sum_erase _ (packet z w)
      (mem_univ (6 : I)), aux] at t
    exact add_right_cancel t
  · exact he i h

theorem pair (x y : Vec A) (i : I) :
    packet x y i + packet x y (i-1) = x i - x (i-1) + y (i-1) - y (i+1) := by
  have ids : ∀ j : I, j-1+1 = j ∧ j-1+2 = j+1 ∧ j-1+3 = j+2 ∧
      j-1+4 = j+3 ∧ j-1+5 = j+4 ∧ j-1+6 = j+5 ∧ j+6 = j-1 := by decide
  obtain ⟨a,b,c,d,e,f,g⟩ := ids i
  simp only [packet, turn, a,b,c,d,e,f,g]
  abel

def Agree (x y : Vec A) (i : I) : Prop :=
  x (i-1) = y (i-1) ∧ x (i+1) = y (i+1)

variable {B : Type}

def Valid (f : Vec A → Vec A → B) : Prop :=
  ∀ (x y z w : Vec A), f x y = f z w → ∀ i : I, Agree y w i →
    (Agree x z i → x i = z i) ∧ (x = z → y i = w i)

theorem works : Valid (send (A:=A)) := by
  intro x y z w h i hy
  have e := restore h
  constructor
  · intro hx
    have t := pair x y i
    rw [e, pair, hx.1, hy.1, hy.2] at t
    simp only [sub_eq_add_neg] at t
    exact add_right_cancel (add_right_cancel (add_right_cancel t.symm))
  · intro hx
    subst z
    have t := congrFun e i
    simp only [packet, hy.2] at t
    simp only [sub_eq_add_neg] at t
    exact add_left_cancel (add_right_cancel t)

theorem size_six : Fintype.card Six = 6 := by decide
theorem size_three : Fintype.card Three = 3 := by decide

def insertThree (v : Three → A) (i : I) : A :=
  if h : i = 0 ∨ i = 2 ∨ i = 4 then v ⟨i,h⟩ else 0

theorem untouched (v w : Three → A) (i : Three) :
    Agree (insertThree v) (insertThree w) i := by
  have h : ∀ j : Three, ¬ ((j:I)-1 = 0 ∨ (j:I)-1 = 2 ∨ (j:I)-1 = 4) ∧
      ¬ ((j:I)+1 = 0 ∨ (j:I)+1 = 2 ∨ (j:I)+1 = 4) := by decide
  simp [Agree, insertThree, (h i).1, (h i).2]

theorem at_three (v : Three → A) (i : Three) : insertThree v i = v i := by
  simp [insertThree, i.property]

theorem six_symbols [Fintype A] [Fintype B] (f : Vec A → Vec A → B) (hf : Valid f) :
    Fintype.card A ^ 6 ≤ Fintype.card B := by
  let g : ((Three → A) × (Three → A)) → B := fun t => f (insertThree t.1) (insertThree t.2)
  have hg : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    have t := hf (insertThree x) (insertThree y) (insertThree z) (insertThree w) h
    have hz : x = z := by
      funext i
      simpa only [at_three] using (t i (untouched y w i)).1 (untouched x z i)
    subst z
    have hw : y = w := by
      funext i
      simpa only [at_three] using (t i (untouched y w i)).2 rfl
    rw [hw]
  have t := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_fun, size_three, ← pow_add] at t
  exact t

theorem code_size {A : Type} [Fintype A] : Fintype.card (Six → A) = Fintype.card A ^ 6 := by
  rw [Fintype.card_fun, size_six]

end

end SevenCycle.TensorLayers

#print axioms SevenCycle.TensorLayers.shift_sum
#print axioms SevenCycle.TensorLayers.total
#print axioms SevenCycle.TensorLayers.restore
#print axioms SevenCycle.TensorLayers.pair
#print axioms SevenCycle.TensorLayers.works
#print axioms SevenCycle.TensorLayers.size_six
#print axioms SevenCycle.TensorLayers.size_three
#print axioms SevenCycle.TensorLayers.untouched
#print axioms SevenCycle.TensorLayers.at_three
#print axioms SevenCycle.TensorLayers.six_symbols
#print axioms SevenCycle.TensorLayers.code_size
