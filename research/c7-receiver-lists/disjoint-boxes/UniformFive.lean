import Mathlib

/-!
A five-letter code whose projection on any two coordinates is uniform.
The construction and its cardinality have no enumeration assumptions.
-/
namespace SevenCycle.UniformFive
open Finset
noncomputable section

abbrev L := ZMod 7
abbrev I := Fin 5
abbrev W := I → L
abbrev Msg := L × L × L

def near (a : L) : Prop := a = 0 ∨ a = 1 ∨ a = -1
instance (a : L) : Decidable (near a) := by unfold near; infer_instance

def Code (C : Finset W) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∀ i, near (x i - y i)) → x = y

def cell (C : Finset W) (i j : I) (a b : L) : Finset W :=
  C.filter (fun x => x i = a ∧ x j = b)

def Uniform (C : Finset W) (k : ℕ) : Prop :=
  ∀ i j : I, i ≠ j → ∀ a b : L, (cell C i j a b).card = k

def encode (t : Msg) : W :=
  ![t.1, t.2.1, t.2.2, t.1 + t.2.1 + 3*t.2.2, 2*t.1 + 4*t.2.1 + t.2.2]

def exampleCode : Finset W := univ.image encode

theorem first_three : Function.Injective encode := by
  intro x y h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

theorem size_example : exampleCode.card = 343 := by
  rw [exampleCode,card_image_of_injective _ first_three,card_univ]
  norm_num [Fintype.card_prod, ZMod.card, L, Msg]

theorem add_encode (x y : Msg) : encode (x+y) = encode x + encode y := by
  ext i
  fin_cases i <;> simp [encode] <;> ring

set_option maxHeartbeats 1200000 in
theorem obstruction : ∀ a b c : L, near a → near b → near c →
    near (a+b+3*c) → near (2*a+4*b+c) → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide

theorem separated : Code exampleCode := by
  intro x hx y hy h
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  simp [encode] at a b c d e
  obtain ⟨p,q,r⟩ := obstruction (u.1-v.1) (u.2.1-v.2.1) (u.2.2-v.2.2) a b c
    (by convert d using 1; ring) (by convert e using 1; ring)
  have g : u = v := Prod.ext (sub_eq_zero.mp p)
    (Prod.ext (sub_eq_zero.mp q) (sub_eq_zero.mp r))
  rw [g]


def witness : I → I → Msg :=
  ![![(0,0,0), (1,0,0), (1,0,0), (1,0,2), (1,0,5)],
    ![(0,1,0), (0,0,0), (0,1,0), (0,1,2), (0,1,3)],
    ![(0,0,1), (0,0,1), (0,0,0), (0,4,1), (0,5,1)],
    ![(0,0,5), (0,0,5), (0,1,0), (0,0,0), (0,5,1)],
    ![(0,0,1), (0,0,1), (0,2,0), (0,6,5), (0,0,0)]]

theorem two_slots : ∀ i j : I, i ≠ j →
    encode (witness i j) i = 1 ∧ encode (witness i j) j = 0 := by
  decide

def dilate (a : L) (t : Msg) : Msg := (a*t.1, a*t.2.1, a*t.2.2)

theorem dilate_encode (a : L) (t : Msg) (i : I) :
    encode (dilate a t) i = a * encode t i := by
  fin_cases i <;> simp [encode, dilate] <;> ring

theorem any_pair (i j : I) (h : i ≠ j) (a b : L) :
    ∃ t, encode t i = a ∧ encode t j = b := by
  obtain ⟨p,q⟩ := two_slots i j h
  obtain ⟨r,s⟩ := two_slots j i h.symm
  refine ⟨dilate a (witness i j) + dilate b (witness j i), ?_⟩
  simp [add_encode, dilate_encode, p,q,r,s]

theorem closed_translate {x : W} (hx : x ∈ exampleCode) (t : Msg) :
    x + encode t ∈ exampleCode := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨u+t, mem_univ _, add_encode u t⟩

theorem cells_equal (i j : I) (h : i ≠ j) (a b c d : L) :
    (cell exampleCode i j a b).card = (cell exampleCode i j c d).card := by
  obtain ⟨t,ht,ht'⟩ := any_pair i j h (c-a) (d-b)
  refine card_bij (fun x _ => x + encode t) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hi,hj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨closed_translate hx t, by simp [hi,ht], by simp [hj,ht']⟩
  · intro _ _ _ _ he
    exact add_right_cancel he
  · intro y hy
    obtain ⟨hy,hi,hj⟩ := mem_filter.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    have e : encode (u-t) + encode t = encode u := by rw [← add_encode,sub_add_cancel]
    refine ⟨encode (u-t), ?_, e⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨u-t, mem_univ _,rfl⟩, ?_, ?_⟩
    · rw [← e,Pi.add_apply,ht] at hi
      exact add_right_cancel (hi.trans (show c = a + (c-a) by abel))
    · rw [← e,Pi.add_apply,ht'] at hj
      exact add_right_cancel (hj.trans (show d = b + (d-b) by abel))

theorem split_pair (C : Finset W) (i j : I) :
    C.card = ∑ p : L × L, (cell C i j p.1 p.2).card := by
  have hh : Set.MapsTo (fun x : W => (x i,x j)) (C : Set W)
      (↑(univ : Finset (L × L))) := fun _ _ => mem_univ _
  simpa [cell,Prod.ext_iff] using card_eq_sum_card_fiberwise hh

theorem constant_cell (C : Finset W) (i j : I) (k : ℕ)
    (hh : ∀ a b, (cell C i j a b).card = k) : C.card = 49*k := by
  rw [split_pair C i j]
  simp [hh,Fintype.card_prod,ZMod.card,L]

theorem example_uniform : Uniform exampleCode 7 := by
  intro i j h a b
  have e := constant_cell exampleCode i j (cell exampleCode i j a b).card
    (fun c d => cells_equal i j h c d a b)
  rw [size_example] at e
  omega

theorem attained : ∃ C, Code C ∧ Uniform C 7 ∧ C.card = 343 :=
  ⟨exampleCode,separated,example_uniform,size_example⟩

theorem uniform_multiple {C : Finset W} {k : ℕ} (h : Uniform C k) :
    C.card = 49*k := constant_cell C 0 1 k (h 0 1 (by decide))

theorem upper_given_exclusion
    (bound : ∀ C : Finset W, Code C → C.card ≤ 392)
    (excluded : ∀ C : Finset W, Code C → Uniform C 8 → False)
    {C : Finset W} {k : ℕ} (hc : Code C) (hu : Uniform C k) : C.card ≤ 343 := by
  have b := bound C hc
  have m := uniform_multiple hu
  by_contra hf
  have e : k = 8 := by omega
  exact excluded C hc (e ▸ hu)

end

end SevenCycle.UniformFive

#print axioms SevenCycle.UniformFive.first_three
#print axioms SevenCycle.UniformFive.size_example
#print axioms SevenCycle.UniformFive.add_encode
#print axioms SevenCycle.UniformFive.obstruction
#print axioms SevenCycle.UniformFive.separated
#print axioms SevenCycle.UniformFive.two_slots
#print axioms SevenCycle.UniformFive.dilate_encode
#print axioms SevenCycle.UniformFive.any_pair
#print axioms SevenCycle.UniformFive.closed_translate
#print axioms SevenCycle.UniformFive.cells_equal
#print axioms SevenCycle.UniformFive.split_pair
#print axioms SevenCycle.UniformFive.constant_cell
#print axioms SevenCycle.UniformFive.example_uniform
#print axioms SevenCycle.UniformFive.attained
#print axioms SevenCycle.UniformFive.uniform_multiple
#print axioms SevenCycle.UniformFive.upper_given_exclusion
