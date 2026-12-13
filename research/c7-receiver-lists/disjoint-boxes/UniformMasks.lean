import UniformTags

/-!
An explicit family of linear masks with two independent distinguished
blocks. Each extra five-symbol block multiplies the available number of
old positions by seven. No algebraic property of the old code is required.
-/
namespace SevenCycle.UniformMasks
open Finset SevenCycle.UniformFive SevenCycle.UniformTags
noncomputable section
variable {A J : Type}
abbrev Slot (J : Type) := Option (Option J)
abbrev Key (J : Type) := Slot J → Msg
abbrev Tag (J : Type) := Slot J × I

theorem spot (i : I) (x : L) : ∃ t, encode t i = x := by
  have : ∃ j : I, i ≠ j := by
    by_cases h : i = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨j,h⟩ := this
  obtain ⟨t,h,_⟩ := any_pair i j h x 0
  exact ⟨t,h⟩

theorem tag_pair (u v : Tag J) (h : u ≠ v) (a b : L) :
    ∃ s : Key J, encode (s u.1) u.2 = a ∧ encode (s v.1) v.2 = b := by
  classical
  by_cases he : u.1 = v.1
  · have ne : u.2 ≠ v.2 := fun eq => h (Prod.ext he eq)
    obtain ⟨t,ha,hb⟩ := any_pair _ _ ne a b
    exact ⟨fun _ => t,ha,hb⟩
  obtain ⟨x,hx⟩ := spot u.2 a
  obtain ⟨y,hy⟩ := spot v.2 b
  refine ⟨fun t => if t = u.1 then x else y,?_⟩
  simp [Ne.symm he,hx,hy]

variable [Fintype J]

def offset (v : J → L) (s : Key J) : L :=
  (s none).1 + (s (some none)).1 + ∑ j, v j * (s (some (some j))).1

def masks (v : A → J → L) (s : Key J) : A ⊕ Tag J → L :=
  Sum.elim (fun i => offset (v i) s) (fun u => encode (s u.1) u.2)

theorem offset_add (v : J → L) (s t : Key J) :
    offset v (s+t) = offset v s + offset v t := by
  simp [offset,mul_add,sum_add_distrib]
  abel

theorem masks_add (v : A → J → L) (s t : Key J) :
    masks v (s+t) = masks v s + masks v t := by
  ext j
  cases j <;> simp [masks,offset_add,add_encode]

theorem tag_separation (v : A → J → L) : Separates (masks v) := by
  intro s t h
  ext1 j
  apply first_three
  apply separated
  · exact mem_image.mpr ⟨s j,mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨t j,mem_univ _,rfl⟩
  · exact fun k => h (j,k)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem old_pair (u v : J → L) (h : u ≠ v) (a b : L) :
    ∃ s : Key J, offset u s = a ∧ offset v s = b := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let z := (a-b)/(u i-v i)
  have eq : (u i-v i)*z = a-b := mul_div_cancel₀ _ (sub_ne_zero.mpr hi)
  let s : Key J
    | none => (a-u i*z,0,0)
    | some none => (0,0,0)
    | some (some j) => (if i=j then z else 0,0,0)
  refine ⟨s,?_⟩
  have hs (w : J → L) : offset w s = (a-u i*z)+w i*z := by
    simp [offset,s,mul_ite]
  rw [hs,hs]
  constructor
  · abel
  · linear_combination -eq

theorem mixed_pair (v : J → L) (u : Tag J) (a b : L) :
    ∃ s : Key J, offset v s = a ∧ encode (s u.1) u.2 = b := by
  obtain ⟨t,ht⟩ := spot u.2 b
  let w : Key J := fun _ => t
  have choose : ∃ z : Key J, offset v z = a - offset v w ∧ z u.1 = 0 := by
    by_cases hu : u.1 = none
    · let z : Key J
        | some none => (a-offset v w,0,0)
        | _ => 0
      exact ⟨z,by simp [offset,z,w],by simp [hu,z]⟩
    · let z : Key J
        | none => (a-offset v w,0,0)
        | some _ => 0
      refine ⟨z,by simp [offset,z,w],?_⟩
      cases he : u.1 with
      | none => exact (hu he).elim
      | some _ => rfl
  obtain ⟨z,hz,hzu⟩ := choose
  refine ⟨w+z,?_,?_⟩
  · rw [offset_add,hz]
    abel
  · rw [Pi.add_apply,hzu,add_zero]
    exact ht

theorem onto (v : A → J → L) (hv : Function.Injective v) (u w : A ⊕ Tag J)
    (h : u ≠ w) (a b : L) : ∃ s, masks v s u = a ∧ masks v s w = b := by
  rcases u with i|x <;> rcases w with j|y
  · exact old_pair (v i) (v j) (fun e => h (congrArg Sum.inl (hv e))) a b
  · exact mixed_pair (v i) y a b
  · obtain ⟨s,hb,ha⟩ := mixed_pair (v j) x b a
    exact ⟨s,ha,hb⟩
  · exact tag_pair x y (fun e => h (congrArg Sum.inr e)) a b


theorem covers [Fintype A] (v : A → J → L) (hv : Function.Injective v) :
    Covers (masks v) 2 := by
  classical
  intro S h f
  have b : 2 ≤ (univ : Finset (A ⊕ Tag J)).card := by
    rw [card_univ,Fintype.card_sum,Fintype.card_prod]
    simp [Slot,I]
    omega
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) h b
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp sz
  obtain ⟨s,ha,hb⟩ := onto v hv i j hij (f i) (f j)
  refine ⟨s,fun k hk => ?_⟩
  have t := st hk
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact ha
  · exact hb

theorem log_lift [Fintype A] (C : Finset (A → L)) (hc : Valid C)
    (r : ℕ) (length : Fintype.card A ≤ 7^r) :
    ∃ D : Finset (A ⊕ Tag (Fin r) → L), Valid D ∧ Strength D 2 ∧
      D.card = C.card * 343^(r+2) := by
  have le : Fintype.card A ≤ Fintype.card (Fin r → L) := by
    simpa [L,Fintype.card_fun,ZMod.card] using length
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨liftCode C (masks v),valid hc _ (tag_separation v),
    uniform C _ (masks_add v) 2 (covers v v.injective),?_⟩
  rw [size _ _ (tag_separation v)]
  simp [Key,Slot,Msg,L,ZMod.card]

theorem length_lift [Fintype A] (r : ℕ) :
    Fintype.card (A ⊕ Tag (Fin r)) = Fintype.card A + 5*(r+2) := by
  simp [Tag,Slot,I,mul_comm]

end

end SevenCycle.UniformMasks

#print axioms SevenCycle.UniformMasks.spot
#print axioms SevenCycle.UniformMasks.tag_pair
#print axioms SevenCycle.UniformMasks.offset_add
#print axioms SevenCycle.UniformMasks.masks_add
#print axioms SevenCycle.UniformMasks.tag_separation
#print axioms SevenCycle.UniformMasks.old_pair
#print axioms SevenCycle.UniformMasks.mixed_pair
#print axioms SevenCycle.UniformMasks.onto
#print axioms SevenCycle.UniformMasks.covers
#print axioms SevenCycle.UniformMasks.log_lift
#print axioms SevenCycle.UniformMasks.length_lift
