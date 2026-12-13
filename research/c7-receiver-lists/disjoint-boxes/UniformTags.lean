import UniformFive

/-!
Adding a separating register to an arbitrary code. A surjective
restriction of the key to any selected positions gives equal fibers
on all assignments there, even for a nonlinear starting code.
-/
namespace SevenCycle.UniformTags
open Finset SevenCycle.UniformFive
noncomputable section
variable {A B J K : Type}

def Valid (C : Finset (J → L)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∀ j, near (x j - y j)) → x = y

def part (C : Finset (J → L)) (S : Finset J) (a : J → L) : Finset (J → L) := by
  classical
  exact C.filter (fun x => ∀ j ∈ S, x j = a j)

theorem mem_part {C : Finset (J → L)} {S : Finset J} {a x : J → L} :
    x ∈ part C S a ↔ x ∈ C ∧ ∀ j ∈ S, x j = a j := by
  classical
  simp only [part,mem_filter]

def Strength (C : Finset (J → L)) (t : ℕ) : Prop :=
  ∀ S : Finset J, S.card ≤ t → ∀ a b : J → L, (part C S a).card = (part C S b).card

def Covers (p : K → J → L) (t : ℕ) : Prop :=
  ∀ S : Finset J, S.card ≤ t → ∀ f : J → L, ∃ k, ∀ j ∈ S, p k j = f j

def Separates (p : K → A ⊕ B → L) : Prop :=
  ∀ s t, (∀ j : B, near (p s (.inr j) - p t (.inr j))) → s = t

def shifted (p : K → A ⊕ B → L) (x : A → L) (s : K) : A ⊕ B → L :=
  fun i => Sum.elim x (fun _ => 0) i + p s i

def liftCode [Fintype K] [Fintype A] [Fintype B] (C : Finset (A → L))
    (p : K → A ⊕ B → L) : Finset (A ⊕ B → L) :=
  (C ×ˢ univ).image (fun t => shifted p t.1 t.2)

theorem recover (p : K → A ⊕ B → L) (h : Separates p) (x y : A → L) (s t : K)
    (q : ∀ j, near (shifted p x s j - shifted p y t j)) :
    s = t ∧ ∀ j, near (x j - y j) := by
  have e : s = t := h _ _ (fun j => by simpa [shifted] using q (.inr j))
  refine ⟨e, fun j => ?_⟩
  simpa [shifted,e] using q (.inl j)

theorem lift_inj (p : K → A ⊕ B → L) (h : Separates p) :
    Function.Injective (fun t : (A → L) × K => shifted p t.1 t.2) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  change shifted p x s = shifted p y t at e
  have g := (recover p h x y s t (fun j => by rw [e]; exact Or.inl (sub_self _))).1
  subst t
  refine Prod.ext (funext (fun j => ?_)) rfl
  exact add_right_cancel (congrFun e (.inl j))

variable [Fintype K] [Fintype A] [Fintype B]

theorem size (C : Finset (A → L)) (p : K → A ⊕ B → L) (h : Separates p) :
    (liftCode C p).card = C.card * Fintype.card K := by
  rw [liftCode,card_image_of_injective _ (lift_inj p h),card_product,card_univ]

theorem valid {C : Finset (A → L)} (hc : Valid C)
    (p : K → A ⊕ B → L) (h : Separates p) : Valid (liftCode C p) := by
  intro w hw z hz g
  obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨y,t⟩,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,hn⟩ := recover p h x y s t g
  have e := hc x (mem_product.mp hx).1 y (mem_product.mp hy).1 hn
  subst y t
  rfl

theorem translate [Add K] (C : Finset (A → L)) (p : K → A ⊕ B → L)
    (hp : ∀ s t, p (s+t) = p s + p t) (w : A ⊕ B → L)
    (hw : w ∈ liftCode C p) (k : K) : w + p k ∈ liftCode C p := by
  obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨(x,s+k),mem_product.mpr ⟨(mem_product.mp hx).1,mem_univ _⟩,?_⟩
  ext j
  simp [shifted,hp,add_assoc]

theorem translate_le [Fintype J] (C : Finset (J → L)) (S : Finset J)
    (a b k : J → L) (stay : ∀ x ∈ C, x+k ∈ C)
    (match_on : ∀ j ∈ S, k j = b j - a j) :
    (part C S a).card ≤ (part C S b).card := by
  classical
  apply card_le_card_of_injOn (fun x => x+k)
  · intro x hx
    obtain ⟨h,g⟩ := mem_part.mp hx
    refine mem_part.mpr ⟨stay x h,fun j hj => ?_⟩
    simp [g j hj,match_on j hj]
  · exact fun _ _ _ _ e => add_right_cancel e

theorem uniform [Add K] (C : Finset (A → L)) (p : K → A ⊕ B → L)
    (hp : ∀ s t, p (s+t) = p s + p t) (t : ℕ) (hs : Covers p t) :
    Strength (liftCode C p) t := by
  intro S hS a b
  suffices ∀ u v, (part (liftCode C p) S u).card ≤ (part (liftCode C p) S v).card from
    le_antisymm (this a b) (this b a)
  intro u v
  obtain ⟨k,g⟩ := hs S hS (v-u)
  exact translate_le _ _ _ _ (p k) (fun w h => translate C p hp w h k) g

end

end SevenCycle.UniformTags

#print axioms SevenCycle.UniformTags.mem_part
#print axioms SevenCycle.UniformTags.recover
#print axioms SevenCycle.UniformTags.lift_inj
#print axioms SevenCycle.UniformTags.size
#print axioms SevenCycle.UniformTags.valid
#print axioms SevenCycle.UniformTags.translate
#print axioms SevenCycle.UniformTags.translate_le
#print axioms SevenCycle.UniformTags.uniform
