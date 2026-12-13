import PhaseGrid

/-!
Application to actual disjoint binary output boxes. Every grid through a
retained output, choosing three nonconsecutive letters on each coordinate,
has a projection onto more than t coordinates realized by distinct messages.
-/
namespace SevenCycle.PhaseOutputs
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseGrid
noncomputable section
variable {I X : Type}
abbrev Switch (I : Type) := I → Fin 2

def near (x y : L) := x = y ∨ x = y+1 ∨ y = x+1
def Code (c : X → Point I) := ∀ x y, (∀ i, near (c x i) (c y i)) → x = y
def symbol (x : L) (b : Fin 2) := x + (b.val : L)
def send (c : X → Point I) (p : X × Switch I) : Point I :=
  fun i => symbol (c p.1 i) (p.2 i)

theorem coincidence : ∀ (x y : L) (a b : Fin 2), symbol x a = symbol y b → near x y := by
  unfold near
  decide

theorem different : ∀ (x : L) (a b : Fin 2), symbol x a = symbol x b → a = b := by decide

theorem injective {c : X → Point I} (h : Code c) : Function.Injective (send c) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  have w := h x y (fun i => coincidence _ _ (a i) (b i) (congrFun e i))
  subst y
  exact Prod.ext rfl (funext fun i => different (c x i) _ _ (congrFun e i))

abbrev Choices (I : Type) := I → Fin 3 → L
def spaced (A : Choices I) :=
  ∀ i j k x a b, A i j = symbol x a → A i k = symbol x b → j = k

def triple (x : Point I) : Choices I := fun i j => x i + 2 * (j.val : L)
def cells (A : Choices I) : Grid I := fun i => univ.image (A i)

theorem triple_spaced (x : Point I) : spaced (triple x) := by
  have t : ∀ (j k : Fin 3) (y : L) (a b : Fin 2),
      2*(j.val:L) = y+(a.val:L) → 2*(k.val:L) = y+(b.val:L) → j = k := by decide
  intro i j k y a b h e
  apply t j k (y - x i) a b
  · unfold triple symbol at h
    linear_combination h
  · unfold triple symbol at e
    linear_combination e

theorem triple_fits (x : Point I) : fits (cells (triple x)) x := by
  intro i
  exact mem_image.mpr ⟨0,mem_univ _,by simp [triple]⟩

variable [Fintype I] [Fintype X]
def outputs (c : X → Point I) := univ.image (send c)

theorem volume {c : X → Point I} (h : Code c) :
    (outputs c).card = Fintype.card X * 2^Fintype.card I := by
  rw [outputs,card_image_of_injective _ (injective h),card_univ]
  simp [Switch]

theorem large_part {c : X → Point I} (h : Code c) (t : ℕ) (u : 24*t ≤ Fintype.card I)
    (n : 0 < Fintype.card I) :
    ∃ S ⊆ outputs c, EvenTests S t ∧
      (Fintype.card X : ℚ) * 2^Fintype.card I <
        S.card + (2*(3311/1000:ℚ))^Fintype.card I := by
  obtain ⟨S,m,p,w⟩ := parity_core (outputs c) t
  refine ⟨S,m,p,?_⟩
  rw [volume h] at w
  refine lt_of_le_of_lt ?_ (add_lt_add_right (rate I t u n) (S.card:ℚ))
  exact_mod_cast w

theorem distinct_messages {c : X → Point I} {S : Finset (Point I)}
    {A : Choices I} {x : Point I} {t : ℕ} (s : S ⊆ outputs c) (p : EvenTests S t)
    (w : x ∈ S) (a : fits (cells A) x) (g : spaced A) :
    ∃ P : Finset I, t < P.card ∧ ∃ f : (P → Fin 3) → X, Function.Injective f ∧
      ∀ r, ∃ b, send c (f r,b) ∈ S ∧ fits (cells A) (send c (f r,b)) ∧
        ∀ i : P, send c (f r,b) i.val = A i.val (r i) := by
  obtain ⟨P,k,b⟩ := shatter p w a
  let y (r : P → Fin 3) (i : I) := A i (if h : i ∈ P then r ⟨i,h⟩ else 0)
  have e (r : P → Fin 3) : ∃ z : X × Switch I, send c z ∈ S ∧ fits (cells A) (send c z) ∧
      ∀ i : P, send c z i.val = A i.val (r i) := by
    have j : fits (cells A) (y r) := fun i =>
      mem_image.mpr ⟨_,mem_univ _,rfl⟩
    obtain ⟨z,m,u,v⟩ := b (y r) j
    obtain ⟨l,_,rfl⟩ := mem_image.mp (s m)
    exact ⟨l,m,u,fun i => by simpa [y,i.property] using v i.val i.property⟩
  choose f hf using e
  refine ⟨P,k,fun r => (f r).1,?_,fun r => ⟨(f r).2,hf r⟩⟩
  intro r d eq
  funext i
  change (f r).1 = (f d).1 at eq
  refine g i.val _ _ (c (f r).1 i.val) ((f r).2 i.val) ((f d).2 i.val)
    ((hf r).2.2 i).symm ?_
  rw [eq]
  exact ((hf d).2.2 i).symm

end

end SevenCycle.PhaseOutputs

#print axioms SevenCycle.PhaseOutputs.coincidence
#print axioms SevenCycle.PhaseOutputs.different
#print axioms SevenCycle.PhaseOutputs.injective
#print axioms SevenCycle.PhaseOutputs.triple_spaced
#print axioms SevenCycle.PhaseOutputs.triple_fits
#print axioms SevenCycle.PhaseOutputs.volume
#print axioms SevenCycle.PhaseOutputs.large_part
#print axioms SevenCycle.PhaseOutputs.distinct_messages
