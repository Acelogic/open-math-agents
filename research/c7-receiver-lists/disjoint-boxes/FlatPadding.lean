import Mathlib
/-!
Pad every small set to a larger set. Injectivity within a fixed size
prevents an uncontrolled accumulation of charges. The construction
uses Hall's theorem and regular incidence on adjacent levels.
-/
namespace SevenCycle.FlatPadding
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def layer (I : Type) [Fintype I] (k : ℕ) := powersetCard k (univ : Finset I)

omit [DecidableEq I] in
theorem mem {k : ℕ} {A : Finset I} : A ∈ layer I k ↔ A.card = k := by
  simp [layer]

theorem card (I : Type) [Fintype I] (k : ℕ) :
    (layer I k).card = (Fintype.card I).choose k := by
  rw [layer,card_powersetCard,card_univ]

def Valid (k l : ℕ) (f : Finset I → Finset I) :=
  (∀ A ∈ layer I k, A ⊆ f A ∧ f A ∈ layer I l) ∧ Set.InjOn f ↑(layer I k)

theorem exists_padding {k l : ℕ} (hk : k ≤ l) (hl : k + l ≤ Fintype.card I) :
    ∃ f : Finset I → Finset I, Valid k l f := by
  classical
  let X := ↥(layer I k)
  let U (a : X) := (layer I l).filter (a.1 ⊆ ·)
  have h : ∀ s : Finset X, s.card ≤ (s.biUnion U).card := by
    intro s
    let z := s.biUnion U
    let rel (a : X) (b : Finset I) := a.1 ⊆ b ∧ b ∈ layer I l
    have h1 (a : X) (ha : a ∈ s) :
        l.choose k ≤ (bipartiteAbove rel z a).card := by
      calc
        _ = l.choose (l-k) := (Nat.choose_symm hk).symm
        _ ≤ (Fintype.card I - k).choose (l-k) := Nat.choose_le_choose _ (by omega)
        _ = (U a).card := by
          rw [show U a = (univ.powersetCard l).filter (a.1 ⊆ ·) from rfl,
            card_filter_powersetCard_subset _ _ _ (subset_univ _) (by rw [mem.mp a.2]; exact hk),
            card_univ,mem.mp a.2]
        _ ≤ _ := by
          apply card_le_card
          intro b hb
          have t := mem_filter.mp hb
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,hb⟩,t.2,t.1⟩
    have h2 (b : Finset I) (hb : b ∈ z) :
        (bipartiteBelow rel s b).card ≤ l.choose k := by
      obtain ⟨a,_,hab⟩ := mem_biUnion.mp hb
      have cb : b.card = l := mem.mp (mem_filter.mp hab).1
      conv_rhs => rw [←cb,←card_powersetCard]
      refine card_le_card_of_injOn (fun a : X => a.val) ?_ ?_
      · intro a ha
        exact mem_powersetCard.mpr ⟨(mem_filter.mp ha).2.1,mem.mp a.2⟩
      · exact Subtype.val_injective.injOn
    exact Nat.le_of_mul_le_mul_right (card_mul_le_card_mul rel h1 h2)
      (Nat.choose_pos hk)
  obtain ⟨p,hp,ha⟩ := (all_card_le_biUnion_card_iff_exists_injective U).mp h
  let f (A : Finset I) := if h : A ∈ layer I k then p ⟨A,h⟩ else A
  refine ⟨f,?_,?_⟩
  · intro A hA
    have t := mem_filter.mp (ha ⟨A,hA⟩)
    simp only [f,dif_pos hA]
    exact ⟨t.2,t.1⟩
  · intro A hA B hB e
    have hA' : A ∈ layer I k := hA
    have hB' : B ∈ layer I k := hB
    simp only [f,dif_pos hA',dif_pos hB'] at e
    exact congrArg Subtype.val (hp e)


def System (t l : ℕ) (P : ℕ → Finset I → Finset I) :=
  ∀ k ≤ t, Valid k l (P k)

theorem allocation {t l : ℕ} (ht : t ≤ l) (hl : t+l ≤ Fintype.card I) :
    ∃ P : ℕ → Finset I → Finset I, System t l P := by
  have h (k : ℕ) :
      ∃ p : Finset I → Finset I, k ≤ t → Valid k l p := by
    by_cases e : k ≤ t
    · obtain ⟨p,hp⟩ := exists_padding (I:=I) (e.trans ht) (by omega)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨id,fun v => (e v).elim⟩
  choose P hp using h
  exact ⟨P,hp⟩

theorem extra {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p)
    {A : Finset I} (hA : A ∈ layer I k) :
    (p A \ A).card = l-k := by
  rw [card_sdiff_of_subset (h.1 _ hA).1,mem.mp (h.1 _ hA).2,mem.mp hA]

theorem included {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p) :
    (layer I k).image p ⊆ layer I l := by
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  exact (h.1 _ hA).2
end

end SevenCycle.FlatPadding

#print axioms SevenCycle.FlatPadding.mem
#print axioms SevenCycle.FlatPadding.card
#print axioms SevenCycle.FlatPadding.exists_padding
#print axioms SevenCycle.FlatPadding.allocation
#print axioms SevenCycle.FlatPadding.extra
#print axioms SevenCycle.FlatPadding.included
