import UniformBands

/-!
If there are 392 words, two with distance three in a single coordinate
would supply an extra point in a full punctured band. Uniformity of
two-letter counts forces every transverse band of a slice to have size 32.
-/
namespace SevenCycle.UniformLocal
open Finset SevenCycle.UniformFive SevenCycle.UniformBands
noncomputable section

theorem near_symm {a b : L} (h : near (a-b)) : near (b-a) := by
  rw [← neg_sub]
  unfold near at *
  rcases h with h|h|h <;> simp [h]

theorem can_insert {Q : Finset W4} {z : W4} (h : Code4 Q)
    (extra : ∀ w ∈ Q, (∀ j, near (w j - z j)) → False) :
    Code4 (insert z Q) ∧ (insert z Q).card = Q.card+1 := by
  have hz : z ∉ Q := fun hh => extra z hh (fun _ => near_self _)
  refine ⟨?_,card_insert_of_notMem hz⟩
  intro x hx y hy g
  rcases mem_insert.mp hx with rfl|hx'
  · rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · exact (extra y hy' (fun j => near_symm (g j))).elim
  · rcases mem_insert.mp hy with rfl|hy'
    · exact (extra x hx' g).elim
    · exact h x hx' y hy' g

theorem meet_both {C : Finset W} {x y : W} {i : I} (h : Code C)
    (hx : x ∈ C) (hy : y ∈ C) (hd : y i = x i + 3)
    (he : erase i x = erase i y) :
    ∀ w ∈ slice C i (x i + 1), (∀ j, near (w j - erase i x j)) → False := by
  intro w hw hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hv, h1|h2⟩ := mem_filter.mp hv
  · have e : v = x := h v hv x hx (erase_near i
      (by rw [h1]; exact Or.inr (Or.inl (by abel))) hn)
    rw [e] at h1
    have g : (0 : L) = 1 := add_left_cancel ((add_zero (x i)).trans h1)
    exact (by decide : (0:L) ≠ 1) g
  · rw [he] at hn
    have e : v = y := h v hv y hy (erase_near i
      (by rw [h2,hd]; exact Or.inr (Or.inr (by ring))) hn)
    rw [e,hd] at h2
    have g : (3 : L) = 1+1 := add_left_cancel (h2.trans (add_assoc _ _ _))
    exact (by decide : (3:L) ≠ 1+1) g

theorem no_distance_three (cap : Cap4) {C : Finset W}
    (h : Code C) (hc : C.card = 392)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) (i : I)
    (hd : y i = x i + 3) : erase i x ≠ erase i y := by
  intro he
  obtain ⟨hc',hs⟩ := can_insert (slice_code h i (x i+1)) (meet_both h hx hy hd he)
  have b := cap _ hc'
  rw [hs,saturation cap h hc] at b
  omega

theorem cross_levels {C : Finset W} (h : Code C) (hu : Uniform C 8)
    (i : I) (r : L) (j : Fin 4) (s : L) :
    (level (slice C i r) j s).card = 16 := by
  rw [slice_level h,hu i _ (i.succAbove_ne j).symm,hu i _ (i.succAbove_ne j).symm]

theorem cross_size {C : Finset W} (h : Code C) (hu : Uniform C 8)
    (i : I) (r : L) (j : Fin 4) (s : L) :
    (band (slice C i r) j s).card = 32 := by
  rw [two_levels,cross_levels h hu,cross_levels h hu]

theorem uniform_upper (cap : Cap4)
    (external : ∀ C : Finset W, Code C → Uniform C 8 →
      (∀ x ∈ C, ∀ y ∈ C, ∀ i : I, y i = x i + 3 → erase i x ≠ erase i y) →
      (∀ i r j s, (band (slice C i r) j s).card = 32) → False)
    {C : Finset W} {k : ℕ} (h : Code C) (hu : Uniform C k) : C.card ≤ 343 := by
  refine upper_given_exclusion (fun _ g => upper cap g) ?_ h hu
  intro S hs hs8
  have h392 : S.card = 392 := uniform_multiple hs8
  exact external S hs hs8
    (fun _ hx _ hy i => no_distance_three cap hs h392 hx hy i) (cross_size hs hs8)

end

end SevenCycle.UniformLocal

#print axioms SevenCycle.UniformLocal.near_symm
#print axioms SevenCycle.UniformLocal.can_insert
#print axioms SevenCycle.UniformLocal.meet_both
#print axioms SevenCycle.UniformLocal.no_distance_three
#print axioms SevenCycle.UniformLocal.cross_levels
#print axioms SevenCycle.UniformLocal.cross_size
#print axioms SevenCycle.UniformLocal.uniform_upper
