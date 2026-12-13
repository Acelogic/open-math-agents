import UniformFive

/-!
Puncture an adjacent pair of letters. The two hypotheses about length four
are statements about actual codes. Their proofs are external to this file.
-/
namespace SevenCycle.UniformBands

open Finset SevenCycle.UniformFive
noncomputable section

abbrev W4 := Fin 4 → L

def Code4 (Q : Finset W4) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, (∀ j, near (x j - y j)) → x = y

def level {ι : Type} (C : Finset (ι → L)) (i : ι) (r : L) :=
  C.filter (fun x => x i = r)

def band {ι : Type} (C : Finset (ι → L)) (i : ι) (r : L) :=
  C.filter (fun x => x i = r ∨ x i = r+1)

def erase (i : I) (x : W) : W4 := fun j => x (i.succAbove j)
def slice (C : Finset W) (i : I) (r : L) := (band C i r).image (erase i)

def Cap4 : Prop := ∀ Q : Finset W4, Code4 Q → Q.card ≤ 112
def Flat4 : Prop := ∀ Q : Finset W4, Code4 Q → Q.card = 112 →
  ∀ j : Fin 4, ∀ b : L, (level Q j b).card = 16

theorem in_band_near {u v r : L} (hu : u = r ∨ u = r+1) (hv : v = r ∨ v = r+1) :
    near (u - v) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [near]

theorem near_self (x : L) : near (x-x) := Or.inl (sub_self _)

theorem erase_near {x y : W} (i : I) (h : near (x i - y i))
    (hr : ∀ j, near (erase i x j - erase i y j)) : ∀ j, near (x j - y j) := by
  intro j
  by_cases e : j = i
  · rwa [e]
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq e
  exact hr a

theorem band_pair {C : Finset W} (h : Code C) {x y : W} {i : I} {r : L}
    (hx : x ∈ band C i r) (hy : y ∈ band C i r)
    (hp : ∀ j, near (erase i x j - erase i y j)) : x = y := by
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hy,hv⟩ := mem_filter.mp hy
  exact h x hx y hy (erase_near i (in_band_near hu hv) hp)

theorem injective_band {C : Finset W} (h : Code C) (i : I) (r : L) :
    Set.InjOn (erase i) (↑(band C i r)) := by
  intro x hx y hy he
  exact band_pair h hx hy (fun j => by rw [he]; exact near_self _)

theorem slice_code {C : Finset W} (h : Code C) (i : I) (r : L) :
    Code4 (slice C i r) := by
  intro x hx y hy hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [band_pair h hu hv hp]

theorem slice_size {C : Finset W} (h : Code C) (i : I) (r : L) :
    (slice C i r).card = (band C i r).card :=
  card_image_of_injOn (injective_band h i r)

theorem level_sum {ι : Type} (C : Finset (ι → L)) (i : ι) :
    ∑ r : L, (level C i r).card = C.card := by
  have hh : Set.MapsTo (fun x : ι → L => x i) (C : Set (ι → L))
      (↑(univ : Finset L)) := fun _ _ => mem_univ _
  exact (card_eq_sum_card_fiberwise hh).symm

theorem two_levels {ι : Type} (C : Finset (ι → L)) (i : ι) (r : L) :
    (band C i r).card = (level C i r).card + (level C i (r+1)).card := by
  classical
  rw [band,filter_or]
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro x h k
  have hr := (mem_filter.mp h).2
  have hs := (mem_filter.mp k).2
  rw [hr] at hs
  simp at hs
  exact (by decide : (1:L) ≠ 0) hs

theorem band_sum {ι : Type} (C : Finset (ι → L)) (i : ι) :
    ∑ r : L, (band C i r).card = 2*C.card := by
  simp_rw [two_levels]
  rw [sum_add_distrib, level_sum]
  have hh := Equiv.sum_comp (Equiv.addRight (1 : L)) (fun t => (level C i t).card)
  rw [level_sum] at hh
  change ∑ r : L, (level C i (r+1)).card = C.card at hh
  omega

theorem upper (cap : Cap4) {C : Finset W} (h : Code C) : C.card ≤ 392 := by
  have e : ∑ r : L, (band C 0 r).card ≤ ∑ _ : L, 112 := by
    apply sum_le_sum
    intro r _
    rw [← slice_size h]
    exact cap _ (slice_code h 0 r)
  rw [band_sum] at e
  norm_num [L,ZMod.card] at e
  omega


theorem saturation (cap : Cap4) {C : Finset W} (h : Code C) (hc : C.card = 392)
    (i : I) (r : L) : (slice C i r).card = 112 := by
  have ht : ∑ s : L, (slice C i s).card = ∑ _ : L, 112 := by
    simp_rw [slice_size h]
    rw [band_sum,hc]
    norm_num [L,ZMod.card]
  have hle : ∀ s ∈ (univ : Finset L), (slice C i s).card ≤ 112 :=
    fun s _ => cap _ (slice_code h i s)
  exact (sum_eq_sum_iff_of_le hle).mp ht r (mem_univ _)

theorem seven_cycle {f : L → ℕ} {a : ℕ}
    (h : ∀ u, f u + f (u+1) = 2*a) (r : L) : f r = a := by
  have s0 := h r
  have s1 := h (r+1)
  have s2 := h (r+1+1)
  have s3 := h (r+1+1+1)
  have s4 := h (r+1+1+1+1)
  have s5 := h (r+1+1+1+1+1)
  have s6 := h (r+1+1+1+1+1+1)
  have e : r+1+1+1+1+1+1+1 = r := by
    have q : (1+1+1+1+1+1+1 : L) = 0 := by decide
    calc
      _ = r + (1+1+1+1+1+1+1) := by abel
      _ = r := by rw [q,add_zero]
  rw [e] at s6
  omega

theorem equal_56 (cap : Cap4) {C : Finset W} (h : Code C) (hc : C.card = 392)
    (i : I) (r : L) : (level C i r).card = 56 := by
  refine seven_cycle (f := fun s => (level C i s).card) (fun u => ?_) r
  rw [← two_levels,← slice_size h,saturation cap h hc]

theorem slice_level {C : Finset W} (h : Code C) (i : I) (r : L)
    (j : Fin 4) (b : L) : (level (slice C i r) j b).card =
    (cell C i (i.succAbove j) r b).card + (cell C i (i.succAbove j) (r+1) b).card := by
  have hh : level (slice C i r) j b =
      (band (level C (i.succAbove j) b) i r).image (erase i) := by
    ext x
    simp only [level,slice,band,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨y,⟨hy,hb⟩,rfl⟩,hfield⟩
      exact ⟨y,⟨⟨hy,hfield⟩,hb⟩,rfl⟩
    · rintro ⟨y,⟨⟨hy,hfield⟩,hb⟩,rfl⟩
      exact ⟨⟨y,⟨hy,hb⟩,rfl⟩,hfield⟩
  have hh' : Code (level C (i.succAbove j) b) :=
    fun x hx y hy => h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  rw [hh,card_image_of_injOn (injective_band hh' i r),two_levels]
  simp [level,cell,filter_filter,and_comm]

theorem force_uniform (cap : Cap4) (flat : Flat4)
    {C : Finset W} (h : Code C) (hc : C.card = 392) : Uniform C 8 := by
  intro i j hij a b
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  refine seven_cycle (f := fun r => (cell C i (i.succAbove u) r b).card) (fun r => ?_) a
  rw [← slice_level h]
  exact flat _ (slice_code h i r) (saturation cap h hc i r) u b

theorem upper391 (cap : Cap4) (flat : Flat4)
    (exclude : ∀ C : Finset W, Code C → Uniform C 8 → False)
    {C : Finset W} (h : Code C) : C.card ≤ 391 := by
  have b := upper cap h
  by_contra hi
  exact exclude C h (force_uniform cap flat h (by omega))

end

end SevenCycle.UniformBands

#print axioms SevenCycle.UniformBands.in_band_near
#print axioms SevenCycle.UniformBands.near_self
#print axioms SevenCycle.UniformBands.erase_near
#print axioms SevenCycle.UniformBands.band_pair
#print axioms SevenCycle.UniformBands.injective_band
#print axioms SevenCycle.UniformBands.slice_code
#print axioms SevenCycle.UniformBands.slice_size
#print axioms SevenCycle.UniformBands.level_sum
#print axioms SevenCycle.UniformBands.two_levels
#print axioms SevenCycle.UniformBands.band_sum
#print axioms SevenCycle.UniformBands.upper
#print axioms SevenCycle.UniformBands.saturation
#print axioms SevenCycle.UniformBands.seven_cycle
#print axioms SevenCycle.UniformBands.equal_56
#print axioms SevenCycle.UniformBands.slice_level
#print axioms SevenCycle.UniformBands.force_uniform
#print axioms SevenCycle.UniformBands.upper391
