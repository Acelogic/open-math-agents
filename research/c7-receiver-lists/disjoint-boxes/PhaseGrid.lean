import PhaseBranch

/-!
A grid meeting the parity set has a full projection. One common collection
of even tests on the remaining coordinates works for every assignment
on the projected coordinates.
-/
namespace SevenCycle.PhaseGrid
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseBranch
noncomputable section
variable {I : Type} [Fintype I]
abbrev Grid (I : Type) := I → Finset L
def fits (A : Grid I) (x : Point I) := ∀ i, x i ∈ A i
def inside (A : Grid I) (g : Table I) := ∀ i b, g i b ≠ 0 → b ∈ A i
def total (S : Finset (Point I)) (g : Table I) := ∑ x ∈ S, value g x
def single (a : L) (b : L) : B := if b = a then 1 else 0
def patch (g : Table I) (P : Finset I) (y : Point I) : Table I :=
  fun i => if i ∈ P then single (y i) else g i

theorem at_point {S : Finset (Point I)} {x : Point I} (hx : x ∈ S) :
    total S (fun i => single (x i)) = 1 := by
  unfold total
  rw [sum_eq_single_of_mem _ hx]
  · simp [value,single]
  · intro y _ h
    obtain ⟨j,m⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ j) (by simp [single,m])

omit [Fintype I] in
theorem single_inside {A : Grid I} {x : Point I} (h : fits A x) :
    inside A (fun i => single (x i)) := by
  intro i b v
  by_cases e : b = x i
  · exact e.symm ▸ h i
  · exact (v (if_neg e)).elim

theorem common_fiber {S : Finset (Point I)} {g : Table I} (v : total S g ≠ 0) :
    ∃ y, y ∈ hits S g := by
  by_contra! h
  apply v
  exact sum_eq_zero fun x hx => by
    by_contra q
    exact h x (mem_filter.mpr ⟨hx,q⟩)

omit [Fintype I] in
theorem patch_inside {A : Grid I} {g : Table I} (h : inside A g) (P : Finset I)
    {y : Point I} (hy : fits A y) : inside A (patch g P y) := by
  intro i b v
  by_cases e : i ∈ P
  · exact single_inside hy i b (by simpa only [patch,if_pos e] using v)
  · exact h i b (by simpa only [patch,if_neg e] using v)

theorem patch_pins {g : Table I} {P : Finset I} (h : P ⊆ pins g) (y : Point I) :
    pins (patch g P y) = pins g := by
  ext i
  have m (f : Table I) : i ∈ pins f ↔ ∑ v, f i v ≠ 0 :=
    (mem_filter.trans (and_iff_right (mem_univ _)))
  rw [m,m]
  by_cases e : i ∈ P
  · have hi := (m g).mp (h e)
    simp [patch,e,single,hi]
  · simp only [patch,if_neg e]

def toggle (g : Table I) (i : I) (a : L) : Table I :=
  fun j b => if j = i then g j b + single a b else g j b

theorem toggle_pins {g : Table I} {i : I} (h : i ∈ pins g) (a : L) :
    pins (toggle g i a) = (pins g).erase i := by
  ext j
  by_cases e : j = i
  · subst j
    have b := binary _ (mem_filter.mp h).2
    simp [pins,toggle,sum_add_distrib,single,b,show (1: B)+1=0 by decide]
  · simp [pins,toggle,e]

omit [Fintype I] in
theorem toggle_inside {A : Grid I} {g : Table I} (h : inside A g)
    {i : I} {a : L} (ha : a ∈ A i) : inside A (toggle g i a) := by
  intro j b v
  by_cases e : j = i
  · subst j
    by_cases k : b = a
    · exact k.symm ▸ ha
    · exact h i b (by simpa [toggle,single,k] using v)
  · exact h j b (by simpa only [toggle,if_neg e] using v)

theorem add_at (g : Table I) (i : I) (a : L) (x : Point I) :
    value (toggle g i a) x = value g x + value (fixAt g i a) x := by
  have o : (∏ j ∈ univ.erase i, toggle g i a j (x j)) = ∏ j ∈ univ.erase i, g j (x j) :=
    prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  have e : (∏ j ∈ univ.erase i, fixAt g i a j (x j)) = ∏ j ∈ univ.erase i, g j (x j) :=
    prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  unfold value
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => g j (x j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => fixAt g i a j (x j)) (mem_univ i),o,e]
  simp [toggle,single,fixAt,add_mul]

def Minimal (S : Finset (Point I)) (A : Grid I) (g : Table I) :=
  inside A g ∧ total S g ≠ 0 ∧
    ∀ f, inside A f → total S f ≠ 0 → (pins g).card ≤ (pins f).card

theorem cheapest {S : Finset (Point I)} {A : Grid I} {x : Point I} (m : x ∈ S)
    (hx : fits A x) : ∃ g, Minimal S A g := by
  let U := univ.filter fun g : Table I => inside A g ∧ total S g ≠ 0
  have h : U.Nonempty :=
    ⟨fun i => single (x i),mem_filter.mpr ⟨mem_univ _,single_inside hx,by rw [at_point m];decide⟩⟩
  obtain ⟨g,u,q⟩ := exists_min_image U (fun f => (pins f).card) h
  obtain ⟨a,b⟩ := (mem_filter.mp u).2
  exact ⟨g,a,b,fun f r s => q f (mem_filter.mpr ⟨mem_univ _,r,s⟩)⟩


theorem keep_pin {S : Finset (Point I)} {A : Grid I} {g : Table I}
    (q : Minimal S A g) {i : I} (hi : i ∈ pins g) {a : L} (ha : a ∈ A i) :
    total S (fixAt g i a) ≠ 0 := by
  have h : total S (toggle g i a) = 0 := by
    by_contra u
    have z := q.2.2 _ (toggle_inside q.1 ha) u
    rw [toggle_pins hi] at z
    exact (not_le.mpr (card_erase_lt_of_mem hi)) z
  intro e
  simp only [total,add_at,sum_add_distrib] at h
  unfold total at e
  rw [e,add_zero] at h
  exact q.2.1 h

theorem patch_odd {S : Finset (Point I)} {A : Grid I} {g : Table I}
    (q : Minimal S A g) {y : Point I} (hy : fits A y) (P : Finset I)
    (sub : P ⊆ pins g) : total S (patch g P y) ≠ 0 := by
  induction P using Finset.induction_on with
  | empty =>
    have e : patch g ∅ y = g := by ext; simp [patch]
    exact e.symm ▸ q.2.1
  | @insert i P hi ih =>
    have u : P ⊆ pins g := (subset_insert i P).trans sub
    have eq : patch g (insert i P) y = fixAt (patch g P y) i (y i) := by
      funext j b
      by_cases e : j = i
      · simp [patch,fixAt,e,single]
      · simp [patch,fixAt,e]
    have b : Minimal S A (patch g P y) := by
      refine ⟨patch_inside q.1 P hy,ih u,?_⟩
      rw [patch_pins u]
      exact q.2.2
    rw [eq]
    exact keep_pin b (by rw [patch_pins u]; exact sub (mem_insert_self _ _)) (hy i)

theorem grid {S : Finset (Point I)} {A : Grid I} {x : Point I} {t : ℕ}
    (p : EvenTests S t) (hx : x ∈ S) (m : fits A x) :
    ∃ g : Table I, inside A g ∧ t < (pins g).card ∧
      ∀ y, fits A y → total S (patch g (pins g) y) = 1 := by
  obtain ⟨g,q⟩ := cheapest hx m
  refine ⟨g,q.1,lt_of_not_ge (fun h => q.2.1 (p _ h)),fun y hy => ?_⟩
  exact binary _ (patch_odd q hy _ (Subset.refl _))

theorem shatter {S : Finset (Point I)} {A : Grid I} {x : Point I} {t : ℕ}
    (p : EvenTests S t) (hx : x ∈ S) (m : fits A x) :
    ∃ P : Finset I, t < P.card ∧ ∀ y, fits A y →
      ∃ z ∈ S, fits A z ∧ ∀ i ∈ P, z i = y i := by
  obtain ⟨g,q,h,w⟩ := grid p hx m
  refine ⟨pins g,h,fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := common_fiber (ne_zero_of_eq_one (w y hy))
  obtain ⟨s,b⟩ := hit_iff.mp hz
  refine ⟨z,s,fun i => patch_inside q (pins g) hy i _ (b i),?_⟩
  intro i hi
  by_contra e
  exact b i (by simp [patch,hi,single,e])
end

end SevenCycle.PhaseGrid

#print axioms SevenCycle.PhaseGrid.at_point
#print axioms SevenCycle.PhaseGrid.single_inside
#print axioms SevenCycle.PhaseGrid.common_fiber
#print axioms SevenCycle.PhaseGrid.patch_inside
#print axioms SevenCycle.PhaseGrid.patch_pins
#print axioms SevenCycle.PhaseGrid.toggle_pins
#print axioms SevenCycle.PhaseGrid.toggle_inside
#print axioms SevenCycle.PhaseGrid.add_at
#print axioms SevenCycle.PhaseGrid.cheapest
#print axioms SevenCycle.PhaseGrid.keep_pin
#print axioms SevenCycle.PhaseGrid.patch_odd
#print axioms SevenCycle.PhaseGrid.grid
#print axioms SevenCycle.PhaseGrid.shatter
