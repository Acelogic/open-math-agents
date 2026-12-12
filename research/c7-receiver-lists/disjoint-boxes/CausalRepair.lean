import ReceiverLists

/-! An output tree may repeat letters and may already have internal collisions.
Mark any leaves where an arbitrary repair is allowed. -/
namespace SevenCycle.CausalRepair
open Finset SevenCycle.ReceiverLists

abbrev L := Fin 7
def clockwise (x y : L) : Prop := y=x+2 ∨ y=x+3

theorem common_side : ∀ u v a b : L, ¬near u v → ¬near a u → ¬near a v →
    ¬near u b → ¬near v b → (clockwise a u ↔ ¬clockwise u b) := by
  unfold clockwise near
  decide +kernel

theorem no_alternation (p : L → Prop) (h : ∀ i, p i ↔ ¬p (i+1)) : False := by
  have a : p 0 ↔ ¬p 1 := h 0
  have b : p 1 ↔ ¬p 2 := h 1
  have c : p 2 ↔ ¬p 3 := h 2
  have d : p 3 ↔ ¬p 4 := h 3
  have e : p 4 ↔ ¬p 5 := h 4
  have f : p 5 ↔ ¬p 6 := h 5
  have g : p 6 ↔ ¬p 0 := h 6
  tauto

theorem cross : ∀ a b c d : L, ¬near a b → ¬near c d →
    near a c ∨ near a d ∨ near b c ∨ near b d := by
  unfold near
  decide +kernel

theorem rotate (s : L → ℕ) (i : L) :
    ∑ j, s j = s i + s (i+1) + s (i+2) + s (i+3) + s (i+4) + s (i+5) + s (i+6) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) s]
  change (∑ j : Fin 7, s (i+j)) = _
  simp [Fin.sum_univ_succ]
  ring

/-- The sum of all fourteen costs is at least four times the cost required
on a confusable pair. Adjacent input groups each have two outputs. -/
theorem scalar_cost (z : L → Bool → L) (w : L → Bool → ℕ) (D : ℕ)
    (inside : ∀ i, near (z i false) (z i true) → D ≤ w i false + w i true)
    (across : ∀ i a b, near (z i a) (z (i+1) b) → D ≤ w i a + w (i+1) b) :
    4*D ≤ ∑ i, (w i false + w i true) := by
  let s (i : L) := w i false + w i true
  have part (i : L) (a : Bool) : w i a ≤ s i := by cases a <;> simp [s]
  have two (i : L) : D ≤ s i + s (i+1) := by
    by_cases h : near (z i false) (z i true)
    · exact (inside i h).trans (Nat.le_add_right _ _)
    by_cases k : near (z (i+1) false) (z (i+1) true)
    · exact (inside _ k).trans (Nat.le_add_left _ _)
    have step (a b) (e : near (z i a) (z (i+1) b)) :=
      (across i a b e).trans (Nat.add_le_add (part i a) (part (i+1) b))
    rcases cross _ _ _ _ h k with ha|ha|ha|ha <;> exact step _ _ ha
  by_contra! low
  change (∑ i, s i) < 4*D at low
  have next : ∀ i : L, (i+1)+1=i+2 ∧ (i+2)+1=i+3 ∧ (i+3)+1=i+4 ∧
      (i+4)+1=i+5 ∧ (i+5)+1=i+6 := by decide
  have budget (i : L) : s i < D ∧ s i + s (i+1) + s ((i+1)+1) < 2*D := by
    obtain ⟨e1,_,e3,_,e5⟩ := next i
    have h := (rotate s i).symm.trans_lt low
    have a := two (i+1)
    have b := two (i+3)
    have c := two (i+5)
    rw [e1] at a
    rw [e3] at b
    rw [e5] at c
    rw [e1]
    omega
  have apart (i : L) : ¬near (z i false) (z i true) :=
    fun h => (budget i).1.not_ge (inside i h)
  have pair (i : L) : ∃ a b, near (z i a) (z (i+1) b) := by
    rcases cross _ _ _ _ (apart i) (apart (i+1)) with h|h|h|h
    · exact ⟨false,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨true,true,h⟩
  choose a b hit using pair
  have shared (i : L) (u v y t : Bool) (h : near (z i u) (z (i+1) v))
      (k : near (z (i+1) y) (z ((i+1)+1) t)) : v=y := by
    by_contra ne
    have g : w (i+1) v + w (i+1) y = s (i+1) := by
      cases v <;> cases y <;> first | exact (ne rfl).elim | rfl | exact add_comm _ _
    have f := across i u v h
    have l := across (i+1) y t k
    have p := part i u
    have q := part ((i+1)+1) t
    have r := (budget i).2
    omega
  have only (i : L) (u v : Bool) (h : near (z i u) (z (i+1) v)) : u=a i ∧ v=a (i+1) := by
    have inc : near (z (i-1) (a (i-1))) (z i (b (i-1))) := by simpa using hit (i-1)
    have same (y q : Bool) (e : near (z i y) (z (i+1) q)) : b (i-1)=y := by
      apply shared (i-1) (a (i-1)) _ _ q <;> simpa
    exact ⟨(same u v h).symm.trans (same _ _ (hit i)),shared i _ _ _ _ h (hit (i+1))⟩
  let x (i : L) := z i (!(a i))
  have left (i : L) (v : Bool) : ¬near (x i) (z (i+1) v) :=
    fun h => (by decide : ∀ b : Bool, (!b) ≠ b) _ (only _ _ _ h).1
  have right (i : L) (u : Bool) : ¬near (z i u) (x (i+1)) :=
    fun h => (by decide : ∀ b : Bool, (!b) ≠ b) _ (only _ _ _ h).2
  apply no_alternation (fun i => clockwise (x i) (x (i+1)))
  intro i
  have diff (j : L) : ¬near (x j) (z j (a j)) := by
    have sym : ∀ u v : L, near u v → near v u := by decide +kernel
    unfold x
    cases a j
    · exact fun h => apart j (sym _ _ h)
    · exact apart j
  exact common_side _ _ _ _ (diff (i+1)) (left i _) (left i _)
    (right (i+1) _) (right (i+1) _)

inductive Tree : ℕ → Type
  | leaf (edited : Bool) : Tree 0
  | branch {n : ℕ} (label : L → L) (child : L → Tree n) : Tree (n+1)

def edits : {n : ℕ} → Tree n → ℕ
  | _, .leaf b => if b then 1 else 0
  | _, .branch _ T => ∑ i, edits (T i)

def compatible : {n : ℕ} → Tree n → Tree n → Prop
  | _, .leaf b, .leaf c => b = true ∨ c = true
  | _, .branch f T, .branch g U =>
    ∀ i j, near i j → near (f i) (g j) → compatible (T i) (U j)

def valid : {n : ℕ} → Tree n → Prop
  | _, .leaf _ => True
  | _, .branch f T => (∀ i, valid (T i)) ∧
    (∀ i, near (f i) (f (i+1)) → compatible (T i) (T (i+1)))

/-- Any two distinct prefixes whose raw inputs and current outputs are near
have at least 4^n edited leaves between them, for n remaining positions.
Compatibility covers cross collisions and validity covers internal ones. -/
theorem repair {n : ℕ} (P Q : Tree n) (p : valid P) (q : valid Q)
    (c : compatible P Q) : 4^n ≤ edits P + edits Q := by
  induction n with
  | zero =>
    cases P with | leaf a =>
      cases Q with | leaf b =>
        cases a <;> cases b <;> simp_all [compatible,edits]
  | succ n ih =>
    cases P with | branch f T =>
      cases Q with | branch g U =>
        rw [compatible] at c
        rw [valid] at p q
        let z (i : L) (b : Bool) := if b then g i else f i
        let w (i : L) (b : Bool) := if b then edits (U i) else edits (T i)
        rw [pow_succ',edits,edits,← sum_add_distrib]
        apply scalar_cost z w
        · intro i h
          exact ih _ _ (p.1 i) (q.1 i) (c i i (Or.inl rfl) h)
        intro i a b h
        cases a <;> cases b
        · exact ih _ _ (p.1 i) (p.1 (i+1)) (p.2 i h)
        · exact ih _ _ (p.1 i) (q.1 (i+1)) (c _ _ (Or.inr (Or.inl rfl)) h)
        · have sym : ∀ u v : L, near u v → near v u := by decide +kernel
          rw [add_comm]
          exact ih _ _ (p.1 (i+1)) (q.1 i) (c _ _ (Or.inr (Or.inr rfl)) (sym _ _ h))
        · exact ih _ _ (q.1 i) (q.1 (i+1)) (q.2 i h)

end SevenCycle.CausalRepair

#print axioms SevenCycle.CausalRepair.common_side
#print axioms SevenCycle.CausalRepair.no_alternation
#print axioms SevenCycle.CausalRepair.cross
#print axioms SevenCycle.CausalRepair.rotate
#print axioms SevenCycle.CausalRepair.scalar_cost
#print axioms SevenCycle.CausalRepair.repair
