import Mathlib

/-! Finite list decoding and cut-edge tests for the seven-cycle. -/
namespace SevenCycle.OneEdgeRepair

open Finset

/-- In a fixed record and received word, the past determines the next color.
An index that distinguishes the remaining alternatives gives a list bound. -/
theorem branching_record_bound {I V A : Type*} [Fintype I]
    (words : Finset (I → V)) (level : I → ℕ) (color : I → V → A)
    (L : ℕ) (index : I → V → Fin L)
    (predict : ∀ x ∈ words, ∀ y ∈ words, ∀ i,
      (∀ j, level j < level i → x j = y j) → color i (x i) = color i (y i))
    (resolve : ∀ x ∈ words, ∀ y ∈ words, ∀ i,
      color i (x i) = color i (y i) → index i (x i) = index i (y i) → x i = y i) :
    words.card ≤ L ^ Fintype.card I := by
  classical
  let encode : ↥words → (I → Fin L) := fun x i => index i (x.val i)
  have injective : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    funext i
    have recover (k : ℕ) : ∀ j, level j = k → x.val j = y.val j := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro j hj
        apply resolve x.val x.property y.val y.property j
        · apply predict x.val x.property y.val y.property j
          intro t ht
          exact ih (level t) (hj ▸ ht) t rfl
        · exact congrFun h j
    exact recover (level i) i rfl
  simpa using Fintype.card_le_of_injective encode injective

/-- Each color class has the usual independence upper bound. -/
theorem color_class_bound {V A : Type*} [DecidableEq A]
    (words : Finset V) (colors : Finset A) (tag : V → A) (cap : ℕ)
    (maps : ∀ x ∈ words, tag x ∈ colors)
    (one : ∀ a ∈ colors, (words.filter fun x => tag x = a).card ≤ cap) :
    words.card ≤ colors.card * cap := by
  classical
  calc
    _ = ∑ a ∈ colors, (words.filter fun x => tag x = a).card :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _a ∈ colors, cap := sum_le_sum one
    _ = _ := by simp

/-- Every word has a fixed number of ordinary edge observations, so the
largest ordinary list must pay the average occupancy. -/
theorem edge_list_count {V O : Type*} [DecidableEq O]
    (words : Finset V) (outputs : Finset O) (seen : V → Finset O)
    (perWord listSize : ℕ) (inside : ∀ x ∈ words, seen x ⊆ outputs)
    (size : ∀ x ∈ words, (seen x).card = perWord)
    (bound : ∀ o ∈ outputs, (words.filter fun x => o ∈ seen x).card ≤ listSize) :
    words.card * perWord ≤ outputs.card * listSize := by
  classical
  calc
    _ = ∑ x ∈ words, (seen x).card := by simp [sum_congr rfl size]
    _ = ∑ x ∈ words, (outputs.filter fun o => o ∈ seen x).card := by
      apply sum_congr rfl
      intro x hx
      congr 1
      ext o
      simp only [mem_filter]
      exact ⟨fun h => ⟨inside x hx h, h⟩, fun h => h.2⟩
    _ = ∑ o ∈ outputs, (words.filter fun x => o ∈ seen x).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _o ∈ outputs, listSize := sum_le_sum bound
    _ = _ := by simp

open scoped Kronecker MatrixOrder

/-- The operator analogue of one list-decoding step. A positive front
preserves the upper bound for every possible continuation. -/
theorem positive_tensor_branch {I J : Type*} [Fintype I] [Fintype J]
    (front : Matrix I I ℝ) (actual cap : Matrix J J ℝ)
    (hp : front.PosSemidef) (h : actual ≤ cap) :
    front ⊗ₖ actual ≤ front ⊗ₖ cap := by
  have sub_eq : front ⊗ₖ cap - front ⊗ₖ actual = front ⊗ₖ (cap - actual) := by
    ext i j
    exact (mul_sub _ _ _).symm
  rw [Matrix.le_iff, sub_eq]
  exact hp.kronecker (Matrix.le_iff.mp h)

def near (a b : ZMod 7) : Prop := a = b ∨ a + 1 = b ∨ b + 1 = a

def uses (e a b : ZMod 7) : Prop :=
  (a = e ∧ b = e + 1) ∨ (b = e ∧ a = e + 1)

/-- An ordinary-confusable pair separated by the path with edge e removed
must actually use that edge. -/
theorem deleted_edge_witness {I : Type*} (x y : I → ZMod 7) (e : ZMod 7)
    (ordinary : ∀ i, near (x i) (y i))
    (path : ¬ ∀ i, near (x i) (y i) ∧ ¬uses e (x i) (y i)) :
    ∃ i, uses e (x i) (y i) := by
  by_contra! h
  exact path (fun i => ⟨ordinary i, h i⟩)

def windowLetter : Bool → Bool → ZMod 7
  | false, false => 0
  | false, true => 1
  | true, false => 6
  | true, true => 5

/-- At an extreme-edge position a sign change is distinguished precisely
when at least one word marks that position as taught. -/
theorem window_confusability {I : Type*} (s t a b : I → Bool) :
    (∀ i, near (windowLetter (s i) (a i)) (windowLetter (t i) (b i))) ↔
    ∀ i, s i = t i ∨ (a i = false ∧ b i = false) := by
  have local_table : ∀ (u v c d : Bool),
      near (windowLetter u c) (windowLetter v d) ↔ u = v ∨ (c = false ∧ d = false) := by
    unfold near
    decide
  exact ⟨fun h i => (local_table _ _ _ _).mp (h i),
         fun h i => (local_table _ _ _ _).mpr (h i)⟩

#print axioms SevenCycle.OneEdgeRepair.branching_record_bound
#print axioms SevenCycle.OneEdgeRepair.color_class_bound
#print axioms SevenCycle.OneEdgeRepair.edge_list_count
#print axioms SevenCycle.OneEdgeRepair.positive_tensor_branch
#print axioms SevenCycle.OneEdgeRepair.deleted_edge_witness
#print axioms SevenCycle.OneEdgeRepair.window_confusability

end SevenCycle.OneEdgeRepair
