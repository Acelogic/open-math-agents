import Mathlib

/-! Finite counting steps for opposite corners of seven-cycle output boxes. -/
namespace SevenCycle.FineOutputRectangles

open Finset

/-- Disjoint fine boxes of equal size occupy exactly this many outputs. -/
theorem occupied_cell {W Z : Type*} [DecidableEq Z] (words : Finset W)
    (box : W → Finset Z) (bits : ℕ)
    (disj : (words : Set W).PairwiseDisjoint box)
    (size : ∀ w ∈ words, (box w).card = bits) :
    (words.biUnion box).card = words.card * bits := by
  rw [card_biUnion disj]
  simp [sum_congr rfl size]

/-- If most anchors have an opposite neighbor in a set, count all the
ordered pairs without choosing those neighbors consistently. -/
theorem opposite_pairs {X : Type*} [DecidableEq X] (anchors missed : Finset X)
    (near : X → Finset X)
    (hits : ∀ x ∈ anchors \ missed, ((near x) ∩ anchors).Nonempty) :
    anchors.card ≤ missed.card + ∑ x ∈ anchors, ((near x) ∩ anchors).card := by
  have lower : (anchors \ missed).card ≤ ∑ x ∈ anchors, ((near x) ∩ anchors).card := by
    calc
      (anchors \ missed).card = ∑ _x ∈ anchors \ missed, 1 := by simp
      _ ≤ ∑ x ∈ anchors \ missed, ((near x) ∩ anchors).card :=
        sum_le_sum (fun x hx => Nat.succ_le_iff.mpr (card_pos.mpr (hits x hx)))
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have count := card_le_card_sdiff_add_card (s := anchors) (t := missed)
  omega

/-- Count a pair of right observations in a common row, first by rows and
then by right pairs. The latter gives a common left neighborhood. -/
theorem common_rows {L R : Type*} [DecidableEq R] (rows : Finset L)
    (pairs : Finset (R × R)) (atRow : L → Finset R) :
    (∑ x ∈ rows, (pairs.filter fun p => p.1 ∈ atRow x ∧ p.2 ∈ atRow x).card) =
      ∑ p ∈ pairs, (rows.filter fun x => p.1 ∈ atRow x ∧ p.2 ∈ atRow x).card := by
  classical
  simp only [card_filter]
  exact sum_comm

/-- Every output disagreement outside the two wildcard masks survives as
a disagreement of specified bits in the underlying words. -/
theorem specified_positions {I : Type*} [DecidableEq I]
    (different wildA wildB specified : Finset I)
    (kept : different \ (wildA ∪ wildB) ⊆ specified) :
    different.card ≤ specified.card + wildA.card + wildB.card := by
  have remove := card_le_card_sdiff_add_card (s := different) (t := wildA ∪ wildB)
  have subset_bound := card_le_card kept
  have union_bound := card_union_le wildA wildB
  omega

/-- A count of true root words divided by a uniform upper load controls
how many columns have many true words. -/
theorem column_split {C : Type*} [DecidableEq C] (cols heavy : Finset C)
    (load : C → ℕ) (small cap : ℕ) (sub : heavy ⊆ cols)
    (lo : ∀ c ∈ cols \ heavy, load c ≤ small)
    (hi : ∀ c ∈ heavy, load c ≤ cap) :
    (∑ c ∈ cols, load c) ≤ (cols \ heavy).card * small + heavy.card * cap := by
  calc
    _ = (∑ c ∈ cols \ heavy, load c) + ∑ c ∈ heavy, load c :=
      (sum_sdiff sub).symm
    _ ≤ (∑ _c ∈ cols \ heavy, small) + ∑ _c ∈ heavy, cap :=
      Nat.add_le_add (sum_le_sum lo) (sum_le_sum hi)
    _ = _ := by simp

#print axioms SevenCycle.FineOutputRectangles.occupied_cell
#print axioms SevenCycle.FineOutputRectangles.opposite_pairs
#print axioms SevenCycle.FineOutputRectangles.common_rows
#print axioms SevenCycle.FineOutputRectangles.specified_positions
#print axioms SevenCycle.FineOutputRectangles.column_split

end SevenCycle.FineOutputRectangles
