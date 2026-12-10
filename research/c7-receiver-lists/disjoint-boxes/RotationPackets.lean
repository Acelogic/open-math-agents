import AdaptiveBlockHandles

/-! Finite estimates for disjoint seven-coordinate rotations and path slices. -/
namespace SevenCycle.RotationPackets

open Finset
open scoped InnerProductSpace

/-- Balancing incoming and outgoing counts makes the net flow constant. -/
theorem constant_net_flow (p m : ℕ → ℤ)
    (balanced : ∀ i, p (i+1) + m i = p i + m (i+1)) (j : ℕ) :
    p j - m j = p 0 - m 0 := by
  induction j with
  | zero => rfl
  | succ j ih => linarith [balanced j]

/-- Forward and backward traffic attain their minima on the same edge. -/
theorem common_minimum {I : Type*} (p m : I → ℤ) (e : I)
    (flow : ∀ i, p i-m i = p e-m e) (least : ∀ i, p e ≤ p i) (i : I) :
    m e ≤ m i ∧ p e + m e ≤ p i + m i := by
  constructor <;> linarith [least i, flow i]

/-- Taking one unused occurrence of each edge gives a disjoint coordinate
array of rotation packets. The occurrence labels identify their edge and index. -/
theorem disjoint_packets {V : Type*} (count : Fin 7 → ℕ) (r : ℕ)
    (many : ∀ e, r ≤ count e) (occurrence : (Σ e, Fin (count e)) → V)
    (distinct : Function.Injective occurrence) :
    ∃ slots : Fin r × Fin 7 → V, Function.Injective slots ∧
       ∀ k e, slots (k,e) = occurrence ⟨e, ⟨k.val, lt_of_lt_of_le k.isLt (many e)⟩⟩ := by
  let index (u : Fin r × Fin 7) : Σ e, Fin (count e) :=
    ⟨u.2, ⟨u.1.val, lt_of_lt_of_le u.1.isLt (many u.2)⟩⟩
  refine ⟨occurrence ∘ index, ?_, fun _ _ => rfl⟩
  apply distinct.comp
  intro x y h
  apply Prod.ext
  · exact Fin.ext (congrArg (fun v : Σ e, Fin (count e) => v.2.val) h)
  · exact congrArg Sigma.fst h

/-- The cross mass of two sums of orthonormal vectors is charged half to
the squared norm of each sum. -/
theorem cross_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 2 * inner ℝ x y ≤ ‖x‖^2 + ‖y‖^2 := by
  nlinarith [real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]

/-- Summing the complementary endpoint slices charges each fiber once. -/
theorem paired_slice_mass {I : Type*} [Fintype I] (flip : I ≃ I)
    (energy mass : I → ℝ) (h : ∀ i, 2 * energy i ≤ mass i + mass (flip i)) :
    ∑ i, energy i ≤ ∑ i, mass i := by
  have total := sum_le_sum (s := (univ : Finset I)) (fun i _ => h i)
  rw [← mul_sum, sum_add_distrib, flip.sum_comp mass] at total
  linarith

/-- A positive amount of energy on a subfamily bounds its number of
vertices once the sparse and the rotation-rich contributions are bounded. -/
theorem exceptional_cardinality (N T sparse degree weight : ℝ) (hn : 0 < N)
    (energy : N^2 ≤ T * (N * sparse + N * degree * weight)) :
    N ≤ T * (sparse + degree * weight) := by
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith only [energy]

/-- Conic mixing of whole-word handles can be implemented by an
orthogonal direct sum. This is the scalar identity for its overlap. -/
theorem combined_handle_score (score : ℝ) (positive : 0 < score) :
    (score / Real.sqrt score)^2 = score := by
  rw [div_pow, Real.sq_sqrt positive.le]
  field_simp

/-- An entrywise gain on detected pairs converts a whole-code frame
budget into an upper bound on their old weight. -/
theorem detected_pair_mass {P : Type*} (detected allPairs : Finset P)
    (inside : detected ⊆ allPairs) (old new : P → ℝ) (gain budget : ℝ)
    (increase : ∀ p ∈ detected, gain * old p ≤ new p)
    (nonnegative : ∀ p ∈ allPairs, 0 ≤ new p)
    (bound : ∑ p ∈ allPairs, new p ≤ budget) :
    gain * ∑ p ∈ detected, old p ≤ budget := by
  rw [mul_sum]
  exact (sum_le_sum increase).trans
    ((sum_le_sum_of_subset_of_nonneg inside (fun p hp _ => nonnegative p hp)).trans bound)

/-- Each normalized corner of the Fourier interpolation rectangle
has absolute coefficient at most the canonical product coefficient. -/
theorem corner_coefficient {I : Type*} (sites : Finset I) (factor : I → ℝ)
    (beta : ℝ) (h : ∀ i ∈ sites, |factor i| ≤ beta) :
    |∏ i ∈ sites, factor i| ≤ beta^sites.card := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ sites, beta := prod_le_prod (fun i _ => abs_nonneg (factor i)) h
    _ = _ := by simp

/-- If revealed physical coordinates distinguish every ordinary conflict,
the suffix words in each fixed prefix fiber form an ordinary code. -/
theorem revealed_fiber_separates {A B : Type*}
    (prefixNear : A → A → Prop) (suffixNear : B → B → Prop) (F : Set (A × B))
    (refl : ∀ a, prefixNear a a)
    (hit : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → prefixNear x.1 y.1 → suffixNear x.2 y.2 → x.1 ≠ y.1)
    (a : A) (u v : B) (hu : (a,u) ∈ F) (hv : (a,v) ∈ F) (different : u ≠ v) :
    ¬suffixNear u v := by
  intro bad
  exact hit (a,u) hu (a,v) hv (fun h => different (congrArg Prod.snd h)) (refl a) bad rfl

#print axioms SevenCycle.RotationPackets.constant_net_flow
#print axioms SevenCycle.RotationPackets.common_minimum
#print axioms SevenCycle.RotationPackets.disjoint_packets
#print axioms SevenCycle.RotationPackets.cross_mass
#print axioms SevenCycle.RotationPackets.paired_slice_mass
#print axioms SevenCycle.RotationPackets.exceptional_cardinality
#print axioms SevenCycle.RotationPackets.combined_handle_score
#print axioms SevenCycle.RotationPackets.detected_pair_mass
#print axioms SevenCycle.RotationPackets.corner_coefficient
#print axioms SevenCycle.RotationPackets.revealed_fiber_separates

end SevenCycle.RotationPackets
