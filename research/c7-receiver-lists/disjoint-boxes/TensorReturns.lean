import TensorCuts

/-!
The rank charge can be split between a contracted pair and the unused
directions on a third leg. All spaces in the argument are finite.
-/
namespace SevenCycle.TensorReturns
open Finset Module Submodule LinearMap SevenCycle.TensorCuts
noncomputable section
open Classical

variable {K X Y V D L I : Type} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {m : ℕ}

def spanAt (U : I → Space K V) (S : Set I) : Space K V := ⨆ i ∈ S, U i

def price (U : I → Space K V) (S : Set I) : ℝ := finrank K (spanAt U S)

omit [FiniteDimensional K V] in
theorem mono (U : I → Space K V) : Monotone (spanAt U) := by
  intro S T h
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

theorem money (U : I → Space K V) : Budget (price U) := by
  constructor
  · intro S T h
    exact Nat.cast_le.mpr (finrank_mono (mono U h))
  · intro S T
    have hu : spanAt U (S ∪ T) ≤ spanAt U S ⊔ spanAt U T := by
      refine iSup₂_le fun i hi => ?_
      rcases hi with h|h
      · exact le_sup_of_le_left (le_iSup₂_of_le i h le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le i h le_rfl)
    have h := le_inf (mono U (@Set.inter_subset_left _ S T))
      (mono U (@Set.inter_subset_right _ S T))
    unfold price
    norm_cast
    exact (Nat.add_le_add (finrank_mono hu) (finrank_mono h)).trans_eq
      (finrank_sup_add_finrank_inf_eq _ _)

theorem charge (U Z : Word m → Space K V) (d : Word m → ℕ)
    (off : ∀ x y, apart x y → U y ≤ Z x)
    (diag : ∀ x, finrank K (Z x) + d x ≤ finrank K ↥(Z x ⊔ U x)) :
    ∑ x, d x ≤ 2^m * finrank K V := by
  have p := budget_words _ (money U) (fun x => (d x:ℝ)) (by
    intro x S hs
    have low : spanAt U S ≤ Z x := iSup₂_le fun y hy => off _ _ (hs y hy)
    have h := gain (c:=1) low (d:=d x) (U:=U x) (by simpa [vol] using diag x)
    have hu : spanAt U S ⊔ U x ≤ spanAt U (insert x S) :=
      sup_le (mono U (Set.subset_insert _ _))
        (le_iSup₂_of_le x (Set.mem_insert _ _) le_rfl)
    simp only [vol,one_mul] at h
    unfold price
    exact_mod_cast h.trans (finrank_mono hu))
  have h : price U Set.univ - price U ∅ ≤ (finrank K V:ℝ) :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (finrank_le _))
  exact_mod_cast p.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem left_rank (u : Word m → X →ₗ[K] V) (g : Word m → V →ₗ[K] Y)
    (off : ∀ x y, apart x y → (g x).comp (u y) = 0) :
    ∑ x, finrank K ((g x).comp (u x)).range ≤ 2^m * finrank K V :=
  charge (fun x => (u x).range) (fun x => (g x).ker) _
    (fun x y h => range_le_ker_iff.mpr (off x y h)) (fun x => rank_increment (u x) (g x))

def free (l : Word m → L →ₗ[K] D) (Z : Word m → Space K D) (x : Word m) : Space K L :=
  (Z x).comap (l x)

theorem right_rank (l : Word m → L →ₗ[K] D) (Z : Word m → Space K D)
    (off : ∀ x y, apart x y → (l y).range ≤ Z x) :
    ∑ x, (finrank K L - finrank K (free l Z x)) ≤ 2^m * finrank K D := by
  refine charge (fun x => (l x).range) Z _ off (fun x => ?_)
  have h := rank_increment (l x) (Z x).mkQ
  rw [Submodule.ker_mkQ] at h
  have a := ((Z x).mkQ.comp (l x)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at a
  unfold free
  omega

theorem three_groups (u : Word m → X →ₗ[K] V) (g : Word m → V →ₗ[K] Y)
    (l : Word m → L →ₗ[K] D) (Z : Word m → Space K D)
    (off : ∀ x y, apart x y → (g x).comp (u y) = 0)
    (blocked : ∀ x y, apart x y → (l y).range ≤ Z x)
    (fills : ∀ x, finrank K (free l Z x) ≤ finrank K ((g x).comp (u x)).range) :
    7^m * finrank K L ≤ 2^m * (finrank K V + finrank K D) := by
  have a := left_rank u g off
  have b := right_rank l Z blocked
  have c : Fintype.card (Word m) = 7^m := by simp [Word,ZMod.card]
  rw [Nat.mul_add,←c,←card_univ,←smul_eq_mul,←sum_const]
  apply le_trans _ (Nat.add_le_add a b)
  rw [←sum_add_distrib]
  exact sum_le_sum fun x _ => by have k := fills x; omega

end

end SevenCycle.TensorReturns

#print axioms SevenCycle.TensorReturns.mono
#print axioms SevenCycle.TensorReturns.money
#print axioms SevenCycle.TensorReturns.charge
#print axioms SevenCycle.TensorReturns.left_rank
#print axioms SevenCycle.TensorReturns.right_rank
#print axioms SevenCycle.TensorReturns.three_groups
