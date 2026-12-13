import TensorBiasLower

/-!
Apply the arbitrary-arity scalar comparison to the seven-cycle. A matrix
may have zeros on part of its diagonal. Its rank still pays for all
remaining labels, with the same factor 2^m as for complete diagonals.
-/
namespace SevenCycle.TensorPartition
open Finset Module Submodule SevenCycle.TensorFusion SevenCycle.TensorCuts
  SevenCycle.TensorBias SevenCycle.TensorBiasUpper SevenCycle.TensorBiasLower
noncomputable section
open Classical
variable {V K I : Type} [Field K] {m : ℕ}

def dim (M : Matrix V V K) (S : Set V) : ℝ :=
  finrank K (span K (M.col '' S))

variable [Fintype V]

theorem dim_budget (M : Matrix V V K) : Budget (dim M) := by
  constructor
  · intro S T h
    exact Nat.cast_le.mpr (finrank_mono (span_mono (Set.image_mono h)))
  · intro S T
    let U := span K (M.col '' S)
    let W := span K (M.col '' T)
    have sub : span K (M.col '' (S ∩ T)) ≤ U ⊓ W :=
      le_inf (span_mono (Set.image_mono Set.inter_subset_left))
        (span_mono (Set.image_mono Set.inter_subset_right))
    have d := Submodule.finrank_sup_add_finrank_inf_eq U W
    have h := finrank_mono sub
    unfold dim
    rw [Set.image_union,span_union]
    norm_cast
    exact (Nat.add_le_add_left h _).trans_eq d

theorem gain_col (M : Matrix V V K) (u : V) (S : Set V)
    (h : ∀ v ∈ S, M u v = 0) (hd : M u u ≠ 0) :
    dim M S + 1 ≤ dim M (insert u S) := by
  let p : (V → K) →ₗ[K] K := LinearMap.proj u
  have old : span K (M.col '' S) ≤ p.ker := by
    rw [span_le]
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv
  have bigger : span K (M.col '' S) < span K (M.col '' insert u S) := by
    apply lt_of_le_not_ge (span_mono (Set.image_mono (Set.subset_insert u S)))
    intro e
    have hm : M.col u ∈ span K (M.col '' insert u S) :=
      subset_span (Set.mem_image_of_mem M.col (Set.mem_insert _ _))
    have k := old (e hm)
    exact hd k
  unfold dim
  exact_mod_cast (Submodule.finrank_lt_finrank_of_lt bigger)

theorem active_cols (M : Matrix (Word m) (Word m) K)
    (hz : ∀ x y, apart x y → M x y = 0)
    (S : Finset (Word m)) (hs : ∀ x ∈ S, M x x ≠ 0) : S.card ≤ 2^m * M.rank := by
  let g := fun x => if x ∈ S then (1:ℝ) else 0
  have p := budget_words _ (dim_budget M) g (by
    intro x A h
    unfold g
    split
    · rename_i hx
      exact gain_col M x A (fun y hy => hz x y (h y hy)) (hs _ hx)
    rw [add_zero]
    exact (dim_budget M).mono (Set.subset_insert _ _))
  have e : ∑ x, g x = (S.card:ℝ) := by simp [g]
  rw [e] at p
  unfold dim at p
  rw [Set.image_univ,Set.image_empty,span_empty,finrank_bot,Nat.cast_zero,
    sub_zero,←Matrix.rank_eq_finrank_span_cols] at p
  exact_mod_cast p

def limit (S : Finset (Word m)) : ℕ := (S.card + (2^m-1)) / 2^m

theorem delete (K : Type) [Field K] (m : ℕ) :
    Deletion K (@apart m) limit := by
  have hp : 0 < (2:ℕ)^m := by positivity
  refine ⟨?_,?_⟩
  · simp only [limit,card_empty,zero_add]
    exact Nat.div_eq_of_lt (by omega)
  intro M hz S
  let D := S.filter fun v => M v v = 0
  let C := S.filter fun v => M v v ≠ 0
  have hs : D.card + C.card = S.card := card_filter_add_card_filter_not (s:=S) _
  have le := active_cols M hz C (fun x h => (mem_filter.mp h).2)
  have h : S.card + (2^m-1) ≤ 2^m*M.rank + (D.card+(2^m-1)) := by omega
  exact (Nat.div_le_div_right h).trans_eq (Nat.mul_add_div hp _ _)

theorem limit_mul (S : Finset (Word m)) : S.card ≤ 2^m * limit S := by
  have hp : 0 < (2:ℕ)^m := by positivity
  rw [limit,Nat.mul_comm]
  have z := Nat.mod_lt (S.card+(2^m-1)) hp
  have eq := Nat.mod_add_div (S.card+(2^m-1)) (2^m)
  rw [Nat.mul_comm (2^m) _] at eq
  omega

variable [Fintype I] [Fintype K]

theorem partition_bound (T : (I → Word m) → K)
    (safe : Safe apart univ (fun w => T w ≠ 0)) (hd : ∀ v, T (fun _ => v) ≠ 0)
    {i : I} {r : ℕ} (p : Oriented T i r)
    (large : ((Fintype.card I-1:ℕ):ℝ)^(7^m) < q K) :
    7^m ≤ 2^m * r := by
  have hz (x : Word m) : ¬ apart x x := by
    rintro ⟨j,h⟩
    exact h.1 (sub_self _)
  have q1 : 1 < q K := q_big
  have h := compare (delete K m) hz T safe hd p
  have card : Fintype.card (Word m) = 7^m := by simp [Word,ZMod.card]
  rw [card] at h
  have rr : limit (univ : Finset (Word m)) ≤ r := by
    by_contra! hl
    have t := pow_le_pow_right₀ q1.le (Nat.succ_le_of_lt hl)
    rw [pow_succ'] at t
    exact (mul_lt_mul_of_pos_right large (pow_pos q_pos r)).not_ge (t.trans h)
  have f := limit_mul (univ : Finset (Word m))
  rw [card_univ,card] at f
  exact f.trans (Nat.mul_le_mul_left _ rr)

end

end SevenCycle.TensorPartition

#print axioms SevenCycle.TensorPartition.dim_budget
#print axioms SevenCycle.TensorPartition.gain_col
#print axioms SevenCycle.TensorPartition.active_cols
#print axioms SevenCycle.TensorPartition.delete
#print axioms SevenCycle.TensorPartition.limit_mul
#print axioms SevenCycle.TensorPartition.partition_bound
