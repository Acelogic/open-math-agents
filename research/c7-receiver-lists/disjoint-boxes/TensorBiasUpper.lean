import TensorBias

/-!
The scalar obstruction for sums of partition terms. The parameter ν may
be graph minrank on each induced subgraph, or any lower bound satisfying
the same deletion inequality. The field-size loss is explicit.
-/
namespace SevenCycle.TensorBiasUpper
open Finset SevenCycle.TensorFusion SevenCycle.TensorBias
noncomputable section
open Classical

variable {I V K : Type} [Fintype I] [Fintype V] [Field K] [Fintype K]

def Deletion (K : Type) [Field K] (far : V → V → Prop) (ν : Finset V → ℕ) : Prop :=
  ν ∅ = 0 ∧ ∀ (M : Matrix V V K), (∀ u v, far u v → M u v = 0) →
    ∀ S : Finset V, ν S ≤ M.rank + ν (S.filter fun v => M v v = 0)

omit [Fintype V] in
theorem expansion (S : Finset V) (a : ℝ) :
    (∑ D ∈ S.powerset, a^D.card) = (a+1)^S.card := by
  simpa using (Finset.prod_add (fun _ => a) (fun _ => (1:ℝ)) S).symm

theorem account {far : V → V → Prop} {ν : Finset V → ℕ} (bound : Deletion K far ν)
    (A : Finset I) (T : (I → V) → K) {i j : I} (hne : i ≠ j) (hj : j ∈ A)
    (hf : ∀ w, T w ≠ 0 → ¬ far (w i) (w j)) (S : Finset V) :
    q K^ν S * bias A T i ≤
      ∑ D ∈ S.powerset, q K^ν D * bias (A.erase j) (merge T i j D) i := by
  rw [bias_pair _ _ hne hj,←avg_mul]
  let f (D : Finset V) (x : I → Vec V K) :=
    q K^ν D * test (row (A.erase j) (merge T i j D) i x = 0)
  have g (D : Finset V) : q K^ν D * bias (A.erase j) (merge T i j D) i = avg (f D) :=
    (avg_mul _ _).symm
  simp_rw [g]
  rw [←avg_sum]
  refine avg_mono fun x => ?_
  let M := block A T i j x
  let D := S.filter (fun v => M v v = 0)
  have hb : ν S ≤ M.rank + ν D := bound.2 M (fun _ _ e => block_zero A T hf x e) S
  have he : row (A.erase j) (merge T i j D) i x = 0 := by
    funext v
    rw [merge_row]
    split
    · rename_i h
      exact (mem_filter.mp h).2
    rfl
  have hp := q_pos (K:=K)
  have e : f D x = q K^ν D := by simp [f,test,he]
  apply le_trans _ (single_le_sum (f:=fun D => f D x)
    (fun _ _ => mul_nonneg (pow_nonneg hp.le _) (test_nonneg _))
    (show D ∈ S.powerset from mem_powerset.mpr (filter_subset _ _)))
  rw [e,← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos hp M.rank),mul_comm,←pow_add]
  exact pow_le_pow_right₀ q_big.le hb

theorem bias_bound {far : V → V → Prop} {ν : Finset V → ℕ} (bound : Deletion K far ν)
    (hf : ∀ v, ¬ far v v)
    (A : Finset I) (T : (I → V) → K) (safe : Safe far A (fun w => T w ≠ 0))
    (i : I) (hi : i ∈ A) (S : Finset V) (hd : ∀ v ∈ S, diag A T v ≠ 0) :
    q K ^ ν S * bias A T i ≤ ((A.card-1:ℕ):ℝ)^S.card := by
  induction A using Finset.strongInductionOn generalizing T i S
  · rename_i A ih
    by_cases hbig : 1 < A.card
    · obtain ⟨a,ha,b,hb,hne,h⟩ := pair hf safe hbig
      rw [bias_eq _ T hi ha]
      apply le_trans (account bound A T hne hb h S)
      let B := A.erase b
      have e : ((A.card-1:ℕ):ℝ) = ((B.card-1:ℕ):ℝ)+1 := by
        have c : B.card = A.card - 1 := card_erase_of_mem hb
        exact_mod_cast (show A.card - 1 = B.card - 1 + 1 by omega)
      rw [e,←expansion]
      refine sum_le_sum fun D hD => ?_
      exact ih B (erase_ssubset hb) (merge T a b D) (merge_safe safe ha hne D)
        a (mem_erase.mpr ⟨hne,ha⟩) D (fun v hv => by
          rw [merge_diag A T ha hb hne hv]
          exact hd _ (mem_powerset.mp hD hv))
    · have e : A = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => card_le_one.mp (not_lt.mp hbig) j hj i hi,by rintro rfl; exact hi⟩
      subst A
      by_cases h : S.Nonempty
      · obtain ⟨v,hv⟩ := h
        have no (x : I → Vec V K) : row {i} T i x ≠ 0 := by
          intro z
          apply hd _ hv
          rw [←singleton_row i T x v,z]
          rfl
        simp [bias,test,no,avg_const]
      · rw [not_nonempty_iff_eq_empty.mp h,bound.1,pow_zero,one_mul,card_empty,pow_zero]
        rw [bias,←avg_const (X:=I → Vec V K) 1]
        exact avg_mono fun _ => by unfold test; split <;> norm_num

end

end SevenCycle.TensorBiasUpper

#print axioms SevenCycle.TensorBiasUpper.expansion
#print axioms SevenCycle.TensorBiasUpper.account
#print axioms SevenCycle.TensorBiasUpper.bias_bound
