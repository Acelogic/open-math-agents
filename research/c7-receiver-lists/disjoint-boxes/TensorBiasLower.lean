import TensorBiasUpper

/-!
An oriented partition summand has a nonempty factor not using the
distinguished leg. Killing one such factor from each summand suffices.
-/
namespace SevenCycle.TensorBiasLower
open Finset Module SevenCycle.TensorFusion SevenCycle.TensorBias SevenCycle.TensorBiasUpper
noncomputable section
open Classical

variable {I V K J : Type} [Field K]

structure Factor (I V K : Type) [Field K] where
  vars : Finset I
  nonempty : vars.Nonempty
  f : (I → Vec V K) → K
  active : ∀ i ∈ vars, ∀ x, ∃ L : Vec V K →ₗ[K] K, ∀ u, f (Function.update x i u) = L u
  inactive : ∀ i ∉ vars, ∀ x u, f (Function.update x i u) = f x

variable [Fintype V] [Fintype K]

theorem constraints (F : J → Factor I V K) (S : Finset J) (i : I)
    (active : ∀ j ∈ S, i ∈ (F j).vars) (x : I → Vec V K) :
    1 / q K ^ S.card ≤ avg (fun u => test (∀ j ∈ S, (F j).f (Function.update x i u) = 0)) := by
  choose L h using fun j : S => (F j).active i (active _ j.property) x
  let M : Vec V K →ₗ[K] (S → K) := LinearMap.pi L
  have r : finrank K M.range ≤ S.card := by
    simpa using (Submodule.finrank_le M.range)
  apply le_trans _ (avg_mono (f:=fun u => test (M u = 0)) (by
    intro u
    refine test_le ?_
    intro e j hj
    rw [h ⟨j,hj⟩]
    exact congrFun e ⟨j,hj⟩))
  rw [avg_kernel]
  exact one_div_le_one_div_of_le (pow_pos q_pos _) (pow_le_pow_right₀ q_big.le r)

variable [Fintype I]

theorem common_zeros (F : J → Factor I V K) (S : Finset J) (A : Finset I)
    (inside : ∀ j ∈ S, (F j).vars ⊆ A) :
    1 / q K ^ S.card ≤ avg (fun x => test (∀ j ∈ S, (F j).f x = 0)) := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    have h : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨i,hi⟩ := (F j).nonempty
      exact notMem_empty i (inside j hj hi)
    rw [h]
    simp [test,avg_const]
  | @insert i A _ ih =>
    let B := S.filter (fun j => i ∈ (F j).vars)
    let D := S.filter (fun j => i ∉ (F j).vars)
    have card : B.card + D.card = S.card := card_filter_add_card_filter_not (s:=S) (fun j => i ∈ (F j).vars)
    have sub (j) (hj : j ∈ D) : (F j).vars ⊆ A := by
      obtain ⟨u,v⟩ := mem_filter.mp hj
      intro k hk
      exact (mem_insert.mp (inside j u hk)).resolve_left (by rintro rfl; contradiction)
    have hp := pow_pos (q_pos (K:=K)) B.card
    rw [avg_update i,←card,pow_add,←one_div_mul_one_div]
    apply le_trans (mul_le_mul_of_nonneg_left (ih D sub) (one_div_nonneg.mpr hp.le))
    rw [←avg_mul]
    apply avg_mono
    intro x
    by_cases h : ∀ j ∈ D, (F j).f x = 0
    · rw [show test (∀ j ∈ D, (F j).f x = 0) = 1 from if_pos h,mul_one]
      refine le_trans (constraints F B i (fun j hj => (mem_filter.mp hj).2) x) ?_
      refine avg_mono fun u => test_le fun e j hj => ?_
      by_cases t : i ∈ (F j).vars
      · exact e _ (mem_filter.mpr ⟨hj,t⟩)
      rw [(F j).inactive _ t]
      exact h j (mem_filter.mpr ⟨hj,t⟩)
    · rw [show test (∀ j ∈ D, (F j).f x = 0) = 0 from if_neg h,mul_zero]
      exact (avg_const (X:=Vec V K) 0).symm.le.trans (avg_mono fun _ => test_nonneg _)

def Oriented (T : (I → V) → K) (i : I) (r : ℕ) : Prop :=
  ∃ (F : Fin r → Factor I V K) (H : Fin r → (I → Vec V K) → K),
    (∀ j, i ∉ (F j).vars) ∧ ∀ x, eval univ T x = ∑ j, (F j).f x * H j x

theorem bias_lower {T : (I → V) → K} {i : I} {r : ℕ} (p : Oriented T i r) :
    1 / q K ^ r ≤ bias univ T i := by
  obtain ⟨F,H,h,e⟩ := p
  have t := common_zeros F univ univ (fun j _ => subset_univ _)
  rw [card_univ,Fintype.card_fin] at t
  apply le_trans t
  refine avg_mono fun x => test_le fun z => ?_
  funext v
  let u : Vec V K := fun w => if v = w then 1 else 0
  have a := e (Function.update x i u)
  have f (j) : (F j).f (Function.update x i u) = 0 :=
    ((F j).inactive _ (h j) _ _).trans (z j (mem_univ j))
  rw [eval_update _ _ (mem_univ i)] at a
  simp only [f,zero_mul,sum_const_zero] at a
  simpa [u,mul_ite] using a

theorem compare {far : V → V → Prop} {ν : Finset V → ℕ} (bound : Deletion K far ν)
    (hf : ∀ v, ¬ far v v) (T : (I → V) → K) (safe : Safe far univ (fun w => T w ≠ 0))
    (hd : ∀ v, T (fun _ => v) ≠ 0) {i : I} {r : ℕ} (p : Oriented T i r) :
    q K ^ ν univ ≤ ((Fintype.card I - 1:ℕ):ℝ)^Fintype.card V * q K ^ r := by
  have a := bias_bound bound hf univ T safe i (mem_univ i) univ
    (fun v _ => by rw [diag_univ]; exact hd v)
  simp only [card_univ] at a
  have hp := pow_pos (q_pos (K:=K)) r
  rw [←div_le_iff₀ hp,←mul_one_div]
  exact (mul_le_mul_of_nonneg_left (bias_lower p) (pow_nonneg q_pos.le _)).trans a

end

end SevenCycle.TensorBiasLower

#print axioms SevenCycle.TensorBiasLower.constraints
#print axioms SevenCycle.TensorBiasLower.common_zeros
#print axioms SevenCycle.TensorBiasLower.bias_lower
#print axioms SevenCycle.TensorBiasLower.compare
