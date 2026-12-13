import TensorDecoder

/-!
Weighted restrictions for noisy fitting matrices. Interpolation is
multiaffine after removing the diagonal of the error kernel.
-/
namespace SevenCycle.TensorSampling
open Finset SevenCycle.TensorCuts SevenCycle.TensorInformation SevenCycle.TensorDecoder
noncomputable section
open Classical
variable {I : Type} [Fintype I] {m : ℕ}

theorem restrict_bound {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (ha : ∀ i, |a i| ≤ 1) (S : Finset I) :
    ∑ i ∈ S, (a i ^ 2 / 2 - 2 * ∑ j ∈ S, E i j ^ 2) ≤
      (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  let N := M.submatrix (fun i : S => i.val) (fun i : S => i.val)
  have f : Fits (fun i : S => lab i.val) N b (fun i => a i.val)
      (fun i j => G i.val j.val) (fun i j => E i.val j.val) := by
    intro i j h
    simpa only [N,Matrix.submatrix_apply,Subtype.val_inj] using fit i.val j.val h
  have q := bits_bound f (fun i => ha _)
  have hr : (N.rank:ℝ) ≤ M.rank := Nat.cast_le.mpr (M.rank_submatrix_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2:ℝ)^m*((b:ℝ)+1)))
  rw [←sum_coe_sort]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) q
  intro i _
  rw [sum_coe_sort S (fun j => E i.val j ^ 2)]

def score (c : I → ℝ) (F : I → I → ℝ) (p : I → ℝ) :=
  (∑ i, p i * c i) - ∑ i, ∑ j, p i * p j * F i j

theorem affine (c : I → ℝ) (F : I → I → ℝ) (h : ∀ i, F i i = 0)
    (p : I → ℝ) (k : I) :
    score c F p = (1-p k)*score c F (Function.update p k 0) +
      p k * score c F (Function.update p k 1) := by
  unfold score
  rw [mul_sub,mul_sub,sub_add_sub_comm]
  congr 1
  · simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i = k <;> simp [e]
    ring
  · simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : i = k <;> by_cases d : j = k <;> simp [e,d,h] <;> ring

theorem interpolate (c : I → ℝ) (F : I → I → ℝ) (h : ∀ i, F i i = 0)
    (r : ℝ) (bound : ∀ S : Finset I, ∑ i ∈ S, (c i - ∑ j ∈ S, F i j) ≤ r)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : score c F p ≤ r := by
  have aux (T : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
      (ht : ∀ i ∉ T, q i = 0 ∨ q i = 1) : score c F q ≤ r := by
    induction T using Finset.induction_on generalizing q with
    | empty =>
      let S := univ.filter (fun i => q i = 1)
      have line (i : I) :
          q i*c i - ∑ j, q i * q j * F i j =
          if i ∈ S then c i - ∑ j ∈ S, F i j else 0 := by
        rcases ht i (by simp) with e | e
        · simp [S,e]
        · simp only [S,mem_filter,mem_univ,true_and,e,ite_true,one_mul,sum_filter]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rcases ht j (by simp) with d|d <;> simp [d]
      rw [score,←sum_sub_distrib]
      simp_rw [line]
      rw [Fintype.sum_extend_by_zero]
      exact bound S
    | @insert k T _ ih =>
      have sub (t : ℝ) (a : t = 0 ∨ t = 1) : score c F (Function.update q k t) ≤ r := by
        apply ih
        · intro i
          by_cases e : i = k
          · rcases a with rfl|rfl <;> simp [e]
          simpa [e] using hq i
        · intro i hi
          by_cases e : i = k
          · simpa [e] using a
          simpa [e] using ht i (by simp [e,hi])
      rw [affine c F h q k]
      linarith only [mul_le_mul_of_nonneg_left (sub 0 (Or.inl rfl)) (sub_nonneg.mpr (hq k).2),
        mul_le_mul_of_nonneg_left (sub 1 (Or.inr rfl)) (hq k).1]
  exact aux univ p hp (by simp)


def diagonal (a : I → ℝ) : ℝ := ∑ i, a i ^ 2

theorem weighted_bound {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (ha : ∀ i, |a i| ≤ 1) (zero : ∀ i, E i i = 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    score (fun i => a i^2/2) (fun i j => 2*E i j^2) p ≤
      (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  refine interpolate _ _ (by simp [zero]) _ ?_ p hp
  intro S
  simp only [←mul_sum]
  exact restrict_bound fit ha S

theorem sample_bound {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (ha : ∀ i, |a i| ≤ 1) (zero : ∀ i, E i i = 0)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    p * diagonal a / 2 - 2*p^2*total E ≤ (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  have h := weighted_bound fit ha zero (fun _ => p) (fun _ => hp)
  simp only [score,←mul_sum,←sum_div] at h
  unfold diagonal total
  linarith only [h]

theorem optimize {D F r : ℝ} (hd : 0 ≤ D) (hf : 0 ≤ F)
    (h : ∀ p : ℝ, 0 ≤ p ∧ p ≤ 1 → p * D / 2 - 2*p^2*F ≤ r) :
    D^2 ≤ (2*D+32*F)*r := by
  have hr : 0 ≤ r := by simpa using h 0 (by norm_num)
  by_cases dz : D = 0
  · rw [dz]
    simpa using (show 0 ≤ (2*0+32*F)*r by positivity)
  have dpos := lt_of_le_of_ne hd (Ne.symm dz)
  have hp : 0 < D + 8*F := by positivity
  have h' := h (D / (D+8*F)) ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩
  field_simp at h'
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ D+16*F by positivity),
    show 0 ≤ D^3*F by positivity]

theorem robust_rank {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (ha : ∀ i, |a i| ≤ 1) (zero : ∀ i, E i i = 0) :
    diagonal a ^ 2 ≤ (2*diagonal a + 32*total E) *
      ((2:ℝ)^m * ((b:ℝ)+1) * M.rank) :=
  optimize (by unfold diagonal; positivity) (by unfold total; positivity)
    (sample_bound fit ha zero)

end

end SevenCycle.TensorSampling

#print axioms SevenCycle.TensorSampling.restrict_bound
#print axioms SevenCycle.TensorSampling.affine
#print axioms SevenCycle.TensorSampling.interpolate
#print axioms SevenCycle.TensorSampling.weighted_bound
#print axioms SevenCycle.TensorSampling.sample_bound
#print axioms SevenCycle.TensorSampling.optimize
#print axioms SevenCycle.TensorSampling.robust_rank
