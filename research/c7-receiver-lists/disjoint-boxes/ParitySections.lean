import ErasureOrthogonal

/-! Bounds on a code using any collection of linear checks and any number of
syndrome values. No linearity of the original code is assumed. -/
namespace SevenCycle.ParitySections
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 SevenCycleDual
open SevenCycleFourier (theta theta_pos)
noncomputable section

abbrev Code {n} (C : Finset (Block n)) :=
  (strongPow (cycleGraph 7) n).IsIndepSet (C : Set (Block n))

def cost {n} (T : Finset (Block n)) : ℝ := ∑ s ∈ T, mass s

theorem section_bound {n} {C : Finset (Block n)} (ic : Code C)
    (T : Finset (Block n)) (fixed : ∀ s ∈ T, ∃ b, ∀ x ∈ C, dot s x = b) :
    cost T * C.card ≤ theta^n := by
  by_cases hn : C.Nonempty
  · have hp : 0 < (C.card:ℝ) := by exact_mod_cast hn.card_pos
    have h : cost T * (C.card:ℝ)^2 ≤ C.card * theta^n := by
      unfold cost
      rw [sum_mul,energy C ic]
      calc
        _ = ∑ s ∈ T, mass s * Complex.normSq (amplitude C s) := by
          apply sum_congr rfl
          intro s hs
          obtain ⟨b,hb⟩ := fixed s hs
          rw [constant_amplitude C s b hb]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun s _ _ => mul_nonneg (mass_nonneg _) (Complex.normSq_nonneg _)
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h]
  · simp [not_nonempty_iff_eq_empty.mp hn,pow_nonneg theta_pos.le]

/-- A label may determine any list of linear functionals of the word. -/
theorem fiber_bound {n L} {C : Finset (Block n)} (ic : Code C)
    (T : Finset (Block n)) (label : Block n → Fin L)
    (fixed : ∀ s ∈ T, ∀ j, ∃ b, ∀ x ∈ C, label x = j → dot s x = b) :
    cost T * C.card ≤ (L:ℝ)*theta^n := by
  let F := fun j => C.filter fun x => label x=j
  have each (j) : cost T * (F j).card ≤ theta^n := by
    apply section_bound (C:=F j) _ T
    · intro s hs
      obtain ⟨b,hb⟩ := fixed s hs j
      refine ⟨b,?_⟩
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact hb x hx he
    · have sub : F j ⊆ C := filter_subset _ _
      exact fun x hx y hy => ic (sub hx) (sub hy)
  have count : (C.card:ℝ) = ∑ j, ((F j).card:ℝ) := by
    have h := card_eq_sum_card_fiberwise (s:=C) (t:=univ) (f:=label) (fun _ _ => mem_univ _)
    exact_mod_cast h
  rw [count,mul_sum]
  exact (sum_le_sum fun j _ => each j).trans_eq (by simp)

def disjoint {m n} (s : Fin m → Block n) :=
  ∀ i, ∀ j k, s j i ≠ 0 → s k i ≠ 0 → j = k

def combine {m n} (s : Fin m → Block n) (u : Block m) : Block n :=
  fun i => ∑ j, u j * s j i

theorem combine_dot {m n} (s : Fin m → Block n) (u : Block m) (x : Block n) :
    dot (combine s u) x = ∑ j, u j * dot (s j) x := by
  simp only [dot,combine,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem pivot {m n} {s : Fin m → Block n} (sep : disjoint s)
    (u : Block m) {i} {j} (h : s j i ≠ 0) : combine s u i = u j * s j i := by
  unfold combine
  apply sum_eq_single_of_mem j (mem_univ _)
  intro k _ ne
  rw [show s k i = 0 by by_contra hk; exact ne (sep i k j hk h),mul_zero]

theorem combine_injective {m n} {s : Fin m → Block n} (sep : disjoint s)
    (nz : ∀ j, s j ≠ 0) : Function.Injective (combine s) := by
  intro u v he
  funext j
  obtain ⟨i,hi⟩ : ∃ i, s j i ≠ 0 := by
    by_contra! h
    exact nz j (funext h)
  have h := congrFun he i
  rw [pivot sep u hi,pivot sep v hi] at h
  have cancel : ∀ a b z : Letter, z ≠ 0 → a*z=b*z → a=b := by decide +kernel
  exact cancel _ _ _ hi h

def rowCost {n} (s : Block n) : ℝ := ∑ t : Letter, mass (fun i => t*s i)

theorem mass_factor {m n} {s : Fin m → Block n} (sep : disjoint s) (u : Block m) :
    mass (combine s u) = ∏ j, mass (fun i => u j*s j i) := by
  unfold mass
  rw [prod_comm (s:=univ) (t:=univ) (f:=fun (j : Fin m) (i : Fin n) => w (u j * s j i))]
  apply prod_congr rfl
  intro i _
  by_cases active : ∃ j, s j i ≠ 0
  · obtain ⟨j,hj⟩ := active
    rw [pivot sep u hj]
    symm
    apply prod_eq_single_of_mem j (mem_univ _)
    intro k _ ne
    rw [show s k i = 0 by by_contra hk; exact ne (sep i k j hk hj),mul_zero,w_zero]
  · push Not at active
    simp [combine,active,w_zero]

theorem separated_cost {m n} {s : Fin m → Block n} (sep : disjoint s)
    (nz : ∀ j, s j ≠ 0) :
    cost (univ.image (combine s)) = ∏ j, rowCost (s j) := by
  unfold cost rowCost
  rw [sum_image (combine_injective sep nz).injOn]
  simp_rw [mass_factor sep]
  exact (Fintype.prod_sum (κ:=fun _ : Fin m => Letter)
    (fun j t => mass (fun i => t*s j i))).symm

/-- Arbitrary overlapping checks with repeated linear combinations counted once.
The entire syndrome vector can be specified by one label. -/
theorem overlapping {m n L} {C : Finset (Block n)} (ic : Code C)
    (s : Fin m → Block n) (label : Block n → Fin L)
    (decode : Fin L → Block m) (known : ∀ x ∈ C, ∀ j, dot (s j) x = decode (label x) j) :
    cost (univ.image (combine s)) * C.card ≤ (L:ℝ)*theta^n := by
  apply fiber_bound ic _ label
  intro t ht j
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  refine ⟨∑ i, u i * decode j i,?_⟩
  intro x hx he
  rw [combine_dot]
  simp_rw [known x hx,he]

theorem separated {m n L} {C : Finset (Block n)} (ic : Code C)
    (s : Fin m → Block n) (sep : disjoint s) (nz : ∀ j, s j ≠ 0)
    (label : Block n → Fin L) (decode : Fin L → Block m)
    (known : ∀ x ∈ C, ∀ j, dot (s j) x = decode (label x) j) :
    (∏ j, rowCost (s j)) * C.card ≤ (L:ℝ)*theta^n := by
  rw [← separated_cost sep nz]
  exact overlapping ic s label decode known

def CheapCover (r : ℝ) : Prop :=
  ∀ k : ℕ, ∀ C : Finset (Block (k+1)), Code C →
    ∃ (m L : ℕ) (s : Fin m → Block (k+1)) (label : Block (k+1) → Fin L)
      (decode : Fin L → Block m), 0 < L ∧
      (∀ x ∈ C, ∀ j, dot (s j) x = decode (label x) j) ∧
      (L:ℝ)*r^(k+1) ≤ cost (univ.image (combine s))

theorem cheap_count {r : ℝ} (hr : 1 < r) (h : CheapCover r)
    {k} (C : Finset (Block (k+1))) (ic : Code C) :
    (C.card:ℝ) ≤ (theta/r)^(k+1) := by
  obtain ⟨m,L,s,label,decode,pos,known,hc⟩ := h k C ic
  have hp : 0 < (L:ℝ) := by exact_mod_cast pos
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < r) _)).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  have hl := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg C.card)).trans
    (overlapping ic s label decode known)
  linarith only [hl]

theorem gap_of_cheap {r : ℝ} (hr : 1 < r) (h : CheapCover r) :
    shannonCapacity (cycleGraph 7) < lovaszThetaOddCycle 7 := by
  have hp : 0 < r := by linarith
  apply lt_of_le_of_lt (b:=theta/r)
  · unfold shannonCapacity
    apply ciSup_le
    intro k
    obtain ⟨C,hC⟩ := (strongPow (cycleGraph 7) (k+1)).exists_isNIndepSet_indepNum
    have hn : ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) ≤ (theta/r)^(k+1) :=
      (show ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) = (C.card:ℝ) by
        exact_mod_cast hC.card_eq.symm).le.trans (cheap_count hr h C hC.isIndepSet)
    rw [one_div, ← Nat.cast_succ]
    exact (Real.rpow_le_rpow (by positivity) hn (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (div_nonneg theta_pos.le hp.le) (Nat.succ_ne_zero k))
  · exact div_lt_self theta_pos hr

#print axioms SevenCycle.ParitySections.section_bound
#print axioms SevenCycle.ParitySections.fiber_bound
#print axioms SevenCycle.ParitySections.combine_dot
#print axioms SevenCycle.ParitySections.pivot
#print axioms SevenCycle.ParitySections.combine_injective
#print axioms SevenCycle.ParitySections.mass_factor
#print axioms SevenCycle.ParitySections.separated_cost
#print axioms SevenCycle.ParitySections.overlapping
#print axioms SevenCycle.ParitySections.separated
#print axioms SevenCycle.ParitySections.cheap_count
#print axioms SevenCycle.ParitySections.gap_of_cheap
end
end SevenCycle.ParitySections
