import ThreeDistinct
import PairTheta

/-!
At every sufficiently large length 7 j! this real, fixed-cardinality
system admits a score above any prescribed exponential of base below τ.
-/
namespace SevenCycle.ThreeCofinal
open Finset SevenCycle.PairSeed SevenCycle.PairBalanced SevenCycle.PairRelaxation
  SevenCycle.FlatProduct SevenCycle.ThreeMoment SevenCycle.ThreeDistinct
noncomputable section
variable {V I : Type} [Fintype V] {r : V → Words I} {M : ℝ}
  {X : V → V → ℝ} {Y : V → V → V → ℝ}

theorem bound [Fintype I] [DecidableEq I] [Nonempty V]
    (h : Core r M X Y) : M ≤ τ^(Fintype.card I) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have a : PSD X := by
    intro v
    have u := (pair_pos h x).dotProduct_mulVec_nonneg v
    simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,mul_sum] at u
    apply le_trans u
    apply le_of_eq
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have t := (PairTheta.tensor a r univ).2
  have e (i : V) : ∑ j, PairTheta.lift X r univ i j = 1 := by
    rw [sum_eq_single i]
    · simp [PairTheta.lift,h.diag,PairTheta.H_zero]
    · intro j _ hj
      by_cases near : Close (r i-r j)
      · simp [PairTheta.lift,h.sep i j (Ne.symm hj) near]
      unfold Close at near
      rw [not_forall] at near
      obtain ⟨l,hl⟩ := near
      rw [PairTheta.lift,prod_eq_zero (mem_univ l) (PairTheta.H_far _ hl),mul_zero]
    · simp
  simp only [score,h.row,e,sum_const,nsmul_eq_mul,card_univ,mul_one] at t
  rw [mul_comm (τ^_)] at t
  exact le_of_mul_le_mul_left t (by exact_mod_cast Fintype.card_pos)

theorem attained {m : ℕ} (hm : 20 ≤ m) :
    ∃ M X Y, Law (readWord m) M X Y ∧
      τ^(7*m) / (100*((7:ℝ)*m+1)^7) ≤ M ∧ M ≤ τ^(7*m) := by
  obtain ⟨x,hx⟩ := ThreeBalanced.populated m
  let _ : Nonempty (Class m) := ⟨⟨x,hx⟩⟩
  obtain ⟨M,X,Y,h,q⟩ := ThreeDistinct.feasible hm
  exact ⟨M,X,Y,h,q,by simpa using bound h.toCore⟩

theorem beats {b : ℝ} (hb : 0 < b) (ht : b < τ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → b^n < τ^n / (100*((n:ℝ)+1)^7) := by
  have d := (one_lt_div hb).mpr ht
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 7 d).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12800))
  obtain ⟨s,hs⟩ := Filter.eventually_atTop.mp ev
  refine ⟨s+1,?_⟩
  intro n hn
  have t : (n:ℝ)^7/(τ/b)^n < 1/12800 := hs n (by omega)
  have w := (div_lt_div_iff₀ (pow_pos (div_pos τ_pos hb) _) (by norm_num : (0:ℝ)<12800)).mp t
  rw [one_mul,div_pow,lt_div_iff₀ (pow_pos hb n)] at w
  have high : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have e : ((n:ℝ)+1)^7 ≤ (2*(n:ℝ))^7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [lt_div_iff₀ (by positivity)]
  rw [mul_pow] at e
  linarith only [w,mul_le_mul_of_nonneg_right e (pow_pos hb n).le]

theorem factorial {b : ℝ} (hb : 0 < b) (ht : b < τ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∃ M X Y, Law (readWord j.factorial) M X Y ∧
        b^(7*j.factorial) < M ∧ M ≤ τ^(7*j.factorial) := by
  obtain ⟨s,hs⟩ := beats hb ht
  refine ⟨s+20,?_⟩
  intro j hj
  have a := Nat.self_le_factorial j
  obtain ⟨M,X,Y,h,d,e⟩ := attained (m:=j.factorial) (by omega)
  have q := hs (7*j.factorial) (by omega)
  push_cast at q
  exact ⟨M,X,Y,h,q.trans_le d,e⟩

theorem obstruction :
    ¬ ∃ b : ℝ, 0 < b ∧ b < τ ∧ ∀ J : ℕ, ∃ j ≥ J,
      ∀ M X Y, Law (readWord j.factorial) M X Y → M ≤ b^(7*j.factorial) := by
  rintro ⟨b,hb,ht,h⟩
  obtain ⟨J,w⟩ := factorial hb ht
  obtain ⟨j,hj,t⟩ := h J
  obtain ⟨M,X,Y,feas,hM,_⟩ := w j hj
  exact (not_lt_of_ge (t M X Y feas)) hM

end

end SevenCycle.ThreeCofinal

#print axioms SevenCycle.ThreeCofinal.bound
#print axioms SevenCycle.ThreeCofinal.attained
#print axioms SevenCycle.ThreeCofinal.beats
#print axioms SevenCycle.ThreeCofinal.factorial
#print axioms SevenCycle.ThreeCofinal.obstruction
