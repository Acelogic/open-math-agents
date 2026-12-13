import PairEstimate

/-!
The lower bounds needed for smaller alphabets are only products of
codes of size 3 at length one and 10 at length two.  After keeping
three quarters of a proposed common bound, the remaining constraints
hold simultaneously.
-/
namespace SevenCycle.PairMixture
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairBox
  SevenCycle.PairEstimate
noncomputable section

def floorCode : ℕ → ℝ
  | 0 => 1
  | 1 => 3
  | d+2 => 10 * floorCode d

theorem three (d : ℕ) : (3:ℝ)^d ≤ floorCode d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [floorCode]
  | one => simp [floorCode]
  | more d h _ =>
    rw [floorCode,pow_add]; nlinarith [show (0:ℝ) < 3^d by positivity]

theorem prod (d : ℕ) : (τ*p)^d ≤ (79/75) * floorCode d := by
  induction d using Nat.twoStepInduction with
  | zero => norm_num [floorCode]
  | one =>
    rw [floorCode,pow_one]
    unfold p u; nlinarith [bounds.2,τ_pos]
  | more d h _ =>
    rw [floorCode,pow_add]
    have t : 0 ≤ (τ*p)^d := pow_nonneg (mul_nonneg τ_pos.le p_pos.le) _
    linarith only [h,mul_le_mul_of_nonneg_left prod_small t]

theorem full_edge (s d : ℕ) (h : d ≤ s) {U η : ℝ} (hu : floorCode d ≤ U)
    (hd : 1 ≤ d) (hη : 0 ≤ η) (hη' : η ≤ 3/4) :
    1 - η + η*B s d ≤ U := by
  have hU : 3 ≤ U := by
    have hi := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hd
    rw [pow_one] at hi
    exact hi.trans ((three _).trans hu)
  have hh : (τ*p)^d ≤ 79/75*U :=
    (prod _).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hB : B s d ≤ 29/25*(79/75*U) := by
    rw [B,min_eq_right h,mul_assoc,← mul_pow]
    exact mul_le_mul r_small.le hh (pow_nonneg (mul_nonneg τ_pos.le p_pos.le) _)
      (by norm_num)
  have hx : 0 ≤ 29/25*(79/75*U)-1 := by linarith
  linarith only [hU,mul_le_mul_of_nonneg_left hB hη,mul_le_mul_of_nonneg_right hη' hx]

theorem short_edge (s d : ℕ) (hs : 1 ≤ s) (h : s < d) {U η : ℝ}
    (hu : floorCode d ≤ U) (hη : 0 ≤ η)
    (hc : η*(τ^d*p^s) ≤ 3/4*U) :
    1 - η + η*B s d ≤ U := by
  have hU : 9 ≤ U := by
    calc
      _ = (3:ℝ)^2 := by norm_num
      _ ≤ 3^d := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ U := (three _).trans hu
  rw [B,min_eq_left h.le]
  have hb := mul_le_mul r_small.le hc
    (mul_nonneg hη (mul_nonneg (pow_nonneg τ_pos.le _) (pow_nonneg p_pos.le _)))
    (by norm_num)
  linarith only [hb,hU,hη]

theorem price (s d : ℕ) {U Z : ℝ} (hc : Z ≤ (7/2:ℝ)^s * U) :
    (3*Z/(4*τ^(s+d)))*(τ^d*p^s) ≤ 3/4*U := by
  have ht := τ_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))
    (mul_nonneg (pow_nonneg ht.le d) (pow_nonneg p_pos.le s)))
  apply le_of_eq
  calc
    _ = 3 * U * (7/2*p)^s * τ^d := by rw [mul_pow]; ring
    _ = _ := by rw [show 7/2*p = τ by unfold p u; ring,pow_add]; ring

variable {I : Type} [DecidableEq I] [Fintype I]

def mixed (η : ℝ) (x : Vec I) :=
  (if x = 0 then 1-η else 0) + η*K (Fintype.card I) univ x

theorem mixed_zero (η : ℝ) : mixed η (0 : Vec I) = 1 := by
  rw [mixed,if_pos rfl,value_at_zero _ _ card_univ _ (by simp)]
  ring

theorem mixed_nonneg {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (x : Vec I) :
    0 ≤ mixed η x := by
  unfold mixed
  exact add_nonneg (by split <;> linarith) (mul_nonneg hη (nonneg _ _ _))

theorem mixed_near (η : ℝ) (x : Vec I) (h : x ≠ 0)
    (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) : mixed η x = 0 := by
  have he : ∃ i ∈ (univ : Finset I), x i ≠ 0 := by
    by_contra! he
    exact h (funext fun i => he i (mem_univ _))
  rw [mixed,if_neg h,vanishes _ _ card_univ x (fun i _ => hx i) he]
  ring

theorem mixed_box {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 3/4)
    (E : Finset I) (v : Vec I) (he : 1 ≤ fixed univ E) {U : ℝ}
    (hu : floorCode (free univ E) ≤ U)
    (hc : η*(τ^(free univ E)*p^(fixed univ E)) ≤ 3/4*U) :
    ∑ x ∈ box univ E v, mixed η x ≤ U := by
  simp only [mixed,sum_add_distrib,sum_ite_eq',←mul_sum]
  have h := mul_le_mul_of_nonneg_left (bound _ univ E v card_univ) hη
  change η*(∑ x ∈ box univ E v, K _ _ x) ≤ _ at h
  by_cases hd : free univ E = 0
  · rw [hd,floorCode] at hu
    by_cases ho : (0 : Vec I) ∈ box univ E v
    · rw [if_pos ho,sum_eq_single (0 : Vec I)]
      · rw [value_at_zero _ _ card_univ _ (by simp)]
        linarith
      · intro x hx hn
        apply vanishes _ _ card_univ
        · intro i hi
          have hei : i ∈ E := by
            by_contra hi'
            exact notMem_empty i ((card_eq_zero.mp hd : univ.filter (· ∉ E) = ∅) ▸
              (mem_filter.mpr ⟨hi,hi'⟩ : i ∈ univ.filter (· ∉ E)))
          have he1 := (mem_box _ _ _ _).mp hx i
          have he2 := (mem_box _ _ _ _).mp ho i
          simp only [if_pos hi,allowed,if_pos hei,edge,mem_insert,mem_singleton,
            Pi.zero_apply] at he1 he2
          rcases he1 with h1|h1 <;> rcases he2 with h2|h2 <;> rw [h1] <;> grind
        · by_contra! ht
          exact hn (funext fun i => ht i (mem_univ _))
      · exact fun hn => (hn ho).elim
    · rw [if_neg ho,zero_add]
      rw [hd,B,Nat.min_zero,pow_zero,pow_zero,mul_one,mul_one] at h
      exact h.trans ((mul_le_mul hη' r_small.le (by linarith [r_big]) (by norm_num)).trans
        (by linarith))
  have hd' : 1 ≤ free univ E := by omega
  apply le_trans (add_le_add (show (if (0 : Vec I) ∈ box univ E v then 1-η else 0) ≤ 1-η
    by split <;> linarith) h)
  rcases le_or_gt (free univ E) (fixed univ E) with hle|hlt
  · exact full_edge _ _ hle hu hd' hη hη'
  · exact short_edge _ _ he hlt hu hη hc

end

end SevenCycle.PairMixture

#print axioms SevenCycle.PairMixture.three
#print axioms SevenCycle.PairMixture.prod
#print axioms SevenCycle.PairMixture.full_edge
#print axioms SevenCycle.PairMixture.short_edge
#print axioms SevenCycle.PairMixture.price
#print axioms SevenCycle.PairMixture.mixed_zero
#print axioms SevenCycle.PairMixture.mixed_nonneg
#print axioms SevenCycle.PairMixture.mixed_near
#print axioms SevenCycle.PairMixture.mixed_box
