import FlatSparse

/-!
All nonzero differences in a Hamming ball can be deleted at once.
The radius is independent of the required strength of the marginals.
-/
namespace SevenCycle.FlatDistance
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatMaximum SevenCycle.FlatSparse
noncomputable section

variable {I : Type} [Fintype I]

def wt (x : Words I) := (univ.filter (fun i => x i ≠ 0)).card
def q (a : Letter) : ℝ := if a = 0 then 1 else 1/30

theorem tilt (x : Words I) :
    ∏ i, q (x i) = (1:ℝ) / 30^wt x := by
  have h (i : I) : q (x i) = if x i ≠ 0 then 1/30 else 1 := by
    by_cases w : x i = 0 <;> simp [w,q]
  simp only [h,←prod_filter,prod_const,div_pow,one_pow,wt]

theorem volume {r : ℕ} (S : Finset (Words I)) (hs : ∀ x ∈ S, wt x ≤ r) :
    (S.card : ℝ) ≤ 30^r * (6/5:ℝ)^(Fintype.card I) := by
  classical
  have h (x : Words I) (hx : x ∈ S) : 1 ≤ 30^r * ∏ i, q (x i) := by
    rw [tilt,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (hs x hx)
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ S, 30^r * ∏ i, q (x i) := sum_le_sum h
    _ ≤ ∑ x : Words I, 30^r * ∏ i, q (x i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro x _ _
      rw [tilt]; positivity
    _ = _ := by
      rw [←mul_sum,←Fintype.prod_sum (fun (_ : I) => q)]
      have eq : ∑ a, q a = 6/5 := by
        rw [sum_seven]
        norm_num [q,
          (by decide : (1 : Letter) ≠ 0),
          (by decide : (2 : Letter) ≠ 0),
          (by decide : (3 : Letter) ≠ 0),
          (by decide : (4 : Letter) ≠ 0),
          (by decide : (5 : Letter) ≠ 0),
          (by decide : (6 : Letter) ≠ 0)]
      simp only [eq,prod_const,card_univ]

theorem rate : (30:ℝ)^33 * ((6/5)*u)^200 ≤ 54/100 := by
  have d : u ≤ 3317668/7000000 := by unfold u; linarith [bounds.2]
  have := u_pos
  calc
    _ ≤ (30:ℝ)^33 * ((6/5)*(3317668/7000000))^200 := by gcongr
    _ ≤ _ := by norm_num

theorem small {n r : ℕ} (hn : 2200 ≤ n) (hr : 200*r ≤ 33*n) :
    (30:ℝ)^r * ((6/5)*u)^n ≤ 1/256 := by
  have h : (54/100:ℝ)^11 ≤ 1/256 := by norm_num
  have := u_pos
  apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) (by positivity)
  calc
    _ = 30^(200*r) * (((6/5)*u)^200)^n := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm r,mul_comm n]
    _ ≤ (30^33 * ((6/5)*u)^200)^n := by
      rw [mul_pow (30^33:ℝ),←pow_mul (30:ℝ) 33 n]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ ≤ (54/100:ℝ)^n := pow_le_pow_left₀ (by positivity) rate _
    _ ≤ ((54/100:ℝ)^11)^200 := by
      rw [←pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

theorem enough {r : ℕ} (hn : 2200 ≤ Fintype.card I) (hr : 200*r ≤ 33*Fintype.card I)
    (S : Finset (Words I)) (hs : ∀ x ∈ S, wt x ≤ r) :
    S.card * u^(Fintype.card I) ≤ 1/256 := by
  apply le_trans (mul_le_mul_of_nonneg_right (volume S hs) (pow_nonneg u_pos.le _))
  rw [mul_assoc,←mul_pow]
  exact small hn hr

variable [DecidableEq I]

theorem ball {t r : ℕ} (hn : 2200 ≤ Fintype.card I)
    (ht : 22*t ≤ 7*Fintype.card I) (hr : 200*r ≤ 33*Fintype.card I) :
    IsGreatest {m : ℝ | ∃ g : Words I → ℝ, Candidate t g ∧
      (∀ x ≠ 0, wt x ≤ r → g x = 0) ∧ m = ∑ x, g x}
      (τ^(Fintype.card I)) := by
  classical
  let S : Finset (Words I) := univ.filter (fun x => ¬ Close x ∧ wt x ≤ r)
  have spec (x : Words I) : x ∈ S ↔ ¬ Close x ∧ wt x ≤ r := by simp [S]
  have sym (x : Words I) (hx : x ∈ S) : -x ∈ S := by
    obtain ⟨a,b⟩ := (spec x).mp hx
    apply (spec _).mpr
    refine ⟨fun w => a (fun i => ?_),by simpa [wt] using b⟩
    have e := w i
    simp only [Pi.neg_apply,neg_eq_iff_eq_neg,neg_neg,neg_zero] at e
    tauto
  obtain ⟨⟨g,hg,e,eq⟩,_⟩ := eliminate hn ht S (fun x hx => ((spec x).mp hx).1) sym
    (enough hn hr S (fun x hx => ((spec x).mp hx).2))
  refine ⟨⟨g,hg,?_,eq⟩,?_⟩
  · intro x hx h
    by_cases a : Close x
    · exact hg.vanish _ a hx
    exact e x ((spec _).mpr ⟨a,h⟩)
  rintro _ ⟨f,hf,_,rfl⟩
  exact upper hf

end

end SevenCycle.FlatDistance

#print axioms SevenCycle.FlatDistance.tilt
#print axioms SevenCycle.FlatDistance.volume
#print axioms SevenCycle.FlatDistance.rate
#print axioms SevenCycle.FlatDistance.small
#print axioms SevenCycle.FlatDistance.enough
#print axioms SevenCycle.FlatDistance.ball
