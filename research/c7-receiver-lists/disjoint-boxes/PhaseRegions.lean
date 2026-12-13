import PhaseMatching

/-!
Allocate one label budget to each group of coordinates. The groups may
overlap, and the same set of positions achieves all the lower bounds
simultaneously.
-/
namespace SevenCycle.PhaseRegions
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseGrid SevenCycle.PhaseMatching
noncomputable section
variable {I K : Type} [Fintype I]

def region (R : Finset I) (t : ℕ) :=
    univ.filter fun a : Point I => (zeros a ∩ R).card ≤ t

theorem total_weight (R : Finset I) (q : ℚ) :
    ∑ a : Point I, q^(zeros a ∩ R).card =
      (6+q)^R.card * 7^(Fintype.card I - R.card) := by
  let v : L → ℚ := fun j => if j = 0 then q else 1
  let w := fun (i : I) (j : L) => if i ∈ R then v j else 1
  have local_sum : ∑ j, v j = 6+q := by
    rw [←add_sum_erase _ _ (mem_univ 0)]
    have r : ∑ j ∈ univ.erase (0 : L), v j = ∑ _ ∈ univ.erase (0 : L), (1:ℚ) :=
      sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [r,sum_const,show (univ.erase (0 : L)).card = 6 by decide]
    simp only [v,if_true,nsmul_eq_mul]
    norm_num
    ring
  have p (a : Point I) : ∏ i, w i (a i) = q^(zeros a ∩ R).card := by
    have e : univ.filter (fun i => i ∈ R) = R := by ext; simp
    have d : R.filter (fun i => a i = 0) = zeros a ∩ R := by
      ext; simp [zeros,and_comm]
    simp only [w,v,←prod_filter,e,d,prod_const]
  have s (i : I) : ∑ j, w i j = if i ∈ R then 6+q else 7 := by
    by_cases h : i ∈ R
    · simpa only [w,if_pos h] using local_sum
    · simp [w,h,show Fintype.card L = 7 by decide]
  have z : (∏ i, ∑ j, w i j) = ∑ a : Point I, q^(zeros a ∩ R).card := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => p a
  rw [←z]
  simp only [s,←prod_mul_prod_compl R]
  have h : (∏ i ∈ R, if i ∈ R then 6+q else (7 : ℚ)) = (6+q)^R.card :=
    (prod_congr rfl fun i hi => if_pos hi).trans (prod_const _)
  have f : (∏ i ∈ Rᶜ, if i ∈ R then 6+q else (7 : ℚ)) = 7^(Rᶜ.card) :=
    (prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)).trans (prod_const _)
  rw [h,f,card_compl]

theorem regional_cost (R : Finset I) (t : ℕ) (q : ℚ) (hq : 0 < q) (h : q ≤ 1) :
    ((region R t).card : ℚ) * q^t ≤ (6+q)^R.card * 7^(Fintype.card I - R.card) := by
  rw [←total_weight]
  calc
    _ = ∑ _ ∈ region R t, q^t := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ region R t, q^(zeros a ∩ R).card := sum_le_sum fun a ha =>
        pow_le_pow_of_le_one hq.le h (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem simultaneous [Fintype K] (S : Finset (Point I)) (R : K → Finset I) (t : K → ℕ) :
    ∃ D ⊆ S, S.card ≤ D.card + ∑ k, (region (R k) (t k)).card ∧
      ∀ x ∈ D, ∀ A : Grid I, fits A x →
        ∃ P, Complete D A P ∧ ∀ k, t k < (P ∩ R k).card := by
  let J := univ.biUnion (fun k => region (R k) (t k))
  obtain ⟨D,sub,m,b⟩ := retained S J
  refine ⟨D,sub,m.trans (Nat.add_le_add_left (card_biUnion_le) _),?_⟩
  intro x hx A h
  obtain ⟨a,n,u⟩ := b x hx A h
  refine ⟨zeros a,u.2,fun k => lt_of_not_ge fun v => n ?_⟩
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,v⟩⟩

end

end SevenCycle.PhaseRegions

#print axioms SevenCycle.PhaseRegions.total_weight
#print axioms SevenCycle.PhaseRegions.regional_cost
#print axioms SevenCycle.PhaseRegions.simultaneous
