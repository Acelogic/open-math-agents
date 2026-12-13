import PhaseGrid

/-!
Each input point can choose its own test grid. Match the points to distinct
labels. Nonzero labels must be local letters, while positions marked zero
must realize all assignments inside the chosen grid.
-/
namespace SevenCycle.PhaseMatching
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseGrid
noncomputable section

variable {I X : Type} [Fintype I]

def Complete (S : Finset (Point I)) (A : Grid I) (P : Finset I) :=
  ∀ y, fits A y → ∃ z ∈ S, fits A z ∧ ∀ i ∈ P, z i = y i

def Represents (S : Finset (Point I)) (A : Grid I) (a : Point I) :=
  (∀ i, a i = 0 ∨ a i ∈ A i) ∧ Complete S A (zeros a)

theorem cheapest_full {U : Finset (Point I)} {A : Grid I} {g : Table I}
    (q : Minimal U A g) : Complete U A (pins g) := by
  intro y hy
  obtain ⟨z,m⟩ := common_fiber (patch_odd q hy _ (Subset.refl _))
  obtain ⟨s,b⟩ := SevenCycle.PhaseBranch.hit_iff.mp m
  refine ⟨z,s,fun i => patch_inside q.1 (pins g) hy i _ (b i),?_⟩
  intro i hi
  by_contra e
  exact b i (by simp [patch,hi,single,e])

theorem possible {U S : Finset (Point I)} {A : Grid I} {g : Table I}
    (sub : U ⊆ S) (q : Minimal U A g) {a : Point I} (h : dual g a ≠ 0) :
    Represents S A a := by
  have n (i : I) : coeff (g i) (a i) ≠ 0 :=
    fun r => h (prod_eq_zero (mem_univ i) r)
  constructor
  · intro i
    by_cases e : a i = 0
    · exact Or.inl e
    · exact Or.inr (q.1 i _ (by simpa [coeff,e] using n i))
  · intro y hy
    obtain ⟨z,m,b,c⟩ := cheapest_full q y hy
    refine ⟨z,sub m,b,fun i hi => c i ?_⟩
    have e := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [coeff,e] using n i⟩

theorem some_label {U : Finset (Point I)} {g : Table I} (h : total U g ≠ 0) :
    ∃ a, dual g a ≠ 0 ∧ (∑ x ∈ U, column x a) ≠ 0 := by
  by_contra! no
  apply h
  unfold total
  simp only [fun x => expand x (le_refl (pins g).card)]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [← mul_sum]
  by_cases e : dual g a = 0
  · rw [e,zero_mul]
  · rw [no a e,mul_zero]

theorem matching (S : Finset (Point I)) (A : S → Grid I)
    (h : ∀ x, fits (A x) x.val) :
    ∃ f : S → Point I, Function.Injective f ∧ ∀ x, Represents S (A x) (f x) := by
  let R := fun x a => Represents S (A x) a
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro W
  let J := univ.filter fun a => ∃ x ∈ W, R x a
  let U := W.image Subtype.val
  obtain ⟨D,m,q,k⟩ := parity_part U (fun x (a : J) => column x a.val)
  have e : D = ∅ := by
    by_contra ne
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (m hw)
    obtain ⟨g,p⟩ := cheapest hw (h x)
    obtain ⟨a,ha,nonzero⟩ := some_label p.2.1
    have ds : D ⊆ S := by
      intro u hu
      obtain ⟨v,_,rfl⟩ := mem_image.mp (m hu)
      exact v.property
    have aj : a ∈ J := mem_filter.mpr ⟨mem_univ _,x,hx,possible ds p ha⟩
    apply nonzero
    have w := congrFun q ⟨a,aj⟩
    simpa only [Finset.sum_apply,Pi.zero_apply] using w
  rw [e,card_empty,zero_add,Fintype.card_coe] at k
  rwa [show W.card = U.card from (card_image_of_injective W Subtype.val_injective).symm]


theorem retained (S : Finset (Point I)) (J : Finset (Point I)) :
    ∃ D ⊆ S, S.card ≤ D.card + J.card ∧
      ∀ x ∈ D, ∀ A : Grid I, fits A x → ∃ a, a ∉ J ∧ Represents D A a := by
  obtain ⟨D,m,q,k⟩ := parity_part S (fun x (a : J) => column x a.val)
  refine ⟨D,m,by simpa only [Fintype.card_coe] using k,?_⟩
  intro x hx A h
  obtain ⟨g,p⟩ := cheapest hx h
  obtain ⟨a,ha,w⟩ := some_label p.2.1
  refine ⟨a,?_,possible (Subset.refl _) p ha⟩
  intro aj
  apply w
  have e := congrFun q ⟨a,aj⟩
  simpa only [Finset.sum_apply,Pi.zero_apply] using e

theorem paired_weights (S : Finset (Point I)) (A : S → Grid I)
    (h : ∀ x, fits (A x) x.val) (w : S → ℚ) (q : ℚ) (hq : 0 < q)
    (b : ∀ x a, Represents S (A x) a → w x ≤ q^(zeros a).card) :
    ∑ x, w x ≤ (6+q)^Fintype.card I := by
  obtain ⟨f,i,m⟩ := matching S A h
  have c : ∑ x, w x ≤ ∑ a ∈ univ.image f, q^(zeros a).card := by
    rw [sum_image i.injOn]
    exact sum_le_sum fun x _ => b x _ (m x)
  refine c.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
     (fun _ _ _ => by positivity)).trans ?_)
  let v : L → ℚ := fun j => if j = 0 then q else 1
  have e : ∑ j, v j = 6+q := by
    rw [←add_sum_erase _ _ (mem_univ 0)]
    have r : ∑ j ∈ univ.erase (0 : L), v j = ∑ _ ∈ univ.erase (0 : L), (1:ℚ) :=
      sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [r,sum_const,show (univ.erase (0 : L)).card = 6 by decide]
    simp only [v,if_true,nsmul_eq_mul]
    norm_num
    ring
  have r : (∏ _ : I, ∑ j, v j) = ∑ a : Point I, q^(zeros a).card := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => by simp only [v,zeros,←prod_filter,prod_const]
  rw [←r,e,prod_const,card_univ]
end

end SevenCycle.PhaseMatching

#print axioms SevenCycle.PhaseMatching.cheapest_full
#print axioms SevenCycle.PhaseMatching.possible
#print axioms SevenCycle.PhaseMatching.some_label
#print axioms SevenCycle.PhaseMatching.matching
#print axioms SevenCycle.PhaseMatching.retained
#print axioms SevenCycle.PhaseMatching.paired_weights
