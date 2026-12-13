import Mathlib

/-!
A single simultaneous parity set. The same deleted points work for
every choice of a product test, including adaptively selected coordinates.
-/
namespace SevenCycle.PhaseCore
open Finset Classical
noncomputable section

abbrev B := ZMod 2
abbrev L := ZMod 7
abbrev Table (I : Type) := I → L → B
abbrev Point (I : Type) := I → L
variable {I X J : Type}

theorem binary (a : B) (h : a ≠ 0) : a = 1 := by
  exact (show ∀ b : B, b ≠ 0 → b = 1 by decide) a h

theorem parity_part [Fintype J] (U : Finset X) (f : X → J → B) :
    ∃ S ⊆ U, (∑ x ∈ S, f x) = 0 ∧ U.card ≤ S.card + Fintype.card J := by
  let A := U.powerset.filter fun S => (∑ x ∈ S, f x) = 0
  have e : ∅ ∈ A := by simp [A]
  obtain ⟨S,m,h⟩ := exists_max_image A card ⟨_,e⟩
  obtain ⟨u,z⟩ := mem_filter.mp m
  have ss : S ⊆ U := mem_powerset.mp u
  let T := U \ S
  have lin : LinearIndependent B (fun x : T => f x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a zero i
    by_contra ne
    let V := univ.filter fun j : T => a j ≠ 0
    let W := V.image Subtype.val
    have vw : ∀ j ∈ W, j ∈ T := by
      intro j hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact v.property
    have pos : 0 < W.card := card_pos.mpr ⟨i.val,
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩⟩
    have dis : Disjoint S W := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (vw _ h₂)).2 h₁
    have sumW : (∑ x ∈ W, f x) = 0 := by
      rw [show W = V.image Subtype.val from rfl, sum_image Subtype.val_injective.injOn]
      refine Eq.trans ?_ zero
      rw [← sum_subset (filter_subset (fun j : T => a j ≠ 0) univ)
        (f:=fun j => a j • f j.val) (by
          intro j h₁ h₂
          simp only [mem_filter,h₁,true_and,not_not] at h₂
          simp [h₂])]
      exact sum_congr rfl fun j hj => by rw [binary _ (mem_filter.mp hj).2,one_smul]
    have ext : S ∪ W ⊆ U := union_subset ss (fun j hj => (mem_sdiff.mp (vw _ hj)).1)
    have q := h (S ∪ W) (mem_filter.mpr ⟨mem_powerset.mpr ext,
      by rw [sum_union dis,z,sumW,add_zero]⟩)
    rw [card_union_of_disjoint dis] at q
    omega
  have b := lin.fintype_card_le_finrank
  simp only [Fintype.card_coe,Module.finrank_fintype_fun_eq_card] at b
  refine ⟨S,ss,z,?_⟩
  have t : T.card + S.card = U.card := card_sdiff_add_card_eq_card ss
  omega


def atom (u v : L) : B := if v = 0 ∨ u = v then 1 else 0
def coeff (g : L → B) (u : L) := if u = 0 then ∑ v, g v else g u

theorem local_basis (g : L → B) (v : L) :
    g v = ∑ u, coeff g u * atom u v := by
  by_cases e : v = 0
  · subst v
    simp only [atom,true_or,if_true,mul_one]
    rw [← add_sum_erase _ _ (mem_univ 0)]
    have q : ∑ u ∈ univ.erase (0 : L), coeff g u = ∑ u ∈ univ.erase (0 : L), g u :=
      sum_congr rfl fun u hu => if_neg (mem_erase.mp hu).1
    rw [q,coeff,if_pos rfl,← add_sum_erase _ g (mem_univ 0),add_assoc]
    have c : ∀ a : B, a+a = 0 := by decide
    rw [c,add_zero]
  · rw [Fintype.sum_eq_single v]
    · simp [atom,coeff,e]
    · intro u h
      simp [atom,h,e]

variable [Fintype I]

def zeros (a : Point I) := univ.filter fun i => a i = 0
def pins (g : Table I) := univ.filter fun i => ∑ v, g i v ≠ 0
def labels (I : Type) [Fintype I] (t : ℕ) := univ.filter fun a : Point I => (zeros a).card ≤ t
def column (x a : Point I) : B := ∏ i, atom (a i) (x i)
def dual (g : Table I) (a : Point I) : B := ∏ i, coeff (g i) (a i)
def value (g : Table I) (x : Point I) : B := ∏ i, g i (x i)
def EvenTests (S : Finset (Point I)) (t : ℕ) :=
  ∀ g : Table I, (pins g).card ≤ t → ∑ x ∈ S, value g x = 0

theorem vanishes {g : Table I} {a : Point I} {t : ℕ} (h : (pins g).card ≤ t)
    (m : a ∉ labels I t) : dual g a = 0 := by
  by_contra e
  have u : zeros a ⊆ pins g := by
    intro i hi
    have z := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,fun f => e ?_⟩
    apply prod_eq_zero (mem_univ i)
    simp [coeff,z,f]
  exact m (mem_filter.mpr ⟨mem_univ _,(card_le_card u).trans h⟩)

theorem expand (x : Point I) {g : Table I} {t : ℕ} (h : (pins g).card ≤ t) :
    value g x = ∑ a ∈ labels I t, dual g a * column x a := by
  have q : value g x = ∏ i, ∑ u, coeff (g i) u * atom u (x i) :=
    prod_congr rfl fun i _ => local_basis _ _
  rw [q,Fintype.prod_sum]
  symm
  refine (sum_subset (subset_univ (labels I t)) ?_).trans ?_
  · intro a _ ha
    rw [vanishes h ha,zero_mul]
  · exact sum_congr rfl fun _ _ => prod_mul_distrib.symm

theorem parity_core (U : Finset (Point I)) (t : ℕ) :
    ∃ S ⊆ U, EvenTests S t ∧ U.card ≤ S.card + (labels I t).card := by
  obtain ⟨S,h,q,size⟩ := parity_part U (fun x (a : labels I t) => column x a.val)
  refine ⟨S,h,?_,by simpa only [Fintype.card_coe] using size⟩
  intro g hg
  simp only [fun x => expand x hg]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  have r := congrFun q ⟨a,ha⟩
  simp only [Finset.sum_apply,Pi.zero_apply] at r
  rw [← mul_sum,r,mul_zero]

theorem cost (I : Type) [Fintype I] (t : ℕ) (q : ℚ) (hq : 0 < q) (h : q ≤ 1) :
    ((labels I t).card : ℚ) * q^t ≤ (6+q)^Fintype.card I := by
  let w : L → ℚ := fun j => if j = 0 then q else 1
  have e : ∑ j, w j = 6+q := by
    rw [←add_sum_erase _ _ (mem_univ 0)]
    have b : ∑ j ∈ univ.erase (0 : L), w j = ∑ _ ∈ univ.erase (0 : L), (1:ℚ) :=
      sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [b,sum_const,show (univ.erase (0 : L)).card = 6 by decide]
    simp only [w,if_true,nsmul_eq_mul]
    norm_num
    ring
  have p (a : Point I) : ∏ i, w (a i) = q^(zeros a).card := by
    simp only [w,zeros,←prod_filter,prod_const]
  have v : (∏ _ : I, ∑ j, w j) = ∑ a : Point I, q^(zeros a).card := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => p a
  rw [←card_univ,←prod_const,←e,v]
  calc
    _ = ∑ _ ∈ labels I t, q^t := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ labels I t, q^(zeros a).card := sum_le_sum fun a ha =>
        pow_le_pow_of_le_one hq.le h (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem rate (I : Type) [Fintype I] (t : ℕ) (h : 24*t ≤ Fintype.card I)
    (hn : 0 < Fintype.card I) :
    ((labels I t).card : ℚ) < (2*(3311/1000:ℚ))^Fintype.card I := by
  let q : ℚ := 6/23
  have hq : 0 < q := by norm_num [q]
  let a := ((labels I t).card : ℚ)
  have ha : 0 ≤ a := by unfold a; positivity
  have aux : (6+q)^24 < (2*(3311/1000:ℚ))^24 * q := by norm_num [q]
  have u := pow_le_pow_left₀ (mul_nonneg ha (pow_nonneg hq.le t))
    (cost I t q hq (by norm_num [q])) 24
  rw [mul_pow,←pow_mul,mul_comm t,←pow_mul,mul_comm _ 24,pow_mul (6+q)] at u
  have v := pow_le_pow_of_le_one hq.le (show q ≤ 1 by norm_num [q]) h
  have w := (mul_le_mul_of_nonneg_left v (pow_nonneg ha 24)).trans u
  have b := w.trans_lt (pow_lt_pow_left₀ aux (by positivity) hn.ne')
  rw [mul_pow,←pow_mul,mul_comm 24,pow_mul] at b
  exact (pow_lt_pow_iff_left₀ ha (by positivity) (by decide : 24 ≠ 0)).mp
    (lt_of_mul_lt_mul_right b (by positivity))
end

end SevenCycle.PhaseCore

#print axioms SevenCycle.PhaseCore.binary
#print axioms SevenCycle.PhaseCore.parity_part
#print axioms SevenCycle.PhaseCore.local_basis
#print axioms SevenCycle.PhaseCore.vanishes
#print axioms SevenCycle.PhaseCore.expand
#print axioms SevenCycle.PhaseCore.parity_core
#print axioms SevenCycle.PhaseCore.cost
#print axioms SevenCycle.PhaseCore.rate
