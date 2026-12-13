import TensorCuts

/-!
Power tests for a graph. Columns are drawn from the support of a scalar
tensor. The indices in A carry the rows of the array. Rows must all coincide
whenever every pair is either identical or separated somewhere.
-/
namespace SevenCycle.TensorFusion
open Finset
noncomputable section
open Classical

variable {I V K : Type}

def Safe (far : V → V → Prop) (A : Finset I) (P : (I → V) → Prop) : Prop :=
  ∀ C : Set (I → V), (∀ w ∈ C, P w) →
    (∀ i ∈ A, ∀ j ∈ A, (∀ w ∈ C, w i = w j) ∨ ∃ w ∈ C, far (w i) (w j)) →
    ∀ i ∈ A, ∀ j ∈ A, ∀ w ∈ C, w i = w j

theorem pair {far : V → V → Prop} (hf : ∀ v, ¬ far v v)
    {A : Finset I} {P : (I → V) → Prop} (h : Safe far A P) (hs : 1 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∀ w, P w → ¬ far (w i) (w j) := by
  by_contra! hn
  have all := h {w | P w} (fun _ e => e) (by
    intro i hi j hj
    by_cases e : i = j
    · exact Or.inl (by simp [e])
    exact Or.inr (hn i hi j hj e))
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
  obtain ⟨w,hw,hf'⟩ := hn i hi j hj hij
  rw [all i hi j hj w hw] at hf'
  exact hf _ hf'

theorem fuse_safe {far : V → V → Prop} {A : Finset I} {P Q : (I → V) → Prop}
    (h : Safe far A P) {i j : I} (hi : i ∈ A) (hne : i ≠ j)
    (sub : ∀ w, Q w → P w ∧ w i = w j) : Safe far (A.erase j) Q := by
  intro C hc hs
  have all (a : I) (ha : a ∈ A) : ∃ b ∈ A.erase j, ∀ w ∈ C, w a = w b := by
    by_cases e : a = j
    · exact ⟨i,mem_erase.mpr ⟨hne,hi⟩,fun w hw => e ▸ (sub _ (hc _ hw)).2.symm⟩
    exact ⟨a,mem_erase.mpr ⟨e,ha⟩,fun _ _ => rfl⟩
  have test := h C (fun w hw => (sub w (hc w hw)).1) (by
    intro a ha b hb
    obtain ⟨u,hu,eu⟩ := all _ ha
    obtain ⟨v,hv,ev⟩ := all _ hb
    rcases hs u hu v hv with e | ⟨w,hw,he⟩
    · exact Or.inl (fun w hw => (eu _ hw).trans ((e _ hw).trans (ev _ hw).symm))
    exact Or.inr ⟨w,hw,by rwa [eu _ hw,ev _ hw]⟩)
  exact fun a ha b hb => test a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)

theorem safe_of_pair {far : V → V → Prop} {A : Finset I} {P : (I → V) → Prop}
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
    (blocked : ∀ w, P w → ¬ far (w i) (w j))
    (next : Safe far (A.erase j) (fun w => P w ∧ w i = w j)) :
    Safe far A P := by
  intro C hc hs
  have eq : ∀ w ∈ C, w i = w j := (hs i hi j hj).resolve_right (by
    rintro ⟨w,hw,h⟩
    exact blocked _ (hc _ hw) h)
  have rest := next C (fun w hw => ⟨hc w hw,eq w hw⟩)
    (fun _ hu _ hv => hs _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv))
  intro a ha b hb w hw
  have same (u) (hu : u ∈ A) : w i = w u := by
    by_cases e : u = j
    · simpa only [e] using eq _ hw
    exact rest _ (mem_erase.mpr ⟨hne,hi⟩) _ (mem_erase.mpr ⟨e,hu⟩) w hw
  exact (same _ ha).symm.trans (same _ hb)

variable [Fintype I] [Fintype V] [Field K]

abbrev Vec (V K : Type) := V → K

def eval (A : Finset I) (T : (I → V) → K) (x : I → Vec V K) : K :=
  ∑ w, T w * ∏ i ∈ A, x i (w i)

def row (A : Finset I) (T : (I → V) → K) (i : I) (x : I → Vec V K) (v : V) : K :=
  ∑ w, if w i = v then T w * ∏ a ∈ A.erase i, x a (w a) else 0

def diag (A : Finset I) (T : (I → V) → K) (v : V) : K :=
  ∑ w, if ∀ i ∈ A, w i = v then T w else 0

def merge (T : (I → V) → K) (i j : I) (D : Finset V) (w : I → V) : K :=
  if w i = w j ∧ w i ∈ D then T w else 0

def block (A : Finset I) (T : (I → V) → K) (i j : I) (x : I → Vec V K) :
    Matrix V V K :=
  Matrix.of fun u v => ∑ w, if w i = u ∧ w j = v then
      T w * ∏ a ∈ (A.erase i).erase j, x a (w a) else 0

omit [Fintype I] [Fintype V] in
theorem merge_safe {far : V → V → Prop} {A : Finset I} {T : (I → V) → K}
    (safe : Safe far A (fun w => T w ≠ 0)) {i j : I} (hi : i ∈ A) (hne : i ≠ j)
    (D : Finset V) : Safe far (A.erase j) (fun w => merge T i j D w ≠ 0) := by
  refine fuse_safe safe hi hne (fun w h => ?_)
  unfold merge at h
  split at h
  · exact ⟨h,by tauto⟩
  contradiction

theorem merge_diag (A : Finset I) (T : (I → V) → K) {i j : I}
    (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) {D : Finset V} {v : V} (hv : v ∈ D) :
    diag (A.erase j) (merge T i j D) v = diag A T v := by
  apply sum_congr rfl
  intro w _
  by_cases e : ∀ k ∈ A, w k = v
  · rw [if_pos (fun a ha => e _ (mem_of_mem_erase ha)),if_pos e]
    exact if_pos ⟨(e _ hi).trans (e _ hj).symm,by rwa [e _ hi]⟩
  rw [if_neg e]
  split
  · rename_i h
    apply if_neg
    rintro ⟨q,_⟩
    apply e
    intro k hk
    by_cases z : k = j
    · rw [z,←q]
      exact h i (mem_erase.mpr ⟨hne,hi⟩)
    exact h k (mem_erase.mpr ⟨z,hk⟩)
  rfl

theorem block_zero (A : Finset I) (T : (I → V) → K) {i j : I}
    {far : V → V → Prop} (h : ∀ w, T w ≠ 0 → ¬ far (w i) (w j))
    (x : I → Vec V K) {u v : V} (e : far u v) : block A T i j x u v = 0 := by
  apply sum_eq_zero
  intro w _
  split
  · rename_i hm
    have z : T w = 0 := by
      by_contra t
      exact h _ t (by rwa [hm.1,hm.2])
    rw [z,zero_mul]
  rfl

theorem merge_row (A : Finset I) (T : (I → V) → K) (i j : I) (x : I → Vec V K)
    (D : Finset V) (v : V) :
    row (A.erase j) (merge T i j D) i x v =
      if v ∈ D then block A T i j x v v else 0 := by
  have aux : (A.erase j).erase i = (A.erase i).erase j := by ext; simp; tauto
  simp only [row,block,merge,Matrix.of_apply,aux]
  split
  · rename_i hv
    refine sum_congr rfl fun w _ => ?_
    by_cases a : w i = v <;> simp [a,hv,eq_comm,ite_mul]
  · rename_i hv
    refine sum_eq_zero fun w _ => ?_
    by_cases a : w i = v <;> simp [a,hv]


theorem eval_update (A : Finset I) (T : (I → V) → K) {i : I} (hi : i ∈ A)
    (x : I → Vec V K) (u : Vec V K) :
    eval A T (Function.update x i u) = ∑ v, row A T i x v * u v := by
  simp only [eval,row,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_ite_eq,←prod_erase_mul _ _ hi,Function.update_self,←mul_assoc]
  congr 2
  exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]

theorem row_update (A : Finset I) (T : (I → V) → K) {i j : I} (hne : i ≠ j)
    (hj : j ∈ A) (x : I → Vec V K) (u : Vec V K) :
    row A T i (Function.update x j u) = (block A T i j x).mulVecLin u := by
  funext v
  simp only [row,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,block,Matrix.of_apply,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : w i = v
  · simp only [h,if_true,true_and,Fintype.sum_ite_eq]
    rw [←prod_erase_mul _ _ (mem_erase.mpr ⟨hne.symm,hj⟩ : j ∈ A.erase i),
      Function.update_self,←mul_assoc]
    congr 2
    exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]
  simp [h]

theorem singleton_row (i : I) (T : (I → V) → K) (x : I → Vec V K) (v : V) :
    row {i} T i x v = diag {i} T v := by simp [row,diag]

theorem diag_univ (T : (I → V) → K) (v : V) :
    diag univ T v = T (fun _ => v) := by
  have e (w : I → V) : (∀ i ∈ (univ : Finset I), w i = v) ↔ w = fun _ => v := by
    simp only [mem_univ,forall_true_left,funext_iff]
  simp only [diag,e,Fintype.sum_ite_eq']

end

end SevenCycle.TensorFusion

#print axioms SevenCycle.TensorFusion.pair
#print axioms SevenCycle.TensorFusion.fuse_safe
#print axioms SevenCycle.TensorFusion.safe_of_pair
#print axioms SevenCycle.TensorFusion.merge_safe
#print axioms SevenCycle.TensorFusion.merge_diag
#print axioms SevenCycle.TensorFusion.block_zero
#print axioms SevenCycle.TensorFusion.merge_row
#print axioms SevenCycle.TensorFusion.eval_update
#print axioms SevenCycle.TensorFusion.row_update
#print axioms SevenCycle.TensorFusion.singleton_row
#print axioms SevenCycle.TensorFusion.diag_univ
