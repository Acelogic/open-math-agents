import TensorPartition
import TensorSpecialization

/-!
The partition-rank comparison over an arbitrary field. Each term is
oriented away from one fixed leg. The factor on either side has no
dependence on the variables on the other side.
-/
namespace SevenCycle.TensorFactors
open Finset SevenCycle.TensorFusion SevenCycle.TensorBiasLower SevenCycle.TensorBias
  SevenCycle.TensorCuts SevenCycle.TensorPartition SevenCycle.TensorSpecialization
noncomputable section
open Classical
variable {I V K : Type} [Field K]

def Depends (S : Finset I) (a : (I → V) → K) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → a x = a y

variable [Fintype I]

def Splits (T : (I → V) → K) (i : I) (r : ℕ) : Prop :=
  ∃ (S : Fin r → Finset I) (a b : Fin r → (I → V) → K),
    (∀ j, (S j).Nonempty ∧ i ∉ S j ∧ Depends (S j) (a j) ∧ Depends (S j)ᶜ (b j)) ∧
    ∀ w, T w = ∑ j, a j w * b j w

def splice (S : Finset I) (u v : I → V) (i : I) := if i ∈ S then u i else v i

def exchange (S : Finset I) (p : (I → V) × (I → V)) :=
  (splice S p.1 p.2,splice S p.2 p.1)

omit [Fintype I] in
theorem involution (S : Finset I) : Function.Involutive (exchange (V:=V) S) := by
  intro p
  ext i <;> by_cases h : i ∈ S <;> simp [exchange,splice,h]

def trim (S : Finset I) (v : V) (a : (I → V) → K) (u : I → V) : K :=
  if ∀ i ∉ S, u i = v then a u else 0

variable [Fintype V]

theorem splice_eval (S : Finset I) (v : V) (a b : (I → V) → K)
    (ha : Depends S a) (hb : Depends Sᶜ b) (x : I → Vec V K) :
    eval S (trim S v a) x * eval Sᶜ (trim Sᶜ v b) x =
      eval univ (fun w => a w * b w) x := by
  let f (p : (I → V) × (I → V)) :=
    (trim S v a p.1 * ∏ i ∈ S, x i (p.1 i)) *
    (trim Sᶜ v b p.2 * ∏ i ∈ Sᶜ, x i (p.2 i))
  have line (u w : I → V) : f (exchange S (u,w)) =
      if (fun _ => v) = w then a u * b u * ∏ i, x i (u i) else 0 := by
    have e1 : a (splice S u w) = a u :=
      ha _ _ (fun i hi => by simp [splice,hi])
    have e2 : b (splice S w u) = b u :=
      hb _ _ (fun i hi => by simp [splice,mem_compl.mp hi])
    have pu : (∏ i ∈ S, x i (splice S u w i)) = ∏ i ∈ S, x i (u i) :=
      prod_congr rfl fun i hi => by simp [splice,hi]
    have pw : (∏ i ∈ Sᶜ, x i (splice S w u i)) = ∏ i ∈ Sᶜ, x i (u i) :=
      prod_congr rfl fun i hi => by simp [splice,mem_compl.mp hi]
    simp only [f,exchange,trim,pu,pw,e1,e2]
    by_cases h : (fun _ => v) = w
    · subst w
      have q1 : ∀ i ∉ S, splice S u (fun _ => v) i = v := fun i hi => by simp [splice,hi]
      have q2 : ∀ i ∉ Sᶜ, splice S (fun _ => v) u i = v := by
        intro i hi
        simpa using (show splice S (fun _ => v) u i = v by
          simp [splice,show i ∈ S by simpa using hi])
      rw [if_pos q1,if_pos q2,if_pos rfl,←prod_mul_prod_compl S]
      ring
    · rw [if_neg h]
      by_cases h1 : ∀ i ∉ S, splice S u w i = v
      · have h2 : ¬ ∀ i ∉ Sᶜ, splice S w u i = v := by
          intro h2
          apply h
          funext i
          by_cases z : i ∈ S
          · simpa [splice,z] using (h2 i (by simp [z])).symm
          simpa [splice,z] using (h1 i z).symm
        rw [if_neg h2,zero_mul,mul_zero]
      rw [if_neg h1,zero_mul,zero_mul]
  have p := Equiv.sum_comp ((involution S).toPerm (exchange S)) f
  change (∑ z, f (exchange S z)) = ∑ z, f z at p
  rw [Fintype.sum_prod_type] at p
  simp only [line,Fintype.sum_ite_eq] at p
  rw [Fintype.sum_prod_type] at p
  rw [sum_comm] at p
  simpa only [f,eval,sum_mul,mul_sum] using p.symm

def piece (S : Finset I) (h : S.Nonempty) (a : (I → V) → K) : Factor I V K where
  vars := S
  nonempty := h
  f := eval S a
  active := fun i hi x => ⟨dot (row S a i x),eval_update S a hi x⟩
  inactive := by
    intro i hi x u
    apply sum_congr rfl
    intro w _
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem oriented (v : V) {T : (I → V) → K} {i : I} {r : ℕ} (h : Splits T i r) :
    Oriented T i r := by
  obtain ⟨S,a,b,p,e⟩ := h
  refine ⟨fun j => piece (S j) (p j).1 (trim (S j) v (a j)),
    fun j => eval (S j)ᶜ (trim (S j)ᶜ v (b j)), fun j => (p j).2.1,?_⟩
  intro x
  unfold eval
  simp only [e,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact (splice_eval _ v (a j) (b j) (p j).2.2.1 (p j).2.2.2 x).symm


theorem model {T : (I → V) → K} {i : I} {r : ℕ} (h : Splits T i r) (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (U : (I → V) → L),
      N < Fintype.card L ∧ (∀ w, U w = 0 ↔ T w = 0) ∧ Splits U i r := by
  obtain ⟨S,a,b,p,e⟩ := h
  let s := univ.image T ∪
    ((univ : Finset (Fin r × (I → V))).image (fun z => a z.1 z.2) ∪
     (univ : Finset (Fin r × (I → V))).image (fun z => b z.1 z.2))
  obtain ⟨L,fl,ft,f,hn,hf,lin⟩ := specialize s N
  refine ⟨L,fl,ft,fun w => f (T w),hn,fun w => hf _ (mem_union_left _
    (mem_image_of_mem T (mem_univ w))),S,fun j w => f (a j w),fun j w => f (b j w),?_,?_⟩
  · intro j
    exact ⟨(p j).1,(p j).2.1,
      fun x y hxy => congrArg f ((p j).2.2.1 x y hxy),
      fun x y hxy => congrArg f ((p j).2.2.2 x y hxy)⟩
  intro w
  simp only [e]
  apply lin (Fin r) (fun j => a j w) (fun j => b j w)
  intro j
  exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem (fun z => a z.1 z.2)
      (mem_univ (j,w)))),mem_union_right _ (mem_union_right _ (mem_image_of_mem
      (fun z => b z.1 z.2) (mem_univ (j,w))))⟩

theorem all_fields {m : ℕ} (T : (I → Word m) → K)
    (safe : Safe apart univ (fun w => T w ≠ 0)) (hd : ∀ v, T (fun _ => v) ≠ 0)
    {i : I} {r : ℕ} (p : Splits T i r) :
    7^m ≤ 2^m * r := by
  obtain ⟨L,fl,ft,U,hn,e,h⟩ := model p ((Fintype.card I-1)^(7^m))
  have ok : Safe apart univ (fun w => U w ≠ 0) := by
    intro C hc
    exact safe C (fun w hw q => hc w hw ((e w).mpr q))
  apply partition_bound U ok (fun v z => hd v ((e _).mp z)) (oriented 0 h)
  unfold q
  exact_mod_cast hn

end

end SevenCycle.TensorFactors

#print axioms SevenCycle.TensorFactors.involution
#print axioms SevenCycle.TensorFactors.splice_eval
#print axioms SevenCycle.TensorFactors.oriented
#print axioms SevenCycle.TensorFactors.model
#print axioms SevenCycle.TensorFactors.all_fields
