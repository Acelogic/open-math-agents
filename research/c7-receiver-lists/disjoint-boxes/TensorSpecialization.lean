import Mathlib

/-!
Finite specialization for a finite list of coefficients. Adjoin inverses
of nonzero entries and of auxiliary differences before specialization.
This preserves the support and forces an arbitrarily large residue field.
-/
namespace SevenCycle.TensorSpecialization
open Finset Algebra Module
noncomputable section
open Classical

theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases e : P = ⊥
  · subst P
    apply eq_bot_iff.mpr
    intro x hx
    have h := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  have := hp.isMaximal_of_ne_bot e
  exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_field (L : Type) [Field L] [Algebra.FiniteType ℤ L] : Finite L := by
  have : IsJacobsonRing ℤ := int_jacobson
  have : Module.Finite ℤ L := finite_of_finite_type_of_isJacobsonRing ℤ L
  let f := algebraMap ℤ L
  have hm : (RingHom.ker f).IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ L
  have : Finite (ℤ ⧸ RingHom.ker f) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  have : Finite f.range := Finite.of_equiv _ f.quotientKerEquivRange.toEquiv
  have : Module.Finite f.range L := Module.Finite.of_restrictScalars_finite ℤ f.range L
  exact Module.finite_of_finite f.range

theorem nonzero_residue {F : Type} [Field F] (s : Finset F) :
    ∃ (R : Subalgebra ℤ F) (h : ∀ a ∈ s, a ∈ R)
      (L : Type) (_ : Field L) (_ : Fintype L) (f : R →+* L),
      ∀ a (ha : a ∈ s), (f ⟨a,h a ha⟩ = 0 ↔ a = 0) := by
  let U := s ∪ s.image (fun x => x⁻¹)
  let R := Algebra.adjoin ℤ (U : Set F)
  have h (a : F) (ha : a ∈ s) : a ∈ R := subset_adjoin (mem_union_left _ ha : a ∈ U)
  have hinv (a : F) (ha : a ∈ s) : a⁻¹ ∈ R :=
    subset_adjoin (mem_union_right _ (mem_image_of_mem _ ha) : a⁻¹ ∈ U)
  have : FiniteType ℤ R := R.fg_iff_finiteType.mp ⟨U,rfl⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have z : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective ((Ideal.Quotient.mk m).toIntAlgHom) (Ideal.Quotient.mk_surjective)
  have := @finite_field (R ⧸ m) _ z
  let := Fintype.ofFinite (R ⧸ m)
  let f := Ideal.Quotient.mk m
  refine ⟨R,h,(R ⧸ m),inferInstance,inferInstance,f,?_⟩
  intro a ha
  constructor
  · intro e
    by_contra ne
    have eq : (⟨a,h a ha⟩ : R) * (⟨a⁻¹,hinv a ha⟩ : R) = 1 :=
      Subtype.ext (mul_inv_cancel₀ ne)
    have z := congrArg f eq
    rw [map_mul,e,zero_mul,map_one] at z
    exact zero_ne_one z
  · intro e
    have z : (⟨a,h a ha⟩ : R) = 0 := Subtype.ext e
    rw [z,map_zero]

theorem large_residue {F : Type} [Field F] [Infinite F] (s : Finset F) (N : ℕ) :
    ∃ (R : Subalgebra ℤ F) (h : ∀ a ∈ s, a ∈ R)
      (L : Type) (_ : Field L) (_ : Fintype L) (f : R →+* L),
      N < Fintype.card L ∧ ∀ a (ha : a ∈ s), (f ⟨a,h a ha⟩ = 0 ↔ a = 0) := by
  let a (i : Fin (N+1)) := Infinite.natEmbedding F i.val
  let d (p : Fin (N+1) × Fin (N+1)) := a p.1 - a p.2
  let U := (s ∪ univ.image a) ∪ univ.image d
  have sub : s ⊆ U := subset_union_left.trans subset_union_left
  have ha (i) : a i ∈ U :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem a (mem_univ _)))
  have hd (i j) : a i - a j ∈ U :=
    mem_union_right _ (mem_image_of_mem d (mem_univ (i,j)))
  obtain ⟨R,h,L,fl,ft,f,hf⟩ := nonzero_residue U
  let b (i) : R := ⟨a i,h _ (ha i)⟩
  refine ⟨R,fun _ hx => h _ (sub hx),L,fl,ft,f,?_,fun _ hx => hf _ (sub hx)⟩
  have inj : Function.Injective (fun i => f (b i)) := by
    intro i j e
    have eq : (⟨a i-a j,h _ (hd i j)⟩ : R) = b i - b j := rfl
    have z := (hf _ (hd i j)).mp (by rw [eq,map_sub,sub_eq_zero]; exact e)
    exact Fin.ext ((Infinite.natEmbedding F).injective (sub_eq_zero.mp z))
  simpa using Fintype.card_le_of_injective _ inj


theorem specialize {K : Type} [Field K] (s : Finset K) (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (f : K → L),
    N < Fintype.card L ∧ (∀ x ∈ s, f x = 0 ↔ x = 0) ∧
    (∀ (J : Type) [Fintype J] (a b : J → K), (∀ j, a j ∈ s ∧ b j ∈ s) →
      f (∑ j, a j * b j) = ∑ j, f (a j) * f (b j)) := by
  let e := algebraMap K (AlgebraicClosure K)
  obtain ⟨R,h,L,fl,ft,g,hn,hg⟩ := large_residue (s.image e) N
  let f (x : K) := if hx : e x ∈ R then g ⟨e x,hx⟩ else 0
  have sub (x : K) (hx : x ∈ s) : e x ∈ R := h _ (mem_image_of_mem _ hx)
  refine ⟨L,fl,ft,f,hn,?_,?_⟩
  · intro x hx
    unfold f
    rw [dif_pos (sub x hx),hg _ (mem_image_of_mem e hx)]
    exact map_eq_zero_iff e e.injective
  · intro J inst a b hv
    let A (j) : R := ⟨e (a j),sub _ (hv j).1⟩
    let B (j) : R := ⟨e (b j),sub _ (hv j).2⟩
    have eq : e (∑ j, a j * b j) = ((∑ j, A j * B j : R) : AlgebraicClosure K) := by
      simp [A,B,map_sum,map_mul]
    have m : e (∑ j, a j * b j) ∈ R := eq.symm ▸ (∑ j, A j * B j).property
    have z : (⟨e (∑ j, a j * b j),m⟩ : R) = ∑ j, A j * B j := Subtype.ext eq
    unfold f
    rw [dif_pos m,z,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [dif_pos (sub _ (hv j).1),dif_pos (sub _ (hv j).2)]
    exact map_mul g _ _

end

end SevenCycle.TensorSpecialization

#print axioms SevenCycle.TensorSpecialization.int_jacobson
#print axioms SevenCycle.TensorSpecialization.finite_field
#print axioms SevenCycle.TensorSpecialization.nonzero_residue
#print axioms SevenCycle.TensorSpecialization.large_residue
#print axioms SevenCycle.TensorSpecialization.specialize
