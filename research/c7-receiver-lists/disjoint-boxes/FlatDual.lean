import FlatMaximum

/-!
A PSD refinement at the exact Lovász value has to annihilate the
centered dual matrix. This applies to each piece of a PSD splitting.
-/
namespace SevenCycle.FlatDual
open Finset Matrix SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatWitness SevenCycle.PairRelaxation SevenCycle.PairTheta
open scoped MatrixOrder
noncomputable section

variable {V : Type} [Fintype V]

theorem trace_pair {X Y : Matrix V V ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X*Y).trace ∧ ((X*Y).trace = 0 → X*Y = 0) := by
  classical
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  change X = Aᴴ * A at hA
  change Y = Bᴴ * B at hB
  have e : (X*Y).trace = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
    rw [hA,hB,conjTranspose_mul,conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg,?_⟩
  intro hz
  have w : A*Bᴴ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  rw [hA,hB,←Matrix.mul_assoc,Matrix.mul_assoc Aᴴ A Bᴴ,w,Matrix.mul_zero,Matrix.zero_mul]

theorem annihilate {X A Y : Matrix V V ℝ}
    (ha : A.PosSemidef) (hr : (X-A).PosSemidef) (hy : Y.PosSemidef)
    (h : (X*Y).trace = 0) : A*Y = 0 := by
  have t := (trace_pair hr hy).1
  rw [sub_mul,trace_sub,h] at t
  exact (trace_pair ha hy).2 (le_antisymm (by linarith) (trace_pair ha hy).1)

variable {I : Type} [Fintype I]

def G (x : Words I) := ∏ i, PairTheta.H (x i)
def dual : Matrix (Words I) (Words I) ℝ :=
  Matrix.of fun x y => τ^(Fintype.card I)*G (x-y) - 1

theorem symm (x : Letter) : PairTheta.H (-x) = PairTheta.H x := by
  rw [PairTheta.H,PairTheta.H,mul_neg,mul_neg,D_symm,D_symm]

theorem neg (x : Words I) : G (-x) = G x := by
  simp only [G,Pi.neg_apply,symm]

theorem g_zero : G (0 : Words I) = 1 := by
  simp [G,H_zero]

theorem g_far (x : Words I) (h : ¬ Close x) : G x = 0 := by
  rw [Close,not_forall] at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (PairTheta.H_far _ hi)

variable [DecidableEq I]

theorem dual_pos : (dual (I:=I)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro x y
    simp only [dual,Matrix.of_apply,star_trivial]
    rw [←neg_sub x y,neg]
  intro f
  let M := fun i j => f i * f j
  have hM : PSD M := fun z => square z f
  have h := (PairTheta.tensor hM (id : Words I → Words I) univ).2
  simp only [score,PairTheta.lift,id_eq,M,card_univ] at h
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,dual,Matrix.of_apply,mul_sum,G,
    Pi.sub_apply]
  apply le_trans (sub_nonneg.mpr h)
  apply le_of_eq
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

def matrix (f : Words I → ℝ) : Matrix (Words I) (Words I) ℝ :=
  Matrix.of fun x y => f (x-y)

theorem exact_trace {t : ℕ} {f : Words I → ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I)) :
    (matrix f * dual).trace = 0 := by
  apply sum_eq_zero
  intro x _
  change (matrix f * dual : Matrix (Words I) (Words I) ℝ) x x = 0
  have e (y : Words I) :
      matrix f x y * dual y x = (if y=x then τ^(Fintype.card I) else 0) - f (x-y) := by
    simp only [matrix,Matrix.of_apply,dual]
    rw [←neg_sub x y,neg]
    by_cases w : y=x
    · rw [w,sub_self,hf.root,g_zero,if_pos rfl]; ring
    rw [if_neg w]
    by_cases u : Close (x-y)
    · rw [hf.vanish _ u (sub_ne_zero.mpr (Ne.symm w))]; ring
    rw [g_far _ u]; ring
  have r : ∑ y, f (x-y) = τ^(Fintype.card I) := ((Equiv.subLeft x).sum_comp f).trans hm
  rw [Matrix.mul_apply]
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,r,sub_self]


/-- Entries A(x,y) model membership of x and y given membership of zero,
after a common random translation. The hypotheses are necessary conditions. -/
structure Split (f : Words I → ℝ) (A : Matrix (Words I) (Words I) ℝ) : Prop where
  part : A.PosSemidef
  rest : (matrix f - A).PosSemidef
  nn : ∀ x y, 0 ≤ A x y
  root : ∀ x, A x 0 = f x
  diag : ∀ x, A x x = f x
  vanish : ∀ x y, Close y → y ≠ 0 → A x y = 0

theorem contact {t : ℕ} {f : Words I → ℝ} {A : Matrix (Words I) (Words I) ℝ}
    (hf : FlatMaximum.Candidate t f) (hm : ∑ x, f x = τ^(Fintype.card I))
    (ha : Split f A) (x y : Words I) :
    ∑ z, A x z * G (z-y) = f x := by
  have e := annihilate ha.part ha.rest dual_pos (exact_trace hf hm)
  have eq (v : Words I) : τ^(Fintype.card I) * (∑ z, A x z * G (z-v)) = ∑ z, A x z := by
    have g := congrArg (fun M : Matrix (Words I) (Words I) ℝ => M x v) e
    simp only [Matrix.mul_apply,dual,Matrix.of_apply,Matrix.zero_apply] at g
    apply sub_eq_zero.mp
    rw [mul_sum,←sum_sub_distrib]
    apply Eq.trans _ g
    apply sum_congr rfl
    intros
    ring
  have diag : ∑ z, A x z * G (z-0) = f x := by
    rw [sum_eq_single 0]
    · rw [ha.root,sub_zero,g_zero,mul_one]
    · intro z _ hz
      rw [sub_zero]
      by_cases h : Close z
      · rw [ha.vanish x z h hz,zero_mul]
      rw [g_far z h,mul_zero]
    · simp
  exact (mul_left_cancel₀ (pow_ne_zero _ τ_pos.ne') ((eq y).trans (eq 0).symm)).trans diag

end

end SevenCycle.FlatDual

#print axioms SevenCycle.FlatDual.trace_pair
#print axioms SevenCycle.FlatDual.annihilate
#print axioms SevenCycle.FlatDual.symm
#print axioms SevenCycle.FlatDual.neg
#print axioms SevenCycle.FlatDual.g_zero
#print axioms SevenCycle.FlatDual.g_far
#print axioms SevenCycle.FlatDual.dual_pos
#print axioms SevenCycle.FlatDual.exact_trace
#print axioms SevenCycle.FlatDual.contact
