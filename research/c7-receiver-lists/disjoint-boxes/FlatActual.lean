import FlatCross
import FlatCover

/-!
The three-point split is a necessary condition even before optimizing.
Average outer products over all origins, separating codeword origins
from the other origins. No symmetry or balance is assumed of the code.
-/
namespace SevenCycle.FlatActual
open Finset Matrix SevenCycle.FlatPair SevenCycle.FlatProduct SevenCycle.FlatWitness
  SevenCycle.FlatDual SevenCycle.FlatCover
noncomputable section

variable {I : Type} [Fintype I]

def bit (C : Finset (Words I)) (z : Words I) : ℝ := if z ∈ C then 1 else 0

def shifted (C : Finset (Words I)) (z : Words I) (x : Words I) := bit C (z+x)
def pair (C : Finset (Words I)) (x : Words I) :=
  (C.card : ℝ)⁻¹ * ∑ z ∈ C, shifted C z x

theorem bit_pos (C : Finset (Words I)) (z : Words I) : 0 ≤ bit C z := by
  unfold bit
  split <;> norm_num

theorem coincident (C : Finset (Words I)) (z x : Words I) :
    shifted C z x * shifted C z x = shifted C z x := by
  unfold shifted bit
  split <;> norm_num

def part (C B : Finset (Words I)) : Matrix (Words I) (Words I) ℝ :=
  (C.card : ℝ)⁻¹ • ∑ z ∈ B, vecMulVec (shifted C z) (star (shifted C z))

theorem part_psd (C B : Finset (Words I)) : (part C B).PosSemidef := by
  apply PosSemidef.smul _ (by positivity : 0 ≤ (C.card : ℝ)⁻¹)
  induction B using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert z B hz ih =>
    rw [sum_insert hz]
    exact PosSemidef.add (posSemidef_vecMulVec_self_star _) ih

theorem entry (C B : Finset (Words I)) (x y : Words I) :
    part C B x y = (C.card : ℝ)⁻¹ * ∑ z ∈ B, shifted C z x * shifted C z y := by
  simp only [part,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,
    star_trivial]

variable [DecidableEq I]

omit [DecidableEq I] in
theorem origin (C : Finset (Words I)) (x : Words I) :
    part C C x 0 = pair C x := by
  rw [entry,pair]
  congr 1
  apply sum_congr rfl
  intro z hz
  simp [shifted,bit,hz]

theorem entire (C : Finset (Words I)) : part C univ = matrix (pair C) := by
  ext x y
  rw [entry,matrix,Matrix.of_apply,pair]
  congr 1
  calc
    _ = ∑ z, (if z+y ∈ C then shifted C (z+y) (x-y) else 0) := by
      apply sum_congr rfl
      intro z _
      rw [shifted,shifted,shifted,show z+y+(x-y) = z+x by abel]
      by_cases hz : z+y ∈ C <;> simp [bit,hz]
    _ = ∑ z, (if z ∈ C then shifted C z (x-y) else 0) :=
      Equiv.sum_comp (Equiv.addRight y) (fun z => if z ∈ C then shifted C z (x-y) else 0)
    _ = _ := by rw [←sum_filter]; simp

omit [DecidableEq I] in
theorem absent {C : Finset (Words I)} (hc : Code C) {y : Words I} (hy : Close y)
    (hn : y ≠ 0) {z : Words I} (hz : z ∈ C) : shifted C z y = 0 := by
  have h : z+y ∉ C := by
    intro h
    have w : z+y ≠ z := fun g => hn (add_left_cancel (g.trans (add_zero z).symm))
    apply hc _ h _ hz w
    rwa [add_sub_cancel_left]
  simp [shifted,bit,h]

theorem actual {C : Finset (Words I)} (hc : Code C) : Split (pair C) (part C C) := by
  refine ⟨part_psd _ _,?_,?_,origin C,?_,?_⟩
  · have e : part C C + part C Cᶜ = matrix (pair C) := by
      rw [←entire,part,part,part,←smul_add,sum_add_sum_compl]
    rw [←e,add_sub_cancel_left]
    exact part_psd _ _
  · intro x y
    rw [entry]
    exact mul_nonneg (by positivity) (sum_nonneg fun z _ =>
      mul_nonneg (bit_pos _ _) (bit_pos _ _))
  · intro x
    simp only [entry,coincident,pair]
  intro x y hy hn
  rw [entry,sum_eq_zero (fun z hz => by rw [absent hc hy hn hz,mul_zero]),mul_zero]

theorem pair_sum {C : Finset (Words I)} (hc : C.Nonempty) :
    ∑ x, pair C x = C.card := by
  have pos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hc
  have e (z : Words I) : ∑ x, shifted C z x = (C.card:ℝ) := by
    unfold shifted
    have eq : ∑ x, bit C (z+x) = ∑ x, bit C x := Equiv.sum_comp (Equiv.addLeft z) (bit C)
    rw [eq]
    simp only [bit,←sum_filter]
    simp
  simp only [pair,←mul_sum]
  rw [sum_comm]
  simp only [e,sum_const,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]

theorem candidate {C : Finset (Words I)} (hc : Code C) (hC : C.Nonempty) :
    FlatMaximum.Candidate 0 (pair C) := by
  have hp : Good (pair C) := by
    change (matrix (pair C)).PosSemidef
    rw [←entire]
    exact part_psd _ _
  refine ⟨?_,symmetric hp,hp,?_,?_,?_⟩
  · have pos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
    have e : ∑ z ∈ C, shifted C z 0 = (C.card : ℝ) := by
      calc
        _ = ∑ _ ∈ C, (1:ℝ) := sum_congr rfl fun z hz => by simp [shifted,bit,hz]
        _ = _ := by simp
    rw [pair,e,inv_mul_cancel₀ pos.ne']
  · intro x
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => bit_pos _ _))
  · intro x hx hn
    rw [pair,sum_eq_zero (fun z hz => absent hc hx hn hz),mul_zero]
  intro A v ha
  have e : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
  simp [e]

theorem impossible {C : Finset (Words I)} [Nonempty I] (hc : Code C)
    {t : ℕ} : ¬ Witness t (pair C) := by
  intro h
  exact FlatCross.no_extension h ⟨_,actual hc⟩

end

end SevenCycle.FlatActual

#print axioms SevenCycle.FlatActual.bit_pos
#print axioms SevenCycle.FlatActual.coincident
#print axioms SevenCycle.FlatActual.part_psd
#print axioms SevenCycle.FlatActual.entry
#print axioms SevenCycle.FlatActual.origin
#print axioms SevenCycle.FlatActual.entire
#print axioms SevenCycle.FlatActual.absent
#print axioms SevenCycle.FlatActual.actual
#print axioms SevenCycle.FlatActual.pair_sum
#print axioms SevenCycle.FlatActual.candidate
#print axioms SevenCycle.FlatActual.impossible
