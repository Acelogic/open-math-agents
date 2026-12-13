import PairEnergy

/-!
Charge all separating coordinates. A collection of far rectangles
may overlap arbitrarily, provided their marked coordinates are distinct.
-/
namespace SevenCycle.PairSlices
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairMixture
  SevenCycle.PairRelaxation SevenCycle.PairEnergy
noncomputable section

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]

def cut (t : Letter) : ℝ := if t = 0 ∨ t = 1 ∨ t = -1 then 0 else 1
def count (x : Vec I) := ∑ i, cut (x i)

theorem count_cell (x : Vec I) :
    count x * (2*u^Fintype.card I) ≤
      3*Fintype.card I*K (Fintype.card I) univ x := by
  by_cases hp : 0 < Fintype.card I
  · obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [he,K,Nat.cast_succ,mul_assoc,mul_div_cancel₀ _ (by positivity),
      count,sum_mul,mul_sum]
    apply sum_le_sum
    intro i _
    unfold cut
    split
    · rw [zero_mul]
      apply mul_nonneg (by norm_num)
      split
      · exact nonneg _ _ _
      · exact mul_nonneg (D_nonneg _) (pow_nonneg u_pos.le _)
    · rename_i h
      rw [one_mul,if_neg (fun e => h (.inl e)),pow_succ']
      linarith only [mul_le_mul_of_nonneg_right (separated _ h) (pow_nonneg u_pos.le n)]
  · have hz := Nat.eq_zero_of_not_pos hp
    have he := card_eq_zero.mp (show (univ : Finset I).card = 0 by rw [card_univ,hz])
    simp [count,he,hz]

theorem many {Z : ℝ} (hz : 0 ≤ Z) (i j : Vec I) :
    count (i-j)*Z ≤ 2 * Fintype.card I * (N I)^2 * matrix I Z i j := by
  have ht := τ_pos
  have hn := N_pos I
  by_cases ne : i-j = 0
  · have eq : matrix I Z i j = 1/(Fintype.card (Vec I):ℝ) := by
      rw [matrix,candidate,id_eq,id_eq,ne,mixed_zero]
    rw [eq,ne]
    have z : count (0 : Vec I) = 0 := by simp [count,cut]
    rw [z,zero_mul]
    positivity
  rw [matrix,candidate,id_eq,id_eq,mixed,if_neg ne,zero_add]
  have e : (Fintype.card (Vec I) : ℝ) = N I := by simp [Vec,Letter,ZMod.card,N]
  rw [e]
  have w := mul_le_mul_of_nonneg_left (count_cell (i-j)) (show 0 ≤ Z*N I by positivity)
  rw [show u^(Fintype.card I) = τ^(Fintype.card I)/N I by
    unfold u N; rw [div_pow]] at w
  field_simp at w ⊢
  linarith only [w]

def rowCost (W : Vec I → Vec I → ℝ) (k : I) (i j : Vec I) :=
  cut (i k-j k) * W i j

theorem covers {Z : ℝ} (hz : 0 ≤ Z) (W : Vec I → Vec I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) {k : J → I} (hk : Function.Injective k) :
    Z * ∑ t, score (rowCost W (k t)) ≤
      2 * Fintype.card I * (N I)^2 * energy (matrix I Z) W := by
  have e : (∑ t, score (rowCost W (k t))) =
      ∑ i, ∑ j, ∑ t, rowCost W (k t) i j := by
    unfold score
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [e,energy,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  have h : (∑ t, cut ((i-j) (k t))) ≤ count (i-j) := by
    rw [←sum_image (f:=fun l => cut ((i-j) l)) hk.injOn]
    apply sum_le_univ_sum_of_nonneg
    intro l; unfold cut; split <;> norm_num
  unfold rowCost
  rw [←sum_mul,←mul_assoc,←mul_assoc,mul_comm Z]
  apply mul_le_mul_of_nonneg_right _ (hw _ _)
  exact (mul_le_mul_of_nonneg_right h hz).trans (many hz i j)

theorem combined {Z : ℝ} (hz : 0 ≤ Z) (W : Vec I → Vec I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) {k : J → I} (hk : Function.Injective k)
    {D R : ℝ} (hr : 0 ≤ R)
    (rect : ∀ t, D^2 ≤ 32 * score (rowCost W (k t)) * R) :
    Fintype.card J * (Z * D^2) ≤
      64 * Fintype.card I * (N I)^2 * R * energy (matrix I Z) W := by
  have h := sum_le_sum (s:=univ) fun t _ => rect t
  rw [sum_const,nsmul_eq_mul,card_univ,←sum_mul,←mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h hz,
    mul_le_mul_of_nonneg_right (covers hz W hw hk) hr]

end

end SevenCycle.PairSlices

#print axioms SevenCycle.PairSlices.count_cell
#print axioms SevenCycle.PairSlices.many
#print axioms SevenCycle.PairSlices.covers
#print axioms SevenCycle.PairSlices.combined
