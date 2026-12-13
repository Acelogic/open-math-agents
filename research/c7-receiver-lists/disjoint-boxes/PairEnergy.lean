import PairActual
import TensorSampling

/-!
The same feasible witness controls every entry on a far pair. A
distinguishable rectangle carrying an approximate diagonal after
reduction modulo two therefore costs energy in every such test.
-/
namespace SevenCycle.PairEnergy
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairMixture
  SevenCycle.PairRelaxation
noncomputable section

variable {I V : Type} [DecidableEq I] [Fintype I] [Fintype V]

theorem separated (t : Letter) (h : ¬(t = 0 ∨ t = 1 ∨ t = -1)) :
    2*u ≤ 3*D t := by
  have ha : 1 ≤ 3*a := by linarith [a_pos]
  have hb : 1 ≤ 3*b := by unfold b; nlinarith [a_pos,a_bounds.2]
  have hu : 2*u ≤ 1 := p_small.le
  rcases seven t with h'|h'|h'|h'|h'|h'|h' <;> subst t
  · exact (h (.inl rfl)).elim
  · exact (h (.inr (.inl rfl))).elim
  · exact hu.trans ha
  · exact hu.trans hb
  · exact hu.trans hb
  · exact hu.trans ha
  · exact (h (.inr (.inr rfl))).elim

theorem cell {x : Vec I} (h : ¬ Near x) :
    2*u^(Fintype.card I) ≤ 3*Fintype.card I*K (Fintype.card I) univ x := by
  unfold Near at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hn : x i ≠ 0 := fun e => hi (.inl e)
  have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [he,K,Nat.cast_succ,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have h0 (j : I) (_ : j ∈ univ) :
      0 ≤ (if x j = 0 then K n (univ.erase j) x else D (x j)*u^n) := by
    split
    · exact nonneg _ _ _
    · exact mul_nonneg (D_nonneg _) (pow_nonneg u_pos.le _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum h0 (mem_univ i)) (by norm_num : (0:ℝ) ≤ 3))
  rw [if_neg hn,pow_succ']
  linarith only [mul_le_mul_of_nonneg_right (separated _ hi) (pow_nonneg u_pos.le n)]

def N (I : Type) [Fintype I] : ℝ := 7^Fintype.card I
def matrix (I : Type) [DecidableEq I] [Fintype I] (Z : ℝ) :=
  candidate (id : Vec I → Vec I) (3*Z/(4*τ^Fintype.card I))

theorem N_pos (I : Type) [Fintype I] : 0 < N I := by unfold N; positivity

theorem far {Z : ℝ} (hz : 0 ≤ Z) (i j : Vec I) (h : ¬Near (i-j)) :
    Z ≤ 2 * Fintype.card I * (N I)^2 * matrix I Z i j := by
  have ne : i-j ≠ 0 := by intro he; apply h; rw [he]; intro k; exact .inl rfl
  rw [matrix,candidate,id_eq,id_eq,mixed,if_neg ne,zero_add]
  have e : (Fintype.card (Vec I) : ℝ) = N I := by
    simp [Vec,Letter,ZMod.card,N]
  rw [e]
  have ht := τ_pos
  have hn := N_pos I
  have w := mul_le_mul_of_nonneg_left (cell h) (show 0 ≤ Z*N I by positivity)
  rw [show u^(Fintype.card I) = τ^(Fintype.card I)/N I by
    unfold u N; rw [div_pow]] at w
  field_simp at w ⊢
  linarith only [w]

def energy (X W : V → V → ℝ) := ∑ i, ∑ j, X i j * W i j

theorem lower {Z : ℝ} (hz : 0 ≤ Z) (W : Vec I → Vec I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, Near (i-j) → W i j = 0) :
    Z * score W ≤ 2 * Fintype.card I * (N I)^2 * energy (matrix I Z) W := by
  unfold score energy
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : Near (i-j)
  · simp [hs i j h]
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (far hz i j h) (hw i j)

theorem restriction {W : Vec I → Vec I → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    {x y : V → Vec I} (hx : Function.Injective x) (hy : Function.Injective y) :
    (∑ i, ∑ j, W (x i) (y j)) ≤ score W := by
  have e (i : V) : (∑ j, W (x i) (y j)) ≤ ∑ j, W (x i) j := by
    rw [←sum_image (f:=W (x i)) hy.injOn]
    exact sum_le_univ_sum_of_nonneg (hw (x i))
  apply le_trans (sum_le_sum (fun i _ => e i))
  rw [←sum_image (f:=fun i => ∑ j, W i j) hx.injOn]
  exact sum_le_univ_sum_of_nonneg fun i => sum_nonneg fun j _ => hw i j

open SevenCycle.TensorDecoder SevenCycle.TensorSampling

theorem rectangle [DecidableEq V] {x y : V → Vec I} (hx : Function.Injective x) (hy : Function.Injective y)
    {W : Vec I → Vec I → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    {M : Matrix V V ℤ} {bits : ℕ} {a : V → ℝ} {G : V → V → ℤ} {E : V → V → ℝ}
    (fit : Fits (m:=0) (fun _ => 0) M bits a G E) (ha : ∀ i, |a i| ≤ 1)
    (zero : ∀ i, E i i = 0)
    (cost : ∀ i j, (if i=j then a i^2 else 0) + E i j^2 ≤ W (x i) (y j)) :
    diagonal a^2 ≤ 32 * PairRelaxation.score W * (((bits:ℝ)+1) * M.rank) := by
  have he : diagonal a + total E ≤ PairRelaxation.score W := by
    apply le_trans _ (restriction hw hx hy)
    have h := sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => cost i j))
    simpa [sum_add_distrib,diagonal,total] using h
  have hd : 0 ≤ diagonal a := by unfold diagonal; positivity
  have t := robust_rank fit ha zero
  rw [pow_zero,one_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem obstruction {Z : ℝ} (hz : 0 ≤ Z)
    {W : Vec I → Vec I → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hs : ∀ i j, Near (i-j) → W i j = 0)
    {D R : ℝ} (hr : 0 ≤ R) (rect : D^2 ≤ 32 * PairRelaxation.score W * R) :
    Z * D^2 ≤ 64 * Fintype.card I * (N I)^2 * R * energy (matrix I Z) W := by
  apply le_trans (mul_le_mul_of_nonneg_left rect hz)
  linarith only [mul_le_mul_of_nonneg_right (lower hz W hw hs) hr]

end

end SevenCycle.PairEnergy

#print axioms SevenCycle.PairEnergy.separated
#print axioms SevenCycle.PairEnergy.cell
#print axioms SevenCycle.PairEnergy.N_pos
#print axioms SevenCycle.PairEnergy.far
#print axioms SevenCycle.PairEnergy.lower
#print axioms SevenCycle.PairEnergy.restriction
#print axioms SevenCycle.PairEnergy.rectangle
#print axioms SevenCycle.PairEnergy.obstruction
