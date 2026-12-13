import PairBox

/-!
Uniform bound for every translated cylinder. If there are s fixed pairs
and d free letters, use r τ^d p^min(s,d). For s ≤ d each loss at a fixed
letter can be paid by a saving at a distinct free letter.
-/
namespace SevenCycle.PairEstimate
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairBox
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def B (s d : ℕ) : ℝ := r * τ^d * p^min s d
def c := 1/(τ*p) + 2/τ
def charge (s d : ℕ) : ℝ := if d < s then B s d else B s d / p

theorem pay : 1/p + c ≤ 2 := by
  have h : 0 < τ := τ_pos
  have hp : 0 < p := p_pos
  unfold c
  field_simp
  unfold p u
  nlinarith [bounds.1]

theorem saved : c ≤ 1 := by
  have h : 1 ≤ 1/p := (le_div_iff₀ p_pos).mpr (by linarith [p_small])
  linarith [pay]

theorem B_pos (s d : ℕ) : 0 < B s d :=
  mul_pos (mul_pos (by linarith [r_big]) (pow_pos τ_pos _)) (pow_pos p_pos _)

theorem fix_step (s d : ℕ) : B s d ≤ charge (s+1) d := by
  unfold charge
  split
  · rename_i h
    rw [B,B,min_eq_right (show d ≤ s by omega),min_eq_right (show d ≤ s+1 by omega)]
  · rename_i h
    rw [le_div_iff₀ p_pos,B,B,min_eq_left (by omega : s ≤ d),
      min_eq_left (by omega : s+1 ≤ d),pow_succ]
    exact le_of_eq (by ring)

theorem noise (s d : ℕ) : r * τ^d * p^s ≤ B s d := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p_pos.le p_small.le (min_le_left s d))
    (mul_nonneg (by linarith [r_big]) (pow_nonneg τ_pos.le _))

theorem free_step (s d : ℕ) :
    B s d + (τ-1) * (τ^d * p^s) ≤ c * B s (d+1) := by
  rw [c,add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (mul_pos τ_pos p_pos)]
    have h := pow_le_pow_of_le_one p_pos.le p_small.le
      (show min s (d+1) ≤ min s d+1 by omega)
    rw [B,B,pow_succ]
    calc
      _ = r * (τ^d*τ) * p^(min s d+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h
        (mul_nonneg (by linarith [r_big]) (mul_nonneg (pow_nonneg τ_pos.le _) τ_pos.le))
  · rw [div_mul_eq_mul_div, le_div_iff₀ τ_pos,B,pow_succ]
    have h := pow_le_pow_of_le_one p_pos.le p_small.le (min_le_left s (d+1))
    calc
      _ = 2*(r*(τ^d*τ)) * p^s := by rw [show τ-1 = 2*r by unfold τ; ring]; ring
      _ ≤ 2*(r*(τ^d*τ)) * p^min s (d+1) := by
        exact mul_le_mul_of_nonneg_left h
          (mul_nonneg (by norm_num) (mul_nonneg (by linarith [r_big])
            (mul_nonneg (pow_nonneg τ_pos.le _) τ_pos.le)))
      _ = _ := by ring

theorem account (s d : ℕ) :
    s * charge s d + d * (c * B s d) ≤ ((s:ℝ)+d)*B s d := by
  have h := B_pos s d
  unfold charge
  split
  · have hc := mul_le_of_le_one_left h.le saved
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))
  · rename_i he
    have le : (s:ℝ) ≤ d := by exact_mod_cast Nat.le_of_not_lt he
    have h1 := mul_le_mul_of_nonneg_left pay (mul_nonneg (Nat.cast_nonneg s) h.le)
    have h2 := mul_le_mul_of_nonneg_left saved (mul_nonneg (sub_nonneg.mpr le) h.le)
    rw [show B s d / p = B s d * (1/p) by ring]
    linarith only [h1,h2]

theorem scale {n : ℕ} {A : Finset I} (E : Finset I) (v : Vec I) (ha : A.card = n) :
    u^n * (box A E v).card = τ^free A E * p^fixed A E := by
  rw [card_box,←ha,←size A E,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  norm_num
  unfold p
  rw [mul_pow,show τ = 7*u by unfold u; ring, mul_pow]
  ring

theorem bound (n : ℕ) (A E : Finset I) (v : Vec I) (ha : A.card = n) :
    mass n A E v ≤ B (fixed A E) (free A E) := by
  induction n generalizing A with
  | zero =>
    rw [card_eq_zero.mp ha,mass]
    have h : (box (∅ : Finset I) E v).card = 1 := by simp [card_box,fixed,free]
    simp only [K,sum_const,nsmul_eq_mul,h,Nat.cast_one,mul_one]
    simpa [B,free] using r_big.le
  | succ n ih =>
    rw [recurrence,div_le_iff₀ (by positivity),mul_comm]
    have hsize : (n+1:ℝ) = (fixed A E:ℝ) + free A E := by
      exact_mod_cast (show n+1 = fixed A E + free A E by rw [size,ha])
    rw [hsize,←sum_filter_add_sum_filter_not A (· ∈ E)]
    apply le_trans _ (account _ _)
    apply add_le_add
    · change _ ≤ ((A.filter (· ∈ E)).card:ℝ) * _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have ha' : (A.erase i).card = n := by rw [card_erase_of_mem hi,ha]; rfl
      obtain ⟨hf,hu⟩ := counts hi he
      rw [component,allowed,if_pos he,mul_assoc,scale E v ha',hf,hu]
      apply le_trans _ (fix_step _ _)
      split
      · rename_i h
        rw [off_edge _ h,zero_mul,add_zero]
        exact ih _ ha'
      · rw [zero_add,←mul_assoc]
        apply le_trans _ (noise _ _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (off_le _) (pow_nonneg τ_pos.le _))
          (pow_nonneg p_pos.le _)
    · change _ ≤ ((A.filter (· ∉ E)).card:ℝ) * _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have ha' : (A.erase i).card = n := by rw [card_erase_of_mem hi,ha]; rfl
      obtain ⟨hf,hu⟩ := counts_free hi he
      rw [component,allowed,if_neg he,if_pos (mem_univ _),off_all,
        mul_assoc,scale E v ha',hf,hu]
      exact (add_le_add (ih _ ha') le_rfl).trans (free_step _ _)

end

end SevenCycle.PairEstimate

#print axioms SevenCycle.PairEstimate.pay
#print axioms SevenCycle.PairEstimate.saved
#print axioms SevenCycle.PairEstimate.B_pos
#print axioms SevenCycle.PairEstimate.fix_step
#print axioms SevenCycle.PairEstimate.noise
#print axioms SevenCycle.PairEstimate.free_step
#print axioms SevenCycle.PairEstimate.account
#print axioms SevenCycle.PairEstimate.scale
#print axioms SevenCycle.PairEstimate.bound
