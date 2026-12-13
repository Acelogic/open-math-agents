import FlatLift

/-!
Control the perturbation on all differences with the binomial theorem.
The parameters are explicit and there is no floating point arithmetic.
-/
namespace SevenCycle.FlatBounds
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift
noncomputable section

def z : ℝ := 90/7
def bnd : ℝ := 22/15

theorem zbig : 3/2 ≤ z := by norm_num [z]
theorem zpos : 0 < z := by norm_num [z]

theorem num : z^7*bnd^22 ≤ 93/100 * τ^22 := by
  calc
    _ ≤ 93/100 * (3317667/1000000:ℝ)^22 := by norm_num [z,bnd]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) bounds.1.le _) (by norm_num)

theorem ratio {n : ℕ} (hn : 2200 ≤ n) : (400:ℝ)^22*(93/100)^n ≤ 1 := by
  have small : (400:ℝ) * (93/100)^100 ≤ 1 := by norm_num
  calc
    _ ≤ (400:ℝ)^22*((93/100)^100)^22 := by
      rw [←pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ ≤ _ := by rw [←mul_pow]; exact pow_le_one₀ (by positivity) small

theorem tilted {n t : ℕ} (hn : 2200 ≤ n) (ht : 22*t ≤ 7*n) :
    400*z^t*bnd^n ≤ τ^n := by
  have b0 : 0 < bnd := by norm_num [bnd]
  have u0 := τ_pos
  have rz := pow_le_pow_right₀ (show 1 ≤ z by linarith [zbig]) ht
  apply le_of_pow_le_pow_left₀ (by decide : 22 ≠ 0) (by positivity)
  calc
    _ = 400^22 * ((z^(22*t))*((bnd^22)^n)) := by
       rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm t,mul_comm n,mul_assoc,pow_mul bnd 22 n]
    _ ≤ 400^22 * (z^7*bnd^22)^n := by
       rw [mul_pow,←pow_mul z 7 n]
       gcongr
    _ ≤ 400^22 * (93/100 * τ^22)^n := by
       have := zpos
       exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) num _) (by norm_num)
    _ ≤ _ := by
       rw [mul_pow,←mul_assoc,←pow_mul,mul_comm 22,pow_mul]
       exact mul_le_of_le_one_left (by positivity) (ratio hn)

theorem binomial {n t : ℕ} (ht : t ≤ n) :
    ∑ k ∈ range (t+1), (n.choose k:ℝ) * 6^k * z^(t-k) ≤ z^t * bnd^n := by
  have eq : bnd = 6/z + 1 := by norm_num [bnd,z]
  have hz := zpos
  rw [eq,add_pow,mul_sum]
  apply le_trans (b := ∑ k ∈ range (t+1), z^t*((6/z)^k * 1^(n-k)*(n.choose k:ℝ)))
  · apply sum_le_sum
    intro k hk
    have h : k ≤ t := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [pow_sub₀ _ hz.ne' h,div_pow,one_pow]
    apply le_of_eq
    ring
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)


variable {I : Type} [Fintype I] [DecidableEq I]

theorem effect {k t : ℕ} (hk : k ≤ t) {p : Finset I → Finset I}
    (hp : Valid k (t+5) p) {A : Finset I} (ha : A ∈ layer I k) (x : Words I) :
    |move k (t+5) p A x| ≤ 2 * 6^k * ((3/2)^5 * z^(t-k)) := by
  have e := diff_abs A x
  rw [FlatPadding.mem.mp ha] at e
  have h := hh_abs (p A \ A) x
  rw [extra hp ha,mul_pow] at h
  have cp := cone_pos
  have m : (3/2:ℝ)^(t+5-k) ≤ (3/2)^5*z^(t-k) := by
    rw [show t+5-k=5+(t-k) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) zbig _) (by positivity)
  rw [move,abs_div,abs_mul,abs_of_pos (by positivity : 0 < cone^(t+5-k)),div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul e h (abs_nonneg _) (by positivity))
  rw [←mul_assoc]
  gcongr

theorem cost {k t : ℕ} (hk : k ≤ t) {p : Finset I → Finset I}
    (hp : Valid k (t+5) p) (x : Words I) :
    |newChunk k (t+5) p x - chunk k x| ≤
      32*((Fintype.card I).choose k:ℝ)*6^k*z^(t-k) := by
  have h1 : 1 ≤ z^(t-k) := one_le_pow₀ (by linarith [zbig])
  have h (a : Finset I) (ha : a ∈ layer I k) :
      |move k (t+5) p a x - diff a x| ≤ 32*6^k*z^(t-k) := by
    have b := diff_abs a x
    rw [FlatPadding.mem.mp ha] at b
    have hn := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 6^k)
    linarith only [abs_sub (move k (t+5) p a x) (diff a x), b, effect hk hp ha x,
      hn, show 0 ≤ (6:ℝ)^k by positivity]
  rw [newChunk,chunk,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,FlatPadding.card]
  exact le_of_eq (by ring)

theorem close_basic {t : ℕ} {P : ℕ → Finset I → Finset I} (hp : System t (t+5) P)
    (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I) (x : Words I) :
    |lift t P x - basic x| ≤ 8/100 * τ^(Fintype.card I) := by
  have t0 : t ≤ Fintype.card I := by omega
  rw [lift,small_high t0,add_sub_add_left_eq_sub,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h (k : ℕ) (hk : k ∈ range (t+1)) :
      |newChunk k (t+5) (P k) x - chunk k x| ≤
        32 * (((Fintype.card I).choose k:ℝ)*6^k*z^(t-k)) := by
    have hx := Nat.le_of_lt_succ (mem_range.mp hk)
    apply le_trans (cost hx (hp k hx) x)
    exact le_of_eq (by ring)
  apply le_trans (sum_le_sum h)
  rw [←mul_sum]
  linarith only [binomial t0,tilted hn ht]

theorem far_bounds {t : ℕ} {P : ℕ → Finset I → Finset I} (hp : System t (t+5) P)
    (hn : 2200 ≤ Fintype.card I) (ht : 22*t ≤ 7*Fintype.card I)
    (x : Words I) (hx : ¬ Close x) :
    1/5 * τ^(Fintype.card I) ≤ lift t P x ∧ lift t P x ≤ 9/5 * τ^(Fintype.card I) := by
  have h1 := abs_le.mp (close_basic hp hn ht x)
  have h2 := abs_le.mp (basic_far x hx)
  have h3 := pow_nonneg τ_pos.le (Fintype.card I)
  constructor <;> linarith

end

end SevenCycle.FlatBounds

#print axioms SevenCycle.FlatBounds.zbig
#print axioms SevenCycle.FlatBounds.zpos
#print axioms SevenCycle.FlatBounds.num
#print axioms SevenCycle.FlatBounds.ratio
#print axioms SevenCycle.FlatBounds.tilted
#print axioms SevenCycle.FlatBounds.binomial
#print axioms SevenCycle.FlatBounds.effect
#print axioms SevenCycle.FlatBounds.cost
#print axioms SevenCycle.FlatBounds.close_basic
#print axioms SevenCycle.FlatBounds.far_bounds
