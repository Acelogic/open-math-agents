import ErasureOrthogonal

/-! Counting sequences of directions avoiding the support of a positive definite function. -/
namespace SevenCycle.CollisionDirections
open Finset SevenCycleDual SevenCycleRobust SevenCycleParity
open scoped BigOperators ComplexConjugate
noncomputable section
open Classical
variable {n : ℕ}

abbrev Weights (n : ℕ) := Block n → ℝ
def amp (p : Weights n) (a : Block n) := ∑ s, (p s : ℂ) * tone s a
def signal (p : Weights n) (a : Block n) := ∑ s, p s * (tone s a).re
def V (p : Weights n) := ∑ s, (p s)^2
def Valid (p : Weights n) := p 0 = 1 ∧ ∀ s, p s ∈ Set.Icc (0:ℝ) 1
def weight (s a : Block n) := (1+(tone s a).re)/2
def advance (p : Weights n) (a : Block n) : Weights n := fun s => p s * weight s a
def cut (R z : ℝ) := min z (R*z^2)
def P (R : ℝ) (p : Weights n) := ∑ s, cut R (p s)

theorem ortho (s t : Block n) :
    ∑ a, tone s a * conj (tone t a) = if s=t then (Fintype.card (Block n) : ℂ) else 0 := by
  have swap (z a : Block n) : tone z a = tone a z := by simp [tone,mul_comm]
  have hs (a) : tone s a * conj (tone t a) = tone (s-t) a := by
    rw [swap s a,swap t a,←tone_difference,swap a]
  simp_rw [hs]
  unfold tone
  rw [←Fintype.prod_sum (fun i (x : Letter) => ch ((s-t) i*x))]
  split
  next e => simp [e,Block,Letter,ZMod.card]
  next e =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact prod_eq_zero (mem_univ i)
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 (sub_ne_zero.mpr hi)))

theorem parseval (p : Weights n) :
    ∑ a, signal p a ^ 2 ≤ (Fintype.card (Block n) : ℝ) * V p := by
  have e : ∑ a, Complex.normSq (amp p a) = (Fintype.card (Block n) : ℝ) * V p := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,←Complex.mul_conj]
    have line (a : Block n) : amp p a * conj (amp p a) =
        ∑ s, ∑ t, (p s : ℂ) * (p t : ℂ) * (tone s a * conj (tone t a)) := by
      simp only [amp,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      ring
    simp_rw [line]
    rw [sum_comm]
    have inner (s : Block n) :
        ∑ a, ∑ t, (p s:ℂ) * (p t:ℂ) * (tone s a * conj (tone t a)) =
          (Fintype.card (Block n):ℂ) * (p s:ℂ)^2 := by
      rw [sum_comm]
      simp_rw [←mul_sum,ortho]
      simp [mul_ite,pow_two,mul_comm]
    simp_rw [inner]
    simp [V,mul_sum]
  rw [←e]
  apply sum_le_sum
  intro a _
  have h : signal p a = (amp p a).re := by simp [signal,amp]
  rw [h,Complex.normSq_apply,pow_two]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem w_bounds (s a : Block n) : weight s a ∈ Set.Icc (0:ℝ) 1 := by
  have h := Real.cos_le_one (2*Real.pi*(dot s a).val/7)
  have h' := Real.neg_one_le_cos (2*Real.pi*(dot s a).val/7)
  rw [weight,tone_dot,ch_re]
  constructor <;> linarith

theorem advance_valid {p : Weights n} (hp : Valid p) (a : Block n) :
    Valid (advance p a) := by
  constructor
  · norm_num [advance,weight,hp.1,tone]
  intro s
  exact ⟨mul_nonneg (hp.2 s).1 (w_bounds s a).1,
    mul_le_one₀ (hp.2 s).2 (w_bounds s a).1 (w_bounds s a).2⟩

theorem weight_square (s a : Block n) :
    weight s a ^ 2 = 3/8 + (tone s a).re/2 + (tone s (a+a)).re/8 := by
  have he : tone s (a+a) = tone s a * tone s a := by
    simp [tone,mul_add,AddChar.map_add_eq_mul,prod_mul_distrib]
  have h : Complex.normSq (tone s a) = 1 := by
    rw [Complex.normSq_eq_norm_sq,tone_dot]
    simp [ch,ZMod.stdAddChar_apply,Circle.norm_coe]
  rw [he,Complex.mul_re,weight]
  rw [Complex.normSq_apply] at h
  linarith

theorem update_V (p : Weights n) (a : Block n) :
    V (advance p a) = 3/8 * V p + 1/2 * signal (fun s => (p s)^2) a +
      1/8 * signal (fun s => (p s)^2) (a+a) := by
  unfold V signal advance
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [mul_pow,weight_square]
  ring


theorem V_mono (p : Weights n) (a : Block n) : V (advance p a) ≤ V p := by
  apply sum_le_sum
  intro s _
  unfold advance
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (w_bounds s a).1 (w_bounds s a).2)

theorem cut_nonneg {z R : ℝ} (hr : 1 ≤ R) (hz : 0 ≤ z) : 0 ≤ cut R z :=
  le_min hz (mul_nonneg (by linarith) (sq_nonneg _))

theorem cut_scale {z R w : ℝ} (hr : 1 ≤ R) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    cut R (z*w) ≤ cut R z * w := by
  unfold cut
  rw [min_mul_of_nonneg _ _ hw.1]
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hw.1 hw.2) (mul_nonneg (by linarith) (sq_nonneg _))

theorem residual_sq {z R : ℝ} (hr : 1 ≤ R) (hz : 0 ≤ z) :
    R * (z - cut R z)^2 ≤ cut R z := by
  unfold cut
  rcases le_total z (R*z^2) with h|h
  · rw [min_eq_left h]
    simpa using hz
  rw [min_eq_right h]
  have hr' : 0 ≤ R := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_self _ (mul_nonneg hr' (sq_nonneg z))) 2) hr'

theorem P_bounds {R : ℝ} {p : Weights n} (hr : 1 ≤ R) (hp : Valid p) :
    1 ≤ P R p ∧ P R p ≤ R * V p := by
  constructor
  · have h := single_le_sum (s:=univ) (f:=fun s => cut R (p s))
      (fun s _ => cut_nonneg hr (hp.2 s).1) (mem_univ 0)
    simpa [P,hp.1,cut,min_eq_left hr] using h
  unfold P V
  rw [mul_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem P_mono {R : ℝ} {p : Weights n} (hr : 1 ≤ R) (hp : Valid p) (a : Block n) :
    P R (advance p a) ≤ P R p := by
  apply sum_le_sum
  intro s _
  exact (cut_scale hr (w_bounds s a)).trans
    (mul_le_of_le_one_right (cut_nonneg hr (hp.2 s).1) (w_bounds s a).2)

def residual (R : ℝ) (p : Weights n) : Weights n := fun s => p s - cut R (p s)

theorem update_P {R : ℝ} {p : Weights n} (hr : 1 ≤ R) (a : Block n)
    (h : signal p a = 0) :
    2 * P R (advance p a) ≤ P R p - signal (residual R p) a := by
  rw [←add_zero (P R p - _),←h]
  unfold P signal residual
  rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  have q := cut_scale (z:=p s) hr (w_bounds s a)
  unfold advance
  unfold weight at q ⊢
  linarith

theorem double_sum (f : Block n → ℝ) : ∑ a, f (a+a) = ∑ a, f a := by
  let e : Block n ≃ Block n := {
    toFun := fun a => a+a
    invFun := fun a => fun i => 4*a i
    left_inv := by
      intro a
      funext i
      exact (show ∀ x : Letter, 4*(x+x)=x by decide +kernel) (a i)
    right_inv := by
      intro a
      funext i
      exact (show ∀ x : Letter, 4*x+4*x=x by decide +kernel) (a i) }
  exact Equiv.sum_comp e f


def rare (R : ℝ) (p : Weights n) (a : Block n) : Prop :=
  if R < V p then (2/5:ℝ)*V p < V (advance p a)
  else P R p / 10 < |signal (residual R p) a|

theorem V_variance {p : Weights n} (hp : Valid p) :
    ∑ a, (V (advance p a) - 3/8*V p)^2 ≤
    25/64 * ((Fintype.card (Block n):ℝ) * V p) := by
  let q : Weights n := fun s => (p s)^2
  have e : V q ≤ V p := by
    apply sum_le_sum
    intro s _
    exact pow_le_pow_left₀ (sq_nonneg _) (by
      dsimp [q]
      rw [sq]
      exact mul_le_of_le_one_right (hp.2 s).1 (hp.2 s).2) 2
  have k := (parseval q).trans (mul_le_mul_of_nonneg_left e (by positivity))
  calc
    _ ≤ ∑ a, (5/16 * signal q a ^ 2 + 5/64 * signal q (a+a) ^ 2) := by
      apply sum_le_sum
      intro a _
      rw [update_V]
      dsimp [q]
      linarith only [sq_nonneg (signal (fun s => (p s)^2) a -
        signal (fun s => (p s)^2) (a+a))]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,double_sum (fun a => signal q a ^ 2)]
      linarith only [k]

theorem tail_variance {p : Weights n} (hp : Valid p) {R : ℝ} (hr : 1 ≤ R) :
    R * ∑ a, signal (residual R p) a ^ 2 ≤ (Fintype.card (Block n):ℝ) * P R p := by
  apply (mul_le_mul_of_nonneg_left (parseval (residual R p))
    (show 0 ≤ R by linarith)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold V
  rw [mul_sum]
  exact sum_le_sum fun s _ => residual_sq hr (hp.2 s).1

theorem rare_bound {p : Weights n} (hp : Valid p) {R : ℝ} (hr : 1 ≤ R) :
    ((univ.filter (rare R p)).card:ℝ) * R ≤ 625 * Fintype.card (Block n) := by
  let S := univ.filter (rare R p)
  have hR : 0 < R := by linarith
  by_cases high : R < V p
  · have hV : 0 < V p := hR.trans high
    have low : (S.card:ℝ)*(V p/40)^2 ≤ 25/64*((Fintype.card (Block n):ℝ)*V p) := by
      apply le_trans _ (V_variance hp)
      have e := sum_le_sum_of_subset_of_nonneg (f:=fun a => (V (advance p a)-3/8*V p)^2)
        (subset_univ S) (fun _ _ _ => sq_nonneg _)
      apply le_trans _ e
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro a ha
      have h := (mem_filter.mp ha).2
      rw [rare,if_pos high] at h
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2
    change (S.card:ℝ)*R ≤ _
    apply (mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg S.card)).trans
    apply le_of_mul_le_mul_right _ hV
    linarith only [low]
  · have hP := (P_bounds hr hp).1
    have low : (S.card:ℝ)*(P R p/10)^2 ≤ ∑ a, signal (residual R p) a ^ 2 := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => signal (residual R p) a ^ 2)
        (subset_univ S) (fun _ _ _ => sq_nonneg _))
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro a ha
      have h := (mem_filter.mp ha).2
      rw [rare,if_neg high] at h
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ P R p/10) h.le 2).trans (sq_abs _).le
    have up := (mul_le_mul_of_nonneg_left low hR.le).trans (tail_variance hp hr)
    change (S.card:ℝ)*R ≤ _
    apply le_of_mul_le_mul_right _ (show 0<P R p by linarith)
    have q := mul_le_mul_of_nonneg_left hP (show 0 ≤ (S.card:ℝ)*R*P R p by
      have : 0 < P R p := by linarith
      positivity)
    linarith only [up,q,show 0 ≤ (Fintype.card (Block n):ℝ)*P R p from
      mul_nonneg (by positivity) (by linarith)]

theorem late_drop {p : Weights n} {R : ℝ} (hr : 1 ≤ R) (a : Block n)
    (hl : V p ≤ R) (h : signal p a = 0) (normal : ¬ rare R p a) :
    P R (advance p a) ≤ 11/20 * P R p := by
  rw [rare,if_neg (not_lt.mpr hl),not_lt] at normal
  linarith only [update_P hr a h,(abs_le.mp normal).1]


def bank (R : ℝ) (p : Weights n) : ℝ :=
  if R < V p then
    (Real.log (V p)-Real.log R)/Real.log (5/2) + 1 + 2*Real.log R/Real.log (20/11)
  else Real.log (P R p)/Real.log (20/11)

theorem bank_bounds {p : Weights n} (hp : Valid p) {R : ℝ} (hr : 1 ≤ R) :
    0 ≤ bank R p ∧ (V p ≤ R → bank R p ≤ 2*Real.log R/Real.log (20/11)) := by
  have a := Real.log_pos (show (1:ℝ)<5/2 by norm_num)
  have b := Real.log_pos (show (1:ℝ)<20/11 by norm_num)
  have h := Real.log_nonneg hr
  have r : 0 < R := by linarith
  have hP := P_bounds hr hp
  rw [bank]
  split
  next high =>
    have hl := Real.log_le_log r high.le
    refine ⟨?_,fun h' => (high.not_ge h').elim⟩
    have : 0 ≤ Real.log (V p) - Real.log R := by linarith
    positivity
  next low =>
    refine ⟨div_nonneg (Real.log_nonneg hP.1) b.le,fun hv => ?_⟩
    apply div_le_div_of_nonneg_right _ b.le
    have q := Real.log_le_log (show 0 < P R p by linarith [hP.1])
      (hP.2.trans (mul_le_mul_of_nonneg_left hv r.le))
    rw [Real.log_mul r.ne' r.ne'] at q
    linarith

theorem step_bank {p : Weights n} (hp : Valid p) {R : ℝ} (hr : 1 ≤ R)
    (a : Block n) (h : signal p a = 0) :
    bank R (advance p a) + (if rare R p a then 0 else 1) ≤ bank R p := by
  have u := Real.log_pos (show (1:ℝ)<5/2 by norm_num)
  have v := Real.log_pos (show (1:ℝ)<20/11 by norm_num)
  have r : 0 < R := by linarith
  have small := V_mono p a
  by_cases he : R < V p
  · conv_rhs => rw [bank,if_pos he]
    by_cases he' : R < V (advance p a)
    · rw [bank,if_pos he']
      have hm := r.trans he'
      by_cases bad : rare R p a
      · rw [if_pos bad,add_zero]
        have le := Real.log_le_log hm small
        linarith only [div_le_div_of_nonneg_right
          (sub_le_sub le (le_refl (Real.log R))) u.le]
      rw [if_neg bad]
      rw [rare,if_pos he,not_lt] at bad
      have mul : V (advance p a)*(5/2) ≤ V p := by linarith only [bad]
      have step := Real.log_le_log (by positivity) mul
      rw [Real.log_mul hm.ne' (by norm_num)] at step
      have x : (Real.log (V (advance p a))-Real.log R)/Real.log (5/2) + 1 ≤
          (Real.log (V p)-Real.log R)/Real.log (5/2) := by
        field_simp
        linarith
      linarith only [x]
    have lift := (bank_bounds (advance_valid hp a) hr).2 (le_of_not_gt he')
    have z := div_nonneg (sub_nonneg.mpr (Real.log_le_log r he.le)) u.le
    split <;> linarith only [lift,z]
  · have lo := le_of_not_gt he
    rw [bank,if_neg (not_lt.mpr (small.trans lo)),bank,if_neg he]
    have hm : 0 < P R (advance p a) :=
      lt_of_lt_of_le zero_lt_one (P_bounds hr (advance_valid hp a)).1
    split
    next bad =>
      rw [add_zero]
      exact div_le_div_of_nonneg_right (Real.log_le_log hm (P_mono hr hp a)) v.le
    next normal =>
      have mul : P R (advance p a)*(20/11) ≤ P R p := by
        linarith only [late_drop hr a lo h normal]
      have step := Real.log_le_log (by positivity) mul
      rw [Real.log_mul hm.ne' (by norm_num)] at step
      field_simp
      linarith

def passes (p : Weights n) : List (Block n) → Prop
  | [] => True
  | a :: as => signal p a = 0 ∧ passes (advance p a) as

def exceptions (R : ℝ) (p : Weights n) : List (Block n) → ℕ
  | [] => 0
  | a :: as => (if rare R p a then 1 else 0) + exceptions R (advance p a) as

theorem path_bank {p : Weights n} (hp : Valid p) {R : ℝ} (hr : 1 ≤ R)
    (l : List (Block n)) (h : passes p l) :
    (l.length:ℝ) ≤ bank R p + exceptions R p l := by
  induction l generalizing p with
  | nil => simpa [exceptions] using (bank_bounds hp hr).1
  | cons a l ih =>
    rw [passes] at h
    have q := ih (advance_valid hp a) h.2
    have s := step_bank hp hr a h.1
    simp only [List.length_cons,exceptions,Nat.cast_add,Nat.cast_one]
    by_cases b : rare R p a
    · rw [if_pos b] at s ⊢
      push_cast
      linarith
    · rw [if_neg b] at s ⊢
      push_cast
      linarith


def threshold (m : ℕ) : ℝ := Real.exp (m*Real.log 2/24)
theorem threshold_ge (m : ℕ) : 1 ≤ threshold m := by
  rw [threshold,Real.one_le_exp_iff]
  have h := Real.log_pos (show (1:ℝ)<2 by norm_num)
  positivity

theorem budget {p : Weights n} (hp : Valid p) {m : ℕ} (hv : V p ≤ (11/5:ℝ)^m) :
    bank (threshold m) p ≤ 14/15 * m + 1 := by
  have h1 := Real.log_le_log (by positivity)
    (show (11/5:ℝ)^24 ≤ 2*(5/2)^20 by norm_num)
  have h2 := Real.log_le_log (by positivity)
    (show (2:ℝ)^5 ≤ (20/11)^6 by norm_num)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at h1
  rw [Real.log_pow,Real.log_pow] at h2
  norm_num at h1 h2
  have u := Real.log_pos (show (1:ℝ)<5/2 by norm_num)
  have v := Real.log_pos (show (1:ℝ)<20/11 by norm_num)
  have t := threshold_ge m
  have hl : 2*Real.log (threshold m)/Real.log (20/11) ≤ (m:ℝ)/10 := by
    rw [threshold,Real.log_exp,div_le_iff₀ v]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  by_cases h : threshold m < V p
  · have x := Real.log_le_log (show 0 < V p by linarith) hv
    rw [Real.log_pow] at x
    have hh : (Real.log (V p) - Real.log (threshold m))/Real.log (5/2) ≤ 5/6*m := by
      rw [threshold,Real.log_exp,div_le_iff₀ u]
      linarith only [x,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    rw [bank,if_pos h]
    linarith only [hh,hl]
  have w := (bank_bounds hp t).2 (not_lt.mp h)
  linarith

theorem many_exceptions {p : Weights n} (hp : Valid p) {m : ℕ} (hm : 240 ≤ m)
    (hv : V p ≤ (11/5:ℝ)^m) (l : List (Block n)) (hl : l.length=m) (h : passes p l) :
    m ≤ 16 * exceptions (threshold m) p l := by
  have r := path_bank hp (threshold_ge m) l h
  rw [hl] at r
  have q := budget hp hv
  have ht : (240:ℝ) ≤ m := by exact_mod_cast hm
  exact_mod_cast (show (m:ℝ) ≤ 16 * (exceptions (threshold m) p l:ℝ) by linarith)


def score (R u : ℝ) (p : Weights n) (l : List (Block n)) : ℝ :=
  if passes p l then u ^ exceptions R p l else 0

theorem score_cons {u : ℝ} (hu : 0 ≤ u) (R : ℝ) (p : Weights n) (a : Block n)
    (l : List (Block n)) : score R u p (a :: l) ≤
      (1 + if rare R p a then u else 0) * score R u (advance p a) l := by
  unfold score
  rw [passes,exceptions,pow_add]
  by_cases h : passes (advance p a) l
  · simp only [h,and_true,if_true]
    split_ifs <;> (try simp only [pow_one,pow_zero,add_zero,one_mul]) <;>
      first | positivity | linarith [pow_nonneg hu (exceptions R (advance p a) l)]
  · simp [h]

theorem sum_factor {p : Weights n} (hp : Valid p) {R u : ℝ} (hr : 1 ≤ R)
    (h : 625*u ≤ R) :
    ∑ a, (1 + if rare R p a then u else 0) ≤ 2*(Fintype.card (Block n):ℝ) := by
  have t := rare_bound hp hr
  let c : ℝ := (univ.filter (rare R p)).card
  have hc : 0 ≤ c := by unfold c; positivity
  have q := mul_le_mul_of_nonneg_left h hc
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  change (Fintype.card (Block n):ℝ) * 1 + c * u ≤ _
  change c * R ≤ _ at t
  linarith

theorem total_score {p : Weights n} (hp : Valid p) {R u : ℝ} (hr : 1 ≤ R)
    (hu : 0 ≤ u) (h : 625*u ≤ R) (k : ℕ) :
    ∑ A : Fin k → Block n, score R u p (List.ofFn A) ≤ (2*(Fintype.card (Block n):ℝ))^k := by
  induction k generalizing p with
  | zero => simp [score,passes,exceptions]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Block n)
    let G := (Fintype.card (Block n) : ℝ)
    let factor := fun a => (1 + if rare R p a then u else 0)
    rw [← Equiv.sum_comp e (fun A => score R u p (List.ofFn A)),Fintype.sum_prod_type]
    calc
      _ ≤ ∑ a, factor a * (2*G)^k := by
        refine sum_le_sum fun a _ => ?_
        have hf : 0 ≤ factor a := by unfold factor; split <;> linarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (advance_valid hp a)) hf)
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        have eq : List.ofFn (e (a,z)) = a :: List.ofFn z := by
          rw [List.ofFn_succ]
          simp [e,Fin.consEquiv]
        rw [eq]
        exact score_cons hu R p a _
      _ ≤ _ := by
        rw [← sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (sum_factor hp hr h) (by unfold G; positivity)

def accepted (m : ℕ) (p : Weights n) : Finset (Fin m → Block n) :=
  univ.filter fun A => passes p (List.ofFn A)

theorem weighted_count {p : Weights n} (hp : Valid p) {m : ℕ} (hm : 240 ≤ m)
    (hv : V p ≤ (11/5:ℝ)^m) {s : ℝ} (hs : 1 ≤ s) (ht : 625*s^16 ≤ threshold m) :
    ((accepted m p).card:ℝ) * s^m ≤ (2*(Fintype.card (Block n):ℝ))^m := by
  have hn : 0 ≤ s := by linarith
  refine le_trans ?_ (total_score hp (threshold_ge m) (by positivity) ht m)
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ A ∈ accepted m p, score (threshold m) (s^16) p (List.ofFn A) := by
      refine sum_le_sum fun A ha => ?_
      have h := (mem_filter.mp ha).2
      rw [score,if_pos h,← pow_mul]
      exact pow_le_pow_right₀ hs (many_exceptions hp hm hv (List.ofFn A) List.length_ofFn h)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => ?_
      unfold score
      split <;> positivity


/-- A quadratic exponent in the number of directions, even in a larger ambient space. -/
theorem count_passes {p : Weights n} (hp : Valid p) {m : ℕ} (hm : 1024 ≤ m)
    (hv : V p ≤ (11/5:ℝ)^m) :
    ((accepted m p).card:ℝ) * Real.exp ((m:ℝ)^2 * Real.log 2 / 1024) ≤
      (Fintype.card (Block n):ℝ)^m := by
  have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hml : 1024 * Real.log 2 ≤ (m:ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hlog.le
  let s := Real.exp (m*Real.log 2/512)
  have hs : 1 ≤ s := by unfold s; rw [Real.one_le_exp_iff]; positivity
  have ht : 625 * s^16 ≤ threshold m := by
    calc
      _ ≤ (2:ℝ)^10 * s^16 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = Real.exp (10*Real.log 2) * s^16 := by
        rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := by
        unfold s threshold
        rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
  have hb := weighted_count hp (by omega) hv hs ht
  rw [mul_pow] at hb
  have hw : Real.exp ((m:ℝ)^2 * Real.log 2 / 1024) * 2^m ≤ s^m := by
    have eq : (2:ℝ)^m = Real.exp (m*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    unfold s
    rw [eq,← Real.exp_add,← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hml (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^m by positivity)
  rw [mul_assoc,mul_comm ((Fintype.card (Block n):ℝ)^m)]
  exact le_trans (mul_le_mul_of_nonneg_left hw (by positivity)) hb


/-- The nonempty signed subsums. Zero belongs if there is a nontrivial ternary relation. -/
def reached : List (Block n) → Block n → Prop
  | [], _ => False
  | a :: l, z => reached l z ∨ (z-a=0 ∨ reached l (z-a)) ∨ (z+a=0 ∨ reached l (z+a))

theorem signal_step (p : Weights n) (a x : Block n) :
    4 * signal (advance p a) x = 2 * signal p x + signal p (x+a) + signal p (x-a) := by
  simp only [signal,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have he : tone s (x+a) = tone s x * tone s a := by
    simp [tone,mul_add,AddChar.map_add_eq_mul,prod_mul_distrib]
  rw [he,tone_difference,advance,weight]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem avoids_passes {p : Weights n} (l : List (Block n))
    (h : ∀ z, reached l z → signal p z = 0) : passes p l := by
  induction l generalizing p with
  | nil => trivial
  | cons a l ih =>
    rw [passes]
    refine ⟨h a (by simp [reached]), ih ?_⟩
    intro x hx
    have h1 := h x (by rw [reached]; exact Or.inl hx)
    have h2 := h (x+a) (by rw [reached]; exact Or.inr (Or.inl (Or.inr (by simpa using hx))))
    have h3 := h (x-a) (by rw [reached]; exact Or.inr (Or.inr (Or.inr (by simpa using hx))))
    linarith [signal_step p a x]

def avoiding (m : ℕ) (p : Weights n) : Finset (Fin m → Block n) :=
  univ.filter fun A => ∀ z, reached (List.ofFn A) z → signal p z = 0

theorem count_avoiding {p : Weights n} (hp : Valid p) {m : ℕ} (hm : 1024 ≤ m)
    (hv : V p ≤ (11/5:ℝ)^m) :
    ((avoiding m p).card:ℝ) * Real.exp ((m:ℝ)^2 * Real.log 2 / 1024) ≤
      (Fintype.card (Block n):ℝ)^m := by
  have sub : avoiding m p ⊆ accepted m p := by
    intro A h
    exact mem_filter.mpr ⟨mem_univ _,avoids_passes _ (mem_filter.mp h).2⟩
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Real.exp_pos _).le) (count_passes hp hm hv)


def profile (g : Weights n) : Weights n := fun s => signal g s / signal g 0

theorem signal_origin (g : Weights n) : signal g 0 = ∑ s, g s := by
  simp [signal,tone]

theorem profile_valid {g : Weights n} (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ s, 0 ≤ signal g s) (ht : 0 < signal g 0) : Valid (profile g) := by
  refine ⟨div_self ht.ne',fun s => ⟨div_nonneg (hf s) ht.le,(div_le_one ht).mpr ?_⟩⟩
  rw [signal_origin]
  apply sum_le_sum
  intro a _
  exact mul_le_of_le_one_right (hg a) (by have h := (w_bounds a s).2; unfold weight at h; linarith)

theorem inversion {g : Weights n} (hr : ∀ s, amp g s = (signal g s : ℂ)) (a : Block n) :
    signal (profile g) a = Fintype.card (Block n) * g a / signal g 0 := by
  have swap (z b : Block n) : tone z b = tone b z := by simp [tone,mul_comm]
  have hi : ∑ s, amp g s * conj (tone a s) = Fintype.card (Block n) * (g a : ℂ) := by
    simp only [amp,sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,← mul_sum,ortho]
    simp [mul_comm]
  simp only [hr] at hi
  have h := congrArg Complex.re hi
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  unfold signal profile
  simp only [div_mul_eq_mul_div,← sum_div]
  conv_lhs => arg 1; arg 2; ext s; rw [swap s a]
  exact congrArg (fun z => z / signal g 0) h

theorem profile_energy {g : Weights n} (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ s, 0 ≤ signal g s) (ht : 0 < signal g 0)
    (hr : ∀ s, amp g s = (signal g s : ℂ)) (h0 : g 0 = 1) :
    V (profile g) ≤ Fintype.card (Block n) / signal g 0 := by
  have h := inversion hr 0
  rw [h0,mul_one,signal_origin] at h
  rw [← h]
  refine sum_le_sum fun s _ => ?_
  obtain ⟨hl,hu⟩ := (profile_valid hg hf ht).2 s
  rw [sq]
  exact mul_le_of_le_one_right hl hu

/-- Count the lists avoiding every nonempty signed difference detected by g. -/
theorem count_directions {g : Weights n} (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ s, 0 ≤ signal g s) (ht : 0 < signal g 0)
    (hr : ∀ s, amp g s = (signal g s : ℂ)) (h0 : g 0 = 1)
    {m : ℕ} (hm : 1024 ≤ m) (htot : Fintype.card (Block n) / signal g 0 ≤ (11/5:ℝ)^m) :
    ((univ.filter (fun A : Fin m → Block n =>
      ∀ z, reached (List.ofFn A) z → g z = 0)).card:ℝ) *
      Real.exp ((m:ℝ)^2 * Real.log 2 / 1024) ≤ (Fintype.card (Block n):ℝ)^m := by
  have sub : (univ.filter (fun A : Fin m → Block n =>
      ∀ z, reached (List.ofFn A) z → g z = 0)) ⊆ avoiding m (profile g) := by
    intro A h
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    rw [inversion hr,(mem_filter.mp h).2 z hz,mul_zero,zero_div]
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Real.exp_pos _).le) (count_avoiding (profile_valid hg hf ht) hm
      ((profile_energy hg hf ht hr h0).trans htot))


open SevenCycleFourier (theta)
variable {k : ℕ} {ι : Type} [Fintype ι]

def entry (x : Letter) : ℝ :=
  (2*c*(if x=0 then 7 else 0) + (if x+1=0 then 7 else 0) +
    (if x-1=0 then 7 else 0)) / (2*(1+c))

theorem entry_cast (x : Letter) : (entry x : ℂ) = kernel x := by
  have nz : (2*(1+(c:ℂ))) ≠ 0 := by
    exact_mod_cast (show 2*(1+c) ≠ 0 by linarith [c_pos])
  unfold entry
  push_cast
  rw [div_eq_iff nz,mul_comm (kernel x),kernel_eval]
  split_ifs <;> simp

def outside (x y : Block k) : ℝ := ∏ i, entry (x i - y i)

theorem outside_nonneg (x y : Block k) : 0 ≤ outside x y := by
  have hc := c_pos
  apply prod_nonneg
  intro i _
  unfold entry
  split_ifs <;> positivity

theorem outside_diag (x : Block k) : outside x x = theta^k := by
  apply Complex.ofReal_injective
  simp [outside,entry_cast,kernel_zero]

def far (x y : Block k) : Prop :=
  ∃ i, x i-y i ≠ 0 ∧ x i-y i ≠ 1 ∧ x i-y i ≠ -1

theorem outside_far {x y : Block k} (h : far x y) : outside x y = 0 := by
  obtain ⟨i,ha,hb,hc⟩ := h
  apply prod_eq_zero (mem_univ i)
  apply Complex.ofReal_injective
  rw [entry_cast,kernel_far _ ha hb hc,Complex.ofReal_zero]

def pairs (u : ι → Block n) (v : ι → Block k) : Weights n :=
  fun d => ∑ x, ∑ y, if d = u x - u y then outside (v x) (v y) else 0

def field (u : ι → Block n) (v : ι → Block k) (s : Block n) (t : Block k) :=
  ∑ x, tone s (u x) * tone t (v x)

def power (u : ι → Block n) (v : ι → Block k) (s : Block n) :=
  ∑ t, mass t * Complex.normSq (field u v s t)

theorem pairs_amp (u : ι → Block n) (v : ι → Block k) (s : Block n) :
    amp (pairs u v) s = (power u v s : ℂ) := by
  have a : amp (pairs u v) s =
      ∑ x, ∑ y, (outside (v x) (v y) : ℂ) * tone s (u x - u y) := by
    simp only [amp,pairs,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (u x - u y)]
    · simp [tone,mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  rw [a]
  simp only [outside,Complex.ofReal_prod,entry_cast,expand,sum_mul,tone_difference]
  unfold power
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,← Complex.mul_conj,field,map_sum,
    map_mul,sum_mul,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
  ring

theorem power_nonneg (u : ι → Block n) (v : ι → Block k) (s : Block n) :
    0 ≤ power u v s :=
  sum_nonneg fun t _ => mul_nonneg (mass_nonneg t) (Complex.normSq_nonneg _)

theorem power_origin (u : ι → Block n) (v : ι → Block k) :
    (Fintype.card ι:ℝ)^2 ≤ power u v 0 := by
  have h := single_le_sum (s:=univ)
    (f:=fun t => mass t * Complex.normSq (field u v 0 t))
    (fun t _ => mul_nonneg (mass_nonneg t) (Complex.normSq_nonneg _)) (mem_univ 0)
  simpa [power,field,tone,mass,w_zero,Complex.normSq_eq_norm_sq] using h

def differences (u : ι → Block n) (v : ι → Block k) : Weights n :=
  fun d => pairs u v d / ((Fintype.card ι:ℝ) * theta^k)

theorem differences_amp (u : ι → Block n) (v : ι → Block k) (s : Block n) :
    amp (differences u v) s =
      ((power u v s / ((Fintype.card ι:ℝ)*theta^k) : ℝ) : ℂ) := by
  unfold amp differences
  simp only [Complex.ofReal_div,div_mul_eq_mul_div,← sum_div,← pairs_amp]
  rfl

theorem differences_signal (u : ι → Block n) (v : ι → Block k) (s : Block n) :
    signal (differences u v) s = power u v s / ((Fintype.card ι:ℝ)*theta^k) := by
  have h := congrArg Complex.re (differences_amp u v s)
  rw [Complex.ofReal_re] at h
  simpa [amp,signal] using h


def safe (u : ι → Block n) (v : ι → Block k) (l : List (Block n)) : Prop :=
  ¬reached l 0 ∧ ∀ x y, x ≠ y → (u x = u y ∨ reached l (u x - u y)) → far (v x) (v y)

theorem differences_diag [Nonempty ι] {u : ι → Block n} {v : ι → Block k}
    {l : List (Block n)} (h : safe u v l) : differences u v 0 = 1 := by
  have ht : 0 < theta := by linarith [theta_interval.1]
  have e (x y : ι) :
      (if 0 = u x - u y then outside (v x) (v y) else 0) =
      if x=y then theta^k else 0 := by
    by_cases eq : x=y
    · subst y; simp [outside_diag]
    rw [if_neg eq]
    split
    next q => exact outside_far (h.2 x y eq (Or.inl (sub_eq_zero.mp q.symm)))
    next => rfl
  unfold differences pairs
  rw [div_eq_iff (by positivity)]
  simp_rw [e]
  simp

theorem differences_avoid {u : ι → Block n} {v : ι → Block k} {l : List (Block n)}
    (h : safe u v l) (z : Block n) (hz : reached l z) : differences u v z = 0 := by
  have hn : z ≠ 0 := by rintro rfl; exact h.1 hz
  suffices pairs u v z = 0 by rw [differences,this,zero_div]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  split
  next he =>
    have eq : x ≠ y := by rintro rfl; simp [hn] at he
    exact outside_far (h.2 x y eq (Or.inr (he ▸ hz)))
  next => rfl

def good (m : ℕ) (u : ι → Block n) (v : ι → Block k) : Finset (Fin m → Block n) :=
  univ.filter fun A => safe u v (List.ofFn A)

/-- A code can be nonlinear. The directions need not span the block. -/
theorem count_code [Nonempty ι] (u : ι → Block n) (v : ι → Block k)
    {m : ℕ} (hm : 1024 ≤ m)
    (rate : (7:ℝ)^n * theta^k ≤ (11/5:ℝ)^m * Fintype.card ι) :
    ((good m u v).card:ℝ) * Real.exp ((m:ℝ)^2 * Real.log 2 / 1024) ≤ (7:ℝ)^(n*m) := by
  have ht : 0 < theta := by linarith [theta_interval.1]
  have card : (Fintype.card (Block n):ℝ) = (7:ℝ)^n := by simp [Block,Letter,ZMod.card]
  by_cases h : (good m u v).Nonempty
  · obtain ⟨A,hA⟩ := h
    have h0 := differences_diag (u:=u) (v:=v) (l:=List.ofFn A) (mem_filter.mp hA).2
    have hg : ∀ a, 0 ≤ differences u v a := by
      intro a
      refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) (by positivity)
      split
      · exact outside_nonneg _ _
      · exact le_rfl
    have hf : ∀ s, 0 ≤ signal (differences u v) s := by
      intro s
      rw [differences_signal]
      exact div_nonneg (power_nonneg _ _ _) (by positivity)
    have hr : ∀ s, amp (differences u v) s = (signal (differences u v) s : ℂ) := by
      intro s
      rw [differences_signal,differences_amp]
    have low : (Fintype.card ι:ℝ)/theta^k ≤ signal (differences u v) 0 := by
      rw [differences_signal,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (power_origin u v)
        (show 0 ≤ theta^k by positivity)]
    have pos : 0 < signal (differences u v) 0 := lt_of_lt_of_le (by positivity) low
    have ht' : Fintype.card (Block n) / signal (differences u v) 0 ≤ (11/5:ℝ)^m := by
      rw [div_le_iff₀ pos,card]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact rate
    have sub : good m u v ⊆ (univ.filter (fun B : Fin m → Block n =>
        ∀ z, reached (List.ofFn B) z → differences u v z = 0)) := by
      intro B hb
      exact mem_filter.mpr ⟨mem_univ _,differences_avoid (l:=List.ofFn B) (mem_filter.mp hb).2⟩
    have hcount := count_directions hg hf pos hr h0 hm ht'
    rw [card,← pow_mul] at hcount
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (Real.exp_pos _).le) hcount
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
  positivity


theorem letter_energy : ∑ r : Letter, w r ^ 2 ≤ (51/20:ℝ) := by
  have vanish (a : Letter) (ha : a ≠ 0) : ∑ r : Letter, (ch (a*r)).re = 0 := by
    have e : ∑ r : Letter, ch (a*r) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 ha)
    rw [←Complex.re_sum,e,Complex.zero_re]
  have term (r : Letter) :
      w r ^ 2 * (1+c)^2 =
        (c^2 + 1/2) + (2*c)*(ch (1*r)).re + (1/2)*(ch (2*r)).re := by
    have hm : Complex.normSq (ch r) = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      simp [ch,ZMod.stdAddChar_apply,Circle.norm_coe]
    rw [Complex.normSq_apply] at hm
    have hc := c_pos
    rw [w,one_mul,two_mul r,AddChar.map_add_eq_mul,Complex.mul_re,←mul_pow,
      div_mul_cancel₀ _ (show 1+c ≠ 0 by linarith)]
    linarith
  have pos : 0 < 1+c := by linarith [c_pos]
  have h := theta_interval
  change 331/100 < 7*c/(1+c) ∧ 7*c/(1+c) < 83/25 at h
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos] at h
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [sum_mul]
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    vanish 1 (by decide),vanish 2 (by decide),sum_const,card_univ,nsmul_eq_mul]
  simp only [Letter,ZMod.card]
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ c-1/2 by linarith) (show 0 ≤ 91/100-c by linarith)]

theorem mass_valid : Valid (mass (n:=n)) := by
  refine ⟨by simp [mass,w_zero],fun s => ⟨mass_nonneg s,?_⟩⟩
  unfold mass
  apply prod_le_one (fun i _ => w_nonneg _)
  intro i _
  unfold w
  rw [div_le_one (by linarith [c_pos]),ch_re]
  linarith [Real.cos_le_one (2*Real.pi*(s i).val/7)]

theorem mass_energy (t : ℕ) :
    V (mass (n:=33*t)) ≤ (11/5:ℝ)^(40*t) := by
  have e : V (mass (n:=33*t)) = (∑ r : Letter, w r ^ 2)^(33*t) := by
    unfold V mass
    simp_rw [←prod_pow]
    rw [← Fintype.prod_sum (fun _ : Fin (33*t) => fun x : Letter => w x ^ 2)]
    simp
  rw [e]
  apply le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) letter_energy _)
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem mass_far {z : Block n} (h : far z 0) : signal mass z = 0 := by
  have he := expand z 0
  have hz := outside_far h
  have hh := congrArg Complex.ofReal hz
  simp only [outside,Complex.ofReal_prod,entry_cast,Complex.ofReal_zero] at hh
  rw [he] at hh
  have hm : amp mass z = 0 := by simpa [amp,tone] using hh
  have q := congrArg Complex.re hm
  simpa [amp,signal] using q

/-- In the linear case the ternary sums themselves must land far from zero. -/
theorem count_linear {t : ℕ} (ht : 26 ≤ t) :
    ((univ.filter (fun A : Fin (40*t) → Block (33*t) =>
      ∀ z, reached (List.ofFn A) z → far z 0)).card:ℝ) *
        Real.exp (((40*t:ℕ):ℝ)^2 * Real.log 2 / 1024) ≤ (7:ℝ)^((33*t)*(40*t)) := by
  have h := count_avoiding (mass_valid (n:=33*t)) (by omega : 1024 ≤ 40*t) (mass_energy t)
  have sub : (univ.filter (fun A : Fin (40*t) → Block (33*t) =>
      ∀ z, reached (List.ofFn A) z → far z 0)) ⊆ avoiding (40*t) mass := by
    intro A ha
    exact mem_filter.mpr ⟨mem_univ _,fun z hz => mass_far ((mem_filter.mp ha).2 z hz)⟩
  have he : (Fintype.card (Block (33*t)):ℝ) = (7:ℝ)^(33*t) := by simp [Block,Letter,ZMod.card]
  rw [he,←pow_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Real.exp_pos _).le) h

end

end SevenCycle.CollisionDirections

#print axioms SevenCycle.CollisionDirections.ortho
#print axioms SevenCycle.CollisionDirections.parseval
#print axioms SevenCycle.CollisionDirections.w_bounds
#print axioms SevenCycle.CollisionDirections.advance_valid
#print axioms SevenCycle.CollisionDirections.weight_square
#print axioms SevenCycle.CollisionDirections.update_V
#print axioms SevenCycle.CollisionDirections.V_mono
#print axioms SevenCycle.CollisionDirections.cut_nonneg
#print axioms SevenCycle.CollisionDirections.cut_scale
#print axioms SevenCycle.CollisionDirections.residual_sq
#print axioms SevenCycle.CollisionDirections.P_bounds
#print axioms SevenCycle.CollisionDirections.P_mono
#print axioms SevenCycle.CollisionDirections.update_P
#print axioms SevenCycle.CollisionDirections.double_sum
#print axioms SevenCycle.CollisionDirections.V_variance
#print axioms SevenCycle.CollisionDirections.tail_variance
#print axioms SevenCycle.CollisionDirections.rare_bound
#print axioms SevenCycle.CollisionDirections.late_drop
#print axioms SevenCycle.CollisionDirections.bank_bounds
#print axioms SevenCycle.CollisionDirections.step_bank
#print axioms SevenCycle.CollisionDirections.path_bank
#print axioms SevenCycle.CollisionDirections.threshold_ge
#print axioms SevenCycle.CollisionDirections.budget
#print axioms SevenCycle.CollisionDirections.many_exceptions
#print axioms SevenCycle.CollisionDirections.score_cons
#print axioms SevenCycle.CollisionDirections.sum_factor
#print axioms SevenCycle.CollisionDirections.total_score
#print axioms SevenCycle.CollisionDirections.weighted_count
#print axioms SevenCycle.CollisionDirections.count_passes
#print axioms SevenCycle.CollisionDirections.signal_step
#print axioms SevenCycle.CollisionDirections.avoids_passes
#print axioms SevenCycle.CollisionDirections.count_avoiding
#print axioms SevenCycle.CollisionDirections.signal_origin
#print axioms SevenCycle.CollisionDirections.profile_valid
#print axioms SevenCycle.CollisionDirections.inversion
#print axioms SevenCycle.CollisionDirections.profile_energy
#print axioms SevenCycle.CollisionDirections.count_directions
#print axioms SevenCycle.CollisionDirections.entry_cast
#print axioms SevenCycle.CollisionDirections.outside_nonneg
#print axioms SevenCycle.CollisionDirections.outside_diag
#print axioms SevenCycle.CollisionDirections.outside_far
#print axioms SevenCycle.CollisionDirections.pairs_amp
#print axioms SevenCycle.CollisionDirections.power_nonneg
#print axioms SevenCycle.CollisionDirections.power_origin
#print axioms SevenCycle.CollisionDirections.differences_amp
#print axioms SevenCycle.CollisionDirections.differences_signal
#print axioms SevenCycle.CollisionDirections.differences_diag
#print axioms SevenCycle.CollisionDirections.differences_avoid
#print axioms SevenCycle.CollisionDirections.count_code
#print axioms SevenCycle.CollisionDirections.letter_energy
#print axioms SevenCycle.CollisionDirections.mass_valid
#print axioms SevenCycle.CollisionDirections.mass_energy
#print axioms SevenCycle.CollisionDirections.mass_far
#print axioms SevenCycle.CollisionDirections.count_linear
