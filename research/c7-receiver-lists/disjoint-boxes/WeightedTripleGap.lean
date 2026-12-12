import SeparatorColours

/-! A conditional reduction to a single integer-weighted count on ordinary C₇ codes.
The bound on this count is an explicit hypothesis throughout. -/
namespace SevenCycle.WeightedTripleGap
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open SevenCycleFourier (theta)
open SevenCycle.SeparatorColours (theta_window)

abbrev Word (n : ℕ) := Fin n → Fin 7
abbrev Shift (n : ℕ) := Fin n → Fin 7 × Fin 7
abbrev Code {n : ℕ} (C : Finset (Word n)) :=
  (strongPow (cycleGraph 7) n).IsIndepSet (C : Set (Word n))

def far3 (x : Fin 7) : Prop := x = 3 ∨ x = 4
instance (x : Fin 7) : Decidable (far3 x) := by unfold far3; infer_instance

def w (u v : Fin 7) : ℕ :=
  if far3 u ∨ far3 v ∨ far3 (u-v) then 0
  else if u=0 ∧ v=0 then 18
  else if u≠0 ∧ v≠0 ∧ u≠v then 4
  else if u=2 ∨ u=5 ∨ v=2 ∨ v=5 then 2
  else 11

def score {n} (x y z : Word n) : ℕ :=
  ∏ i, w (x i-y i) (z i-y i)

def total {n} (C : Finset (Word n)) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, score x y z

def move {n} (s : Shift n) (r : Fin 3) (x : Word n) : Word n :=
  fun i => x i + if r=0 then (s i).1 else if r=2 then (s i).2 else 0

def mixed {n} (C : Finset (Word n)) (s : Shift n) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, score (move s 0 x) (move s 1 y) (move s 2 z)

set_option maxRecDepth 4000 in
theorem mass : ∑ t : Fin 7 × Fin 7, w t.1 t.2 = 120 := by
  decide +kernel

set_option maxHeartbeats 900000 in
theorem shifted_mass (x y z : Fin 7) :
    ∑ t : Fin 7 × Fin 7, w (x+t.1-y) (z+t.2-y) = 120 := by
  let e := Equiv.addLeft (x-y,z-y)
  have h := Equiv.sum_comp e (fun a => w a.1 a.2)
  refine Eq.trans ?_ (h.trans mass)
  apply sum_congr rfl
  intro t _
  change w _ _ = w (x-y+t.1) (z-y+t.2)
  exact congrArg₂ w (by abel) (by abel)

theorem word_average {n} (x y z : Word n) :
    ∑ s : Shift n, score (move s 0 x) (move s 1 y) (move s 2 z) = 120^n := by
  let f (i : Fin n) (t : Fin 7 × Fin 7) := w (x i + t.1 - y i) (z i + t.2 - y i)
  have e (s : Shift n) : score (move s 0 x) (move s 1 y) (move s 2 z) =
      ∏ i, f i (s i) := by simp [score,move,f]
  simp_rw [e]
  rw [←Fintype.prod_sum (κ := fun _ : Fin n => Fin 7 × Fin 7) f]
  unfold f
  simp_rw [shifted_mass]
  simp

theorem total_average {n} (C : Finset (Word n)) :
    ∑ s : Shift n, mixed C s = C.card^3*120^n := by
  unfold mixed
  rw [sum_comm]
  have step (x : Word n) :
      (∑ s : Shift n, ∑ y ∈ C, ∑ z ∈ C, score (move s 0 x) (move s 1 y) (move s 2 z)) =
        C.card * (C.card * 120^n) := by
    rw [sum_comm]
    have each (y : Word n) :
        (∑ s : Shift n, ∑ z ∈ C, score (move s 0 x) (move s 1 y) (move s 2 z)) =
        C.card * 120^n := by
      rw [sum_comm]
      simp [word_average]
    simp [each]
  simp_rw [step]
  rw [sum_const, smul_eq_mul]
  ring

def tag (r : Fin 3) : Word 2 :=
  fun i => if (r=1 ∧ i=0) ∨ (r=2 ∧ i=1) then 2 else 0

theorem tag_separation : ∀ r t : Fin 3,
    (∀ i, tag r i=tag t i ∨ (cycleGraph 7).Adj (tag r i) (tag t i)) → r=t := by
  decide +kernel

theorem tag_weight : score (tag 0) (tag 1) (tag 2) = 4 := by
  decide +kernel

def liftWord {n} (s : Shift n) (r : Fin 3) (x : Word n) : Word (n+2) :=
  Fin.append (move s r x) (tag r)

def pack {n} (C : Finset (Word n)) (s : Shift n) : Finset (Word (n+2)) :=
  univ.biUnion fun r => C.image (liftWord s r)

theorem lift_injective {n} (s : Shift n) (r : Fin 3) : Function.Injective (liftWord s r) := by
  intro x y h
  funext i
  have hi := congrFun h (Fin.castAdd 2 i)
  simp only [liftWord, Fin.append_left, move,add_left_inj] at hi
  exact hi

theorem translate_back : ∀ a b t : Fin 7,
    a+t=b+t ∨ (cycleGraph 7).Adj (a+t) (b+t) → a=b ∨ (cycleGraph 7).Adj a b := by
  decide +kernel

theorem pack_code {n} {C : Finset (Word n)} (ind : Code C) (s : Shift n) :
    Code (pack C s) := by
  intro u hu v hv ne adj
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hu
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have eq : r=t := by
    apply tag_separation
    intro i
    simpa only [liftWord,Fin.append_right] using adj.2 (Fin.natAdd n i)
  subst t
  have diff : x ≠ y := fun e => ne (congrArg (liftWord s r) e)
  apply ind hx hy diff
  refine ⟨diff,?_⟩
  intro i
  have hi := adj.2 (Fin.castAdd 2 i)
  simp only [liftWord,Fin.append_left,move] at hi
  exact translate_back _ _ _ hi

theorem lift_score {n} (s : Shift n) (x y z : Word n) :
    score (liftWord s 0 x) (liftWord s 1 y) (liftWord s 2 z) =
      score (move s 0 x) (move s 1 y) (move s 2 z) * 4 := by
  unfold score liftWord
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact congrArg (_ * ·) tag_weight

theorem pack_lower {n} (C : Finset (Word n)) (s : Shift n) :
    4*mixed C s ≤ total (pack C s) := by
  let row (r : Fin 3) := C.image (liftWord s r)
  have sub (r : Fin 3) : row r ⊆ pack C s := by
    intro x hx
    exact mem_biUnion.mpr ⟨r,mem_univ _,hx⟩
  calc
    _ = ∑ x ∈ row 0, ∑ y ∈ row 1, ∑ z ∈ row 2, score x y z := by
      simp only [row, sum_image (lift_injective s _).injOn, lift_score,
        mixed, ←sum_mul]
      ring
    _ ≤ _ := by
      unfold total
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub 0) (by intros; omega))
      apply sum_le_sum
      intro x _
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub 1) (by intros; omega))
      apply sum_le_sum
      intro y _
      exact sum_le_sum_of_subset_of_nonneg (sub 2) (by intros; omega)


/-- The explicit open inequality. No code is assumed balanced. -/
def Target : Prop := ∀ n : ℕ, ∀ C : Finset (Word n), Code C →
    (total C : ℝ) ≤ (8943/100:ℝ)^n

noncomputable def cutoff : ℝ := 33176662/10000000

theorem small_cutoff : 0 < cutoff ∧ cutoff < theta := by
  unfold cutoff
  exact ⟨by norm_num, lt_trans (by norm_num) theta_window.1⟩

theorem exact_comparison : (49:ℝ)*(8943/100) < 120*cutoff^3 := by
  norm_num [cutoff]

/-- Sum over two independent shifts, leaving the middle word unchanged. -/
theorem finite_transfer (h : Target) {n} (C : Finset (Word n)) (ind : Code C) :
    4*((C.card:ℝ)^3*120^n) ≤ 49^n*(8943/100:ℝ)^(n+2) := by
  have cap (s : Shift n) : 4*(mixed C s:ℝ) ≤ (8943/100:ℝ)^(n+2) :=
    le_trans (by exact_mod_cast pack_lower C s) (h _ _ (pack_code ind s))
  have st := sum_le_sum (s:=univ) (fun s _ => cap s)
  have size : Fintype.card (Shift n) = 49^n := by
    simp [Shift]
  rw [← mul_sum, ← Nat.cast_sum, total_average, sum_const, card_univ,
    size, nsmul_eq_mul] at st
  push_cast at st
  exact st

/-- Tensor powers of the original code remove the fixed cost of the two tags. -/
theorem code_bound (h : Target) {n} (C : Finset (Word n)) (ind : Code C) :
    (C.card:ℝ) ≤ cutoff^n := by
  let B : ℝ := 8943/100
  let X := (C.card:ℝ)^3 * 120^n
  let Y := (49*B)^n
  have bp : 0 < B := by norm_num [B]
  have yp : 0 < Y := by unfold Y; positivity
  have every (k : ℕ) : 4*X^k ≤ Y^k*B^2 := by
    obtain ⟨D,hd,sz,_⟩ := OMA.R_itp_shannon_capacity_c7_R2.tensor_code k C ind
    have bound := finite_transfer h D hd
    rw [sz, Nat.cast_pow, Nat.mul_comm k n] at bound
    change 4*(((C.card:ℝ)^k)^3*120^(n*k)) ≤ 49^(n*k)*B^(n*k+2) at bound
    rw [pow_add, ←mul_assoc (49^(n*k)), ←mul_pow, pow_mul, pow_mul,
       ←pow_mul, Nat.mul_comm k 3, pow_mul, ←mul_pow] at bound
    exact bound
  have xy : X ≤ Y := by
    by_contra! bad
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B^2/4) ((one_lt_div yp).mpr bad)
    rw [div_pow X Y k, div_lt_div_iff₀ (by norm_num : (0:ℝ) < 4) (pow_pos yp k)] at hk
    linarith only [every k,hk]
  apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (pow_nonneg small_cutoff.1.le n)
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 120^n)).mp
  refine xy.trans ?_
  calc
    Y ≤ (120*cutoff^3)^n := pow_le_pow_left₀ (by positivity) exact_comparison.le n
    _ = (cutoff^n)^3*120^n := by
      rw [mul_pow, ←pow_mul, Nat.mul_comm 3 n, pow_mul,mul_comm]

/-- The exact upstream balanced factorial-length statement. -/
theorem upstream (h : Target) : OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  refine ⟨cutoff, small_cutoff.1, small_cutoff.2, ?_⟩
  intro J
  exact ⟨J,le_rfl,fun C ind _ => code_bound h C ind⟩

/-- Direct rate comparison using the capacity supremum from the upstream file. -/
theorem capacity_bound (h : Target) : shannonCapacity (cycleGraph 7) ≤ cutoff := by
  unfold shannonCapacity
  apply ciSup_le
  intro k
  obtain ⟨C,hC⟩ := (strongPow (cycleGraph 7) (k+1)).exists_isNIndepSet_indepNum
  have hnum : ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) ≤ cutoff^(k+1) :=
    (show ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) = (C.card:ℝ) by
      exact_mod_cast hC.card_eq.symm).le.trans (code_bound h C hC.isIndepSet)
  rw [one_div, ← Nat.cast_succ]
  exact (Real.rpow_le_rpow (by positivity) hnum (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast small_cutoff.1.le (Nat.succ_ne_zero k))

theorem strict_gap (h : Target) :
    shannonCapacity (cycleGraph 7) < lovaszThetaOddCycle 7 :=
  (capacity_bound h).trans_lt small_cutoff.2

#print axioms SevenCycle.WeightedTripleGap.small_cutoff
#print axioms SevenCycle.WeightedTripleGap.exact_comparison
#print axioms SevenCycle.WeightedTripleGap.finite_transfer
#print axioms SevenCycle.WeightedTripleGap.code_bound
#print axioms SevenCycle.WeightedTripleGap.upstream
#print axioms SevenCycle.WeightedTripleGap.capacity_bound
#print axioms SevenCycle.WeightedTripleGap.strict_gap

#print axioms SevenCycle.WeightedTripleGap.mass
#print axioms SevenCycle.WeightedTripleGap.shifted_mass
#print axioms SevenCycle.WeightedTripleGap.word_average
#print axioms SevenCycle.WeightedTripleGap.total_average
#print axioms SevenCycle.WeightedTripleGap.tag_separation
#print axioms SevenCycle.WeightedTripleGap.tag_weight
#print axioms SevenCycle.WeightedTripleGap.lift_injective
#print axioms SevenCycle.WeightedTripleGap.translate_back
#print axioms SevenCycle.WeightedTripleGap.pack_code
#print axioms SevenCycle.WeightedTripleGap.lift_score
#print axioms SevenCycle.WeightedTripleGap.pack_lower
end SevenCycle.WeightedTripleGap
