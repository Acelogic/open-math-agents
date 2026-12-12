import ReceiverMoment

/-! A fourth-moment obstruction on the three-letter independent alphabet.
The large power is handled by a symbolic product and a partition into layers. -/
namespace SevenCycle.FourthMoment
open Finset SimpleGraph SevenCycleDual SevenCycle.ReceiverMoment
open SevenCycleFourier (theta theta_pos)
noncomputable section

def wt (a : Letter) : ℝ := if a = 2 then 6 else if a = 0 ∨ a = 4 then 5 else 0
def good (a : Letter) : Prop := a = 0 ∨ a = 2 ∨ a = 4
instance (a : Letter) : Decidable (good a) := by unfold good; infer_instance

def words (n : ℕ) := univ.filter fun x : Block n => ∀ i, good (x i)
def twos {n} (x : Block n) := (univ.filter fun i => x i = 2).card
def layer (n j : ℕ) := (words n).filter fun x => twos x = j
def coeff (n j : ℕ) : ℝ := 6^j * 5^(n-j)
def input {n} (x : Block n) := ∏ i, wt (x i)
def out (y : Letter) := ∑ x : Letter, wt x * overlap (y-x)
def output {n} (y : Block n) := ∏ i, out (y i)

theorem layer_code (n j : ℕ) : Code (layer n j) := by
  have sep : ∀ a b : Fin 7, (a=0 ∨ a=2 ∨ a=4) → (b=0 ∨ b=2 ∨ b=4) →
      (cycleGraph 7).Adj a b → False := by decide +kernel
  have gx {x : Block n} (hx : x ∈ layer n j) : ∀ i, good (x i) :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  intro x hx y hy ne adj
  apply ne
  funext i
  exact (adj.2 i).resolve_right (sep _ _ (gx hx i) (gx hy i))

theorem on_layer {n j : ℕ} {x : Block n} (hx : x ∈ layer n j) :
    input x = coeff n j := by
  obtain ⟨hw,rfl⟩ := mem_filter.mp hx
  have hg := (mem_filter.mp hw).2
  have step (i) : wt (x i) = if x i = 2 then 6 else 5 := by
    rcases hg i with h|h|h <;> rw [h] <;> norm_num [wt]
  unfold input coeff twos
  simp_rw [step]
  rw [prod_ite,prod_const,prod_const]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => x i = 2)
  simp only [card_univ,Fintype.card_fin] at h
  omega

theorem outside {n} {x : Block n} (hx : x ∉ words n) : input x = 0 := by
  rw [words,mem_filter] at hx
  simp only [mem_univ,true_and,good] at hx
  push Not at hx
  obtain ⟨i,h0,h2,h4⟩ := hx
  exact prod_eq_zero (mem_univ i) (by simp [wt,h0,h2,h4])

theorem split_sum (n : ℕ) (f : Block n → ℝ) (hf : ∀ x ∉ words n, f x = 0) :
    ∑ x, f x = ∑ j ∈ range (n+1), ∑ x ∈ layer n j, f x := by
  have ht : ∀ x ∈ words n, twos x ∈ range (n+1) := by
    intro x _
    apply mem_range.mpr
    unfold twos
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))
  rw [← sum_subset (subset_univ (words n)) (fun x _ hx => hf x hx)]
  exact (sum_fiberwise_of_maps_to ht f).symm

theorem out_split {n} (y : Block n) :
    output y = ∑ j ∈ range (n+1), coeff n j * load (layer n j) y := by
  have h : output y = ∑ x, input x * K (y-x) := by
    unfold output out
    rw [Fintype.prod_sum (κ := fun _ : Fin n => Letter) (fun i x => wt x * overlap (y i-x))]
    exact sum_congr rfl fun x _ => prod_mul_distrib
  rw [h,split_sum n _ (fun x hx => by rw [outside hx,zero_mul])]
  apply sum_congr rfl
  intro j _
  rw [load,mul_sum]
  exact sum_congr rfl fun x hx => by rw [on_layer hx]

theorem tensor (n : ℕ) (f : Letter → ℝ) :
    ∑ x : Block n, (∏ i, f (x i))^4 = (∑ a, f a^4)^n := by
  simp_rw [←prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter) (fun _ a => f a^4)]
  simp

theorem in_split (n : ℕ) :
    (∑ a, wt a^4)^n = ∑ j ∈ range (n+1), coeff n j^4 * (layer n j).card := by
  rw [←tensor]
  change ∑ x : Block n, input x ^ 4 = _
  rw [split_sum n _ (fun x hx => by simp [outside hx])]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (g := fun _ => coeff n j ^ 4) (fun x hx => by rw [on_layer hx])]
  simp [mul_comm]

theorem fourth_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, f i ^ 4 := by
  have cs (g : ℕ → ℝ) : (∑ i ∈ s, g i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, g i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) g
  calc
    _ = ((∑ i ∈ s, f i)^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, f i ^ 2)^2 := pow_le_pow_left₀ (sq_nonneg _) (cs f) _
    _ = (s.card:ℝ)^2 * (∑ i ∈ s, f i ^ 2)^2 := mul_pow _ _ _
    _ ≤ (s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i ∈ s, (f i ^ 2)^2) :=
      mul_le_mul_of_nonneg_left (cs (fun i => f i^2)) (sq_nonneg _)
    _ = _ := by simp_rw [←pow_mul]; norm_num; ring

theorem layer_bound (n : ℕ) (h : ∀ j ∈ range (n+1),
    ∑ y, load (layer n j) y ^ 4 ≤ kappa^n * (layer n j).card) :
    (∑ a, out a^4)^n ≤ ((n:ℝ)+1)^3 * (kappa * ∑ a, wt a^4)^n := by
  rw [←tensor, mul_pow, in_split]
  calc
    _ ≤ ∑ y : Block n, ((n:ℝ)+1)^3 *
          ∑ j ∈ range (n+1), (coeff n j * load (layer n j) y)^4 := by
      apply sum_le_sum
      intro y _
      change output y ^ 4 ≤ _
      rw [out_split]
      simpa using fourth_sum (range (n+1)) (fun j => coeff n j * load (layer n j) y)
    _ = ((n:ℝ)+1)^3 * ∑ j ∈ range (n+1), coeff n j^4 *
          ∑ y, load (layer n j) y ^ 4 := by
      rw [←mul_sum,sum_comm]
      simp_rw [mul_pow, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun j hj => by
        rw [mul_left_comm (kappa^n)]
        exact mul_le_mul_of_nonneg_left (h j hj) (by positivity)

theorem seven (f : Letter → ℝ) : ∑ a, f a =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (univ : Finset Letter) = {0,1,2,3,4,5,6} by decide +kernel]
  simp (config := {decide := true}) [add_assoc]

theorem scalar_in : ∑ a, wt a^4 = 2546 := by
  rw [seven]
  simp (config := {decide := true}) [wt]
  norm_num

theorem scalar_out : ∑ a, out a^4 = 2546 + 30532 * (1/(2*c))^4 := by
  have point (y : Letter) : out y =
      5 * overlap (y-0) + 6 * overlap (y-2) + 5 * overlap (y-4) := by
    unfold out
    rw [seven]
    simp (config := {decide := true}) [wt]
  rw [seven]
  simp (config := {decide := true}) [point, overlap]
  ring

theorem gain : 1012/1000 * (kappa * ∑ a, wt a^4) < ∑ a, out a^4 := by
  rw [scalar_in, scalar_out]
  obtain ⟨h1,h2⟩ := SevenCycleRobust.theta_decimal_window
  have ku : kappa ≤ 211/100 := by
    nlinarith only [scale,mul_le_mul_of_nonneg_right h1.le kappa_pos.le]
  have kl : 21098/10000 ≤ kappa := by
    nlinarith only [scale,mul_le_mul_of_nonneg_right h2.le kappa_pos.le]
  have b : (5549:ℝ)/10000 ≤ 1/(2*c) := by
    have same : kappa = 1 + 2 * (1/(2*c)) := by
      unfold kappa
      field_simp [c_pos.ne']
    linarith
  linarith only [ku,pow_le_pow_left₀ (by norm_num) b 4]

theorem layer_violation (n : ℕ) (power : ((n:ℝ)+1)^3 < (1012/1000:ℝ)^n) :
    ∃ j ∈ range (n+1), kappa^n * (layer n j).card < ∑ y, load (layer n j) y ^ 4 := by
  by_contra! all
  have pos : 0 < kappa * ∑ a, wt a^4 := by
    rw [scalar_in]
    exact mul_pos kappa_pos (by norm_num)
  have bad := layer_bound n all
  have h := mul_lt_mul_of_pos_right power (pow_pos pos n)
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) pos.le) gain.le n
  rw [mul_pow] at hh
  exact (not_lt_of_ge bad) (h.trans_le hh)

theorem large_power : ((2048:ℝ)+1)^3 < (1012/1000:ℝ)^2048 := by
  have h : (9/2:ℝ) < (1012/1000:ℝ)^128 := by norm_num
  have h' := pow_le_pow_left₀ (by norm_num) h.le 16
  rw [←pow_mul] at h'
  exact lt_of_lt_of_le (by norm_num : ((2048:ℝ)+1)^3 < (9/2:ℝ)^16) h'

/-- A genuine, unweighted independent set violates the proposed fourth-moment bound. -/
theorem counterexample :
    ∃ C : Finset (Block 2048), Code C ∧ kappa^2048 * C.card < ∑ y, load C y ^ 4 := by
  obtain ⟨j,_,hj⟩ := layer_violation 2048 (by simpa using large_power)
  exact ⟨layer 2048 j, layer_code 2048 j, hj⟩

end
end SevenCycle.FourthMoment

#print axioms SevenCycle.FourthMoment.layer_code
#print axioms SevenCycle.FourthMoment.on_layer
#print axioms SevenCycle.FourthMoment.outside
#print axioms SevenCycle.FourthMoment.split_sum
#print axioms SevenCycle.FourthMoment.out_split
#print axioms SevenCycle.FourthMoment.tensor
#print axioms SevenCycle.FourthMoment.in_split
#print axioms SevenCycle.FourthMoment.fourth_sum
#print axioms SevenCycle.FourthMoment.layer_bound
#print axioms SevenCycle.FourthMoment.seven
#print axioms SevenCycle.FourthMoment.scalar_in
#print axioms SevenCycle.FourthMoment.scalar_out
#print axioms SevenCycle.FourthMoment.gain
#print axioms SevenCycle.FourthMoment.layer_violation
#print axioms SevenCycle.FourthMoment.large_power
#print axioms SevenCycle.FourthMoment.counterexample
