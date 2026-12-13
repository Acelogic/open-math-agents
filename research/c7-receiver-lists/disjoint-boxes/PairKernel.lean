import PairSeed

/-!
Inspect a random coordinate. If it is zero, inspect another coordinate,
without replacement. At the first nonzero coordinate, use the one-letter
kernel times the average value of the remaining letters.
-/
namespace SevenCycle.PairKernel
open Finset SevenCycle.PairSeed
noncomputable section

variable {I : Type} [DecidableEq I]
abbrev Vec (I : Type) := I → Letter

def K : ℕ → Finset I → Vec I → ℝ
  | 0, _, _ => 1
  | n+1, A, x => (∑ i ∈ A, if x i = 0 then K n (A.erase i) x
        else D (x i) * u^n) / (n+1:ℝ)

theorem value_at_zero (n : ℕ) (A : Finset I) (hA : A.card = n)
    (x : Vec I) (hx : ∀ i ∈ A, x i = 0) : K n A x = 1 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [K,div_eq_iff (by positivity), one_mul]
    calc
      _ = ∑ _i ∈ A, (1:ℝ) := by
        apply sum_congr rfl
        intro i hi
        rw [if_pos (hx i hi)]
        exact ih _ (by rw [card_erase_of_mem hi,hA]; rfl)
          (fun j hj => hx j (mem_erase.mp hj).2)
      _ = _ := by simp [hA]

theorem vanishes (n : ℕ) (A : Finset I) (hA : A.card = n)
    (x : Vec I) (hx : ∀ i ∈ A, x i = 0 ∨ x i = 1 ∨ x i = -1)
    (hne : ∃ i ∈ A, x i ≠ 0) : K n A x = 0 := by
  induction n generalizing A with
  | zero => simp [card_eq_zero.mp hA] at hne
  | succ n ih =>
    rw [K]
    suffices h : ∀ i ∈ A, (if x i = 0 then K n (A.erase i) x
        else D (x i) * u^n) = 0 by rw [sum_eq_zero h,zero_div]
    intro i hi
    rcases hx i hi with t|t|t
    · rw [if_pos t]
      obtain ⟨j,hj,hne⟩ := hne
      exact ih _ (by rw [card_erase_of_mem hi,hA]; rfl)
        (fun j hj => hx j (mem_erase.mp hj).2)
        ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,hne⟩
    · simp [t,D_one,show (1:Letter) ≠ 0 by decide]
    · simp [t,D_neg_one,show (1:Letter) ≠ 0 by decide]

theorem depends (n : ℕ) (A : Finset I) (x y : Vec I)
    (h : ∀ i ∈ A, x i = y i) : K n A x = K n A y := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [K,K]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [h i hi,ih (A.erase i) (fun j hj => h j (mem_erase.mp hj).2)]

theorem symmetric (n : ℕ) (A : Finset I) (x : Vec I) : K n A (-x) = K n A x := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [K, Pi.neg_apply,neg_eq_zero,D_symm,ih]

theorem nonneg (n : ℕ) (A : Finset I) (x : Vec I) : 0 ≤ K n A x := by
  induction n generalizing A with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [K]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    split
    · exact ih _
    · exact mul_nonneg (D_nonneg _) (pow_nonneg u_pos.le _)

theorem gate {W : Type} {L : W → W → ℝ} (hL : Pos L) (c : W → Letter) :
    Pos (fun x y => if c x = c y then L x y else 0) := by
  intro V _ z f
  have e (i j : V) :
      f i * f j * (if c (z i) = c (z j) then L (z i) (z j) else 0) =
      ∑ v : Letter, (if v = c (z i) then f i else 0) *
        (if v = c (z j) then f j else 0) * L (z i) (z j) := by
    rw [sum_eq_single (c (z i))]
    · split <;> simp_all
    · intro v _ h
      simp [h]
    · simp
  simp_rw [e]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg (fun v _ => hL V z (fun i => if v = c (z i) then f i else 0))

theorem decomposition (n : ℕ) (A : Finset I) (hA : A.card = n+1)
    (x y : Vec I) :
    K (n+1) A (x-y) - u^(n+1) =
    (∑ i ∈ A, ((if x i = y i then K n (A.erase i) (x-y) - u^n else 0)
      + u^n * (D (x i - y i) - u))) / (n+1:ℝ) := by
  rw [K,div_sub' (by positivity)]
  have h : (n+1:ℝ)*u^(n+1) = ∑ _i ∈ A, u^(n+1) := by simp [hA]
  rw [h, ←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Pi.sub_apply]
  by_cases t : x i = y i
  · rw [if_pos t,t,sub_self,if_pos rfl,D_zero]; ring
  · rw [if_neg t,if_neg (sub_ne_zero.mpr t)]; ring

theorem centered (n : ℕ) (A : Finset I) (hA : A.card = n) :
    Pos (fun x y => K n A (x-y) - u^n) := by
  induction n generalizing A with
  | zero =>
    intro V _ z f
    simp [K]
  | succ n ih =>
    intro V _ z f
    simp_rw [decomposition n A hA,mul_div_assoc',←sum_div,mul_sum]
    apply div_nonneg _ (by positivity)
    conv_rhs =>
      arg 2
      ext x
      rw [sum_comm]
    rw [sum_comm]
    apply sum_nonneg
    intro i hi
    simp only [mul_add,sum_add_distrib]
    apply add_nonneg
    · exact gate (ih (A.erase i) (by rw [card_erase_of_mem hi,hA]; rfl))
        (fun x => x i) V z f
    · have h := mul_nonneg (pow_nonneg u_pos.le n) (D_pos V (fun x => z x i) f)
      simp only [mul_sum] at h
      simpa only [mul_left_comm] using h

end

end SevenCycle.PairKernel

#print axioms SevenCycle.PairKernel.value_at_zero
#print axioms SevenCycle.PairKernel.vanishes
#print axioms SevenCycle.PairKernel.depends
#print axioms SevenCycle.PairKernel.symmetric
#print axioms SevenCycle.PairKernel.nonneg
#print axioms SevenCycle.PairKernel.gate
#print axioms SevenCycle.PairKernel.decomposition
#print axioms SevenCycle.PairKernel.centered
