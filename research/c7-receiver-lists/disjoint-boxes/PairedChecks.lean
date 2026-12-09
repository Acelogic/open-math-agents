import SeparatorColours

namespace SevenCycle.PairedChecks
open Finset SevenCycle.ReceiverLists SevenCycle.SeparatorColours
open SevenCycleFourier (theta theta_pos)
open scoped BigOperators

/-- The removed checks are assigned to q groups. A single L-label map for each
group separates all edges allocated to any removed check in that group. -/
theorem grouped_colour_bound {d m q L : ℕ} {C : Finset (Word d)} {F : Word d → Word m}
    {E : Fin m → Word d → Word d → Prop} (alloc : Allocation C F E)
    (S : Finset (Fin m)) (group : ↥S → Fin q) (label : Fin q → Word d → Fin L)
    (U : Finset (Word d)) (sub : U ⊆ C)
    (proper : ∀ j : ↥S, ∀ x ∈ U, ∀ y ∈ U, E j.val x y →
      label (group j) x ≠ label (group j) y) :
    (U.card : ℝ) ≤ (L:ℝ)^q * theta^(d+(m-S.card)) := by
  classical
  let J := univ \ S
  let key (x : Word d) (j : Fin q) := label j x
  let fiber (b : Fin q → Fin L) := U.filter fun x => key x = b
  have each (b : Fin q → Fin L) : ((fiber b).card:ℝ) ≤ theta^(d+J.card) := by
    apply projected_class F J
    intro x hx y hy ne close
    obtain ⟨hxU,hxKey⟩ := mem_filter.mp hx
    obtain ⟨hyU,hyKey⟩ := mem_filter.mp hy
    obtain ⟨j,edge⟩ := alloc.1 _ (sub hxU) _ (sub hyU) ne close.1
    by_cases hj : j ∈ S
    · exact proper ⟨j,hj⟩ _ hxU _ hyU edge (congrFun (hxKey.trans hyKey.symm) (group ⟨j,hj⟩))
    · exact alloc.2 j x y edge (close.2 j (mem_sdiff.mpr ⟨mem_univ _,hj⟩))
  have n := card_eq_sum_card_fiberwise (s:=U) (t:=univ) (f:=key) (fun x _ => mem_univ _)
  have cast : (U.card:ℝ) = ∑ b : Fin q → Fin L, ((fiber b).card:ℝ) := by exact_mod_cast n
  rw [cast]
  calc _ ≤ ∑ _b : Fin q → Fin L, theta^(d+J.card) := sum_le_sum (fun b _ => each b)
       _ = _ := by simp [J,card_sdiff_of_subset (subset_univ S)]

private theorem comparison : (11:ℝ)^21*theta^302 < 7^212 := by
  have htheta := theta_pos
  have h := pow_le_pow_left₀ htheta.le theta_window.2.le 302
  calc _ ≤ (11:ℝ)^21*(33176673/10000000:ℝ)^302 := by gcongr
       _ < _ := by
         rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
         exact_mod_cast (show 11^21*33176673^302 < 7^212*10000000^302 by decide +kernel)

/-- At the submitted dimensions, fewer than 21 pairs per four units can share
an eleven-colour description, even if the pairs and labels depend on the code. -/
theorem pair_budget {t q r : ℕ} (ht : 0<t) (length : 2*q+r=86*t)
    (size : (7:ℝ)^(53*t) ≤ 11^q*theta^r) : 4*q < 21*t := by
  have htheta := theta_pos
  have hsize := Real.log_le_log (by positivity) size
  have hedge := Real.log_lt_log (by positivity : (0:ℝ)<11^21*theta^302) comparison
  rw [Real.log_mul (by positivity) (by positivity)] at hsize hedge
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hsize hedge
  have hlength : 2*(q:ℝ)+r=86*t := by exact_mod_cast length
  have cap : (q:ℝ)*(2*Real.log theta-Real.log 11) ≤ t*(86*Real.log theta-53*Real.log 7) := by
    nlinarith only [hsize,congrArg (fun a : ℝ => a*Real.log theta) hlength]
  have margin : 4*(86*Real.log theta-53*Real.log 7) < 21*(2*Real.log theta-Real.log 11) := by
    linarith only [hedge]
  have eleven : (11:ℝ)<theta^2 := by
    have p := theta_window.1
    nlinarith only [p,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3317667/1000000) p]
  have gain : 0 < 2*Real.log theta-Real.log 11 := by
    have h := Real.log_lt_log (by norm_num) eleven
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  by_contra! bad
  have hb : 21*(t:ℝ) ≤ 4*q := by exact_mod_cast bad
  nlinarith only [cap,mul_lt_mul_of_pos_left margin (by exact_mod_cast ht : (0:ℝ)<t),
    mul_le_mul_of_nonneg_right hb gain.le]

theorem full_pair_budget {t q : ℕ} (ht : 0<t) (F : Word (53*t) → Word (33*t))
    (E : Fin (33*t) → Word (53*t) → Word (53*t) → Prop) (alloc : Allocation univ F E)
    (S : Finset (Fin (33*t))) (size : S.card=2*q) (group : ↥S → Fin q)
    (label : Fin q → Word (53*t) → Fin 11)
    (proper : ∀ j : ↥S, ∀ x y, E j.val x y → label (group j) x ≠ label (group j) y) :
    4*q < 21*t := by
  classical
  have bound := grouped_colour_bound alloc S group label univ (Subset.rfl)
    (fun j x _ y _ h => proper j x y h)
  have count : S.card ≤ 33*t := by simpa using card_le_card (subset_univ S)
  apply pair_budget (q:=q) (r:=53*t+(33*t-S.card)) ht (by omega)
  simpa [Word] using bound

/-- Tensorize local real Gram features. A pair of distinct messages needs
one orthogonal block. The constant feature in every block is normalized to one. -/
theorem mixed_gram_bound {X I : Type*} [Fintype X] [Nonempty X] [Fintype I]
    (K : I → Type*) [∀ i, Fintype (K i)] (origin : ∀ i, K i)
    (u : ∀ i, K i → X → ℝ) (cost : I → ℝ)
    (handle : ∀ i x, u i (origin i) x = 1)
    (diagonal : ∀ i x, ∑ s, u i s x * u i s x = cost i)
    (separated : ∀ x y : X, x ≠ y → ∃ i, ∑ s, u i s x * u i s y = 0) :
    (Fintype.card X : ℝ) ≤ ∏ i, cost i := by
  classical
  let V (g : ∀ i, K i) (x : X) := ∏ i, u i (g i) x
  have gram (x y : X) : (∑ g, V g x * V g y) =
      if x = y then ∏ i, cost i else 0 := by
    have factor : (∏ i, ∑ s, u i s x * u i s y) = ∑ g, V g x * V g y := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => prod_mul_distrib
    rw [←factor]
    split
    next eq => subst y; simp_rw [diagonal]
    next ne =>
      obtain ⟨i,h⟩ := separated x y ne
      exact prod_eq_zero (mem_univ i) h
  have energy : (∑ g, (∑ x, V g x)^2) = (Fintype.card X:ℝ)*(∏ i, cost i) := by
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    have swap (x : X) : (∑ g, ∑ y, V g x * V g y) = ∑ y, ∑ g, V g x * V g y := sum_comm
    simp_rw [swap, gram]
    simp
  have lower := single_le_sum (s:=univ) (f:=fun g : ∀ i, K i => (∑ x, V g x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ origin)
  have one (x : X) : V origin x=1 := by simp [V,handle]
  simp_rw [one] at lower
  rw [energy] at lower
  have pos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, pow_two] at lower
  exact (mul_le_mul_iff_right₀ pos).mp lower

/-- The exact direction catalogue gives a local cost below 10.579 when at
most eleven of the twenty signed distinctions are allocated to a block. -/
theorem direction_budget {t q r : ℕ} (ht : 0<t) (length : 2*q+r=86*t)
    (size : (7:ℝ)^(53*t) ≤ (10579/1000:ℝ)^q*theta^r) : 12*q < t := by
  have htheta := theta_pos
  have comp : (10579/1000:ℝ)*theta^1030 < 7^636 := by
    calc _ ≤ (10579/1000:ℝ)*(33176673/10000000:ℝ)^1030 := by gcongr; exact theta_window.2.le
         _ < _ := by
           rw [div_pow,div_mul_div_comm,div_lt_iff₀ (by positivity)]
           exact_mod_cast (show 10579*33176673^1030 < 7^636*(1000*10000000^1030) by decide +kernel)
  have hsize := Real.log_le_log (by positivity) size
  have hedge := Real.log_lt_log (by positivity : (0:ℝ)<(10579/1000:ℝ)*theta^1030) comp
  rw [Real.log_mul (by positivity) (by positivity)] at hsize hedge
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hsize hedge
  have hlength : 2*(q:ℝ)+r=86*t := by exact_mod_cast length
  have cap : (q:ℝ)*(2*Real.log theta-Real.log (10579/1000)) ≤ t*(86*Real.log theta-53*Real.log 7) := by
    nlinarith only [hsize,congrArg (fun a : ℝ => a*Real.log theta) hlength]
  have margin : 12*(86*Real.log theta-53*Real.log 7) < 2*Real.log theta-Real.log (10579/1000) := by
    linarith only [hedge]
  have hcost : (10579/1000:ℝ) < theta^2 := by
    have p := theta_window.1
    nlinarith only [p,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3317667/1000000) p]
  have gain : 0 < 2*Real.log theta-Real.log (10579/1000) := by
    have h := Real.log_lt_log (by norm_num) hcost
    rw [Real.log_pow] at h
    norm_num at h ⊢
    linarith
  by_contra! bad
  have hb : (t:ℝ) ≤ 12*q := by exact_mod_cast bad
  nlinarith only [cap,mul_lt_mul_of_pos_left margin (by exact_mod_cast ht : (0:ℝ)<t),
    mul_le_mul_of_nonneg_right hb gain.le]

#print axioms grouped_colour_bound
#print axioms mixed_gram_bound
#print axioms direction_budget
#print axioms pair_budget
#print axioms full_pair_budget
end SevenCycle.PairedChecks
