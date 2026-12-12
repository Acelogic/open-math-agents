import ErasureOrthogonal

/-! A cubic moment bound for the Lovász noise kernel on arbitrary seven-cycle codes. -/
namespace SevenCycle.ReceiverMoment
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 SevenCycleDual
open SevenCycleFourier (theta theta_pos)
open scoped ComplexConjugate
noncomputable section

abbrev Code {n} (C : Finset (Block n)) :=
  (strongPow (cycleGraph 7) n).IsIndepSet (C : Set (Block n))

/-- The three physical letter weights of the Lovász kernel. -/
def overlap (d : Letter) : ℝ :=
  if d=0 then 1 else if d=1 ∨ d= -1 then 1/(2*c) else 0

theorem kernel_formula (d : Letter) : kernel d = (theta*overlap d : ℝ) := by
  by_cases hz : d=0
  · subst d
    simp [kernel_zero,overlap]
  by_cases he : d=1 ∨ d= -1
  · have hk : (2*(1+(c:ℂ)))*kernel d=7 := by
      rcases he with rfl | rfl
      · simpa [show (1:Letter)+1≠0 by decide,show (1:Letter)≠0 by decide] using kernel_eval 1
      · simpa [show (-1:Letter)-1≠0 by decide,show (1:Letter)≠0 by decide] using kernel_eval (-1)
    rw [overlap,if_neg hz,if_pos he]
    change kernel d = ((7*c/(1+c)*(1/(2*c)) : ℝ):ℂ)
    have hc : (c:ℂ)≠0 := by exact_mod_cast c_pos.ne'
    have hplus : (1+(c:ℂ))≠0 := by exact_mod_cast (show 1+c≠0 by linarith only [c_pos])
    rw [(eq_div_iff (by simp [hplus] : (2:ℂ)*(1+c)≠0)).mpr (show kernel d*(2*(1+c))=7 by rwa [mul_comm])]
    push_cast
    field_simp
  · rw [kernel_far d hz (fun e => he (.inl e)) (fun e => he (.inr e))]
    simp [overlap,hz,he]

def K {n} (x : Block n) : ℝ := ∏ i, overlap (x i)
def load {n} (C : Finset (Block n)) (y : Block n) : ℝ := ∑ x ∈ C, K (y-x)
def kappa := 1+1/c

theorem K_nonneg {n} (x : Block n) : 0 ≤ K x := by
  apply prod_nonneg
  intro i _
  have hc := c_pos
  unfold overlap
  split_ifs <;> positivity

theorem K_mass (n : ℕ) : ∑ x : Block n, K x = kappa^n := by
  have letter : ∑ x : Letter, overlap x = kappa := by
    have one (x : Letter) : overlap x =
        (if x=0 then 1 else 0) + (if x=1 then 1/(2*c) else 0) +
          (if x= -1 then 1/(2*c) else 0) := by
      unfold overlap
      by_cases hx : x=0
      · subst x; simp [show (0:Letter)≠1 by decide,show (0:Letter)≠ -1 by decide]
      by_cases h : x=1
      · subst x; simp [hx,show (1:Letter)≠ -1 by decide]
      simp [hx,h]
    simp_rw [one,sum_add_distrib]
    simp [kappa]
    ring
  unfold K
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter) (fun _ x => overlap x)]
  simp [letter]

theorem delta {n} {C : Finset (Block n)} (ind : Code C)
    {x y : Block n} (hx : x ∈ C) (hy : y ∈ C) :
    K (x-y) = if x=y then 1 else 0 := by
  split
  next eq => subst y; simp [K,overlap]
  next ne =>
    have far : ∃ i, x i-y i≠0 ∧ x i-y i≠1 ∧ x i-y i≠ -1 := by
      by_contra! hall
      apply ind hx hy ne
      refine ⟨ne,?_⟩
      have bridge : ∀ a b : Fin 7,(a-b=0 ∨ a-b=1 ∨ a-b= -1) →
          a=b ∨ (cycleGraph 7).Adj a b := by decide +kernel
      intro i
      apply bridge
      by_cases z : x i-y i=0
      · exact Or.inl z
      by_cases o : x i-y i=1
      · exact Or.inr (Or.inl o)
      exact Or.inr (Or.inr (hall i z o))
    obtain ⟨i,z,p,m⟩ := far
    exact prod_eq_zero (mem_univ i) (by simp [overlap,z,p,m])

abbrev FieldVec (n : ℕ) := Block n → ℂ
def B {n} (f g : FieldVec n) : ℝ :=
  (∑ s, mass s * (f s * conj (g s)).re) / theta^n
def v {n} (x : Block n) : FieldVec n := fun s => tone s x

theorem B_pos {n} (f : FieldVec n) : 0 ≤ B f f := by
  apply div_nonneg _ (pow_nonneg theta_pos.le _)
  apply sum_nonneg
  intro s _
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact mul_nonneg (mass_nonneg _) (Complex.normSq_nonneg _)

theorem B_symm {n} (f g : FieldVec n) : B f g = B g f := by
  unfold B
  congr 1
  apply sum_congr rfl
  intro s _
  simp [Complex.mul_re,mul_comm]

theorem B_sub {n} (f g h : FieldVec n) : B (f-g) h = B f h - B g h := by
  simp [B,sub_mul,mul_sub,sum_sub_distrib,sub_div]

theorem B_sum {n} {α : Type} (C : Finset α) (f : α → FieldVec n) (g : FieldVec n) :
    B (∑ x ∈ C, f x) g = ∑ x ∈ C, B (f x) g := by
  simp only [B, Finset.sum_apply,sum_mul,Complex.re_sum,mul_sum,←sum_div]
  rw [sum_comm]

theorem B_smul {n} (r : ℝ) (f g : FieldVec n) : B (r • f) g = r * B f g := by
  simp only [B,Pi.smul_apply,Complex.real_smul,mul_assoc,Complex.re_ofReal_mul,
    ←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  ring

theorem gram {n} (x y : Block n) : B (v x) (v y) = K (x-y) := by
  have h := SevenCycleDual.expand x y
  simp_rw [kernel_formula] at h
  rw [←Complex.ofReal_prod, prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul] at hr
  unfold B v
  rw [←hr, mul_div_cancel_left₀ _ (pow_pos theta_pos _).ne']
  rfl

theorem bessel {n} {C : Finset (Block n)} (ind : Code C) (t : Block n) (f : FieldVec n) :
    ∑ x ∈ C, (B (v (x+t)) f)^2 ≤ B f f := by
  let r := fun x => B (v (x+t)) f
  let p := ∑ x ∈ C, r x • v (x+t)
  have reproduces (x) (hx : x ∈ C) : B (v (x+t)) p = r x := by
    rw [B_symm]
    unfold p
    rw [B_sum]
    apply Eq.trans (b := ∑ y ∈ C, if y=x then r x else 0)
    · apply sum_congr rfl
      intro y hy
      rw [B_smul,gram,add_sub_add_right_eq_sub,delta ind hy hx]
      split <;> simp_all only [mul_one,mul_zero]
    · simp [hx]
  have equal : B p p = B p f := by
    calc
      B p p = ∑ x ∈ C, r x * B (v (x+t)) p := by
        conv => lhs; arg 1; unfold p
        rw [B_sum]; simp_rw [B_smul]
      _ = ∑ x ∈ C, r x * B (v (x+t)) f :=
        sum_congr rfl fun x hx => congrArg (r x * ·) (reproduces x hx)
      _ = B p f := by unfold p; rw [B_sum]; simp_rw [B_smul]
  have hn := B_pos (f-p)
  rw [B_sub,B_symm f (f-p),B_sub,B_symm p (f-p),B_sub,equal,B_symm f p] at hn
  have hp : B p f ≤ B f f := by linarith
  unfold p at hp
  rw [B_sum] at hp
  simpa only [B_smul,r,pow_two] using hp

theorem shifted {n} {C D : Finset (Block n)} (ic : Code C) (id : Code D) (t : Block n) :
    ∑ x ∈ D, load C (x+t)^2 ≤ (C.card : ℝ) := by
  let f := ∑ x ∈ C, v x
  have hf (y : Block n) : B (v y) f = load C y := by
    rw [B_symm]
    unfold f load
    rw [B_sum]
    exact sum_congr rfl fun x _ => (B_symm _ _).trans (gram _ _)
  have norm : B f f = (C.card : ℝ) := by
    conv => lhs; arg 1; unfold f
    rw [B_sum]
    have one (x) (hx : x ∈ C) : B (v x) f = 1 := by
      rw [hf,load]
      exact (sum_congr rfl fun y hy => delta ic hx hy).trans (by simp [hx])
    rw [sum_congr rfl one]
    simp
  simpa only [hf,norm] using bessel id t f

theorem mixed {n} {C D : Finset (Block n)} (ic : Code C) (id : Code D) :
    ∑ y, load D y * load C y ^ 2 ≤ kappa^n * C.card := by
  have changeVar (x : Block n) :
      ∑ y, K (y-x) * load C y^2 = ∑ t, K t * load C (x+t)^2 := by
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun y => K (y-x) * load C y^2)
    simpa [add_comm x] using h.symm
  calc
    _ = ∑ x ∈ D, ∑ y, K (y-x) * load C y^2 := by
      simp only [load,sum_mul]
      rw [sum_comm]
    _ = ∑ t, K t * ∑ x ∈ D, load C (x+t)^2 := by
      simp_rw [changeVar]
      rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ t : Block n, K t * (C.card:ℝ) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (shifted ic id t) (K_nonneg _)
    _ = _ := by rw [←sum_mul,K_mass]

theorem cubic {n} {C : Finset (Block n)} (ic : Code C) :
    ∑ y, load C y ^ 3 ≤ kappa^n * C.card := by
  simpa only [pow_succ' _ 2] using mixed ic ic

theorem kappa_pos : 0 < kappa := by
  have hc := c_pos
  unfold kappa
  positivity

theorem scale : theta*kappa=7 := by
  change 7*c/(1+c)*(1+1/c)=7
  have hp : 1+c≠0 := by linarith only [c_pos]
  field_simp [hp,c_pos.ne']
  ring

theorem load_sum {n} (C : Finset (Block n)) :
    ∑ y, load C y = kappa^n * C.card := by
  have h (x : Block n) : ∑ y, K (y-x) = kappa^n := by
    exact (Equiv.sum_comp (Equiv.subRight x) K).trans (K_mass n)
  unfold load
  rw [sum_comm]
  simp [h,mul_comm]

/-- A tangent to the cubic converts any improvement into a count bound. -/
theorem count_of_cubic {n} (C : Finset (Block n)) {r : ℝ} (hr : 0 < r)
    (h : ∑ y, load C y ^ 3 ≤ (r^n)^2 * (kappa^n * C.card)) :
    (C.card:ℝ) ≤ (r*theta)^n := by
  let b := r^n
  have hb : 0 < b := pow_pos hr _
  have tangent (y : Block n) : 3*b^2*load C y - 2*b^3 ≤ load C y^3 := by
    have hy : 0 ≤ load C y := sum_nonneg fun _ _ => K_nonneg _
    have hsq := mul_nonneg (sq_nonneg (load C y-b)) (show 0 ≤ load C y+2*b by positivity)
    linarith only [hsq]
  have t := (sum_le_sum (s:=univ) fun y _ => tangent y).trans h
  have size : Fintype.card (Block n) = 7^n := by simp [Block,Letter]
  rw [sum_sub_distrib,←mul_sum,load_sum,sum_const,card_univ,size,nsmul_eq_mul] at t
  push_cast at t
  change 3*b^2*(kappa^n*C.card)-7^n*(2*b^3) ≤ b^2*(kappa^n*C.card) at t
  apply (mul_le_mul_iff_right₀ (pow_pos kappa_pos n)).mp
  have eq : kappa^n*(r*theta)^n = 7^n*b := by
    rw [←mul_pow,show kappa*(r*theta)=7*r by rw [←scale]; ring,mul_pow]
  rw [eq]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hb)).mp
  linarith only [t]

/-- The unproved uniform exponential saving on normalized cubic moments. -/
def CubicGap : Prop :=
  ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ n : ℕ, ∀ C : Finset (Block n), Code C →
    ∑ y, load C y ^ 3 ≤ (r^n)^2 * (kappa^n * C.card)

theorem upstream (h : CubicGap) : OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  obtain ⟨r,hr,hr',bound⟩ := h
  refine ⟨r*theta,mul_pos hr theta_pos,?_,?_⟩
  · change r*theta < theta
    simpa using mul_lt_mul_of_pos_right hr' theta_pos
  · exact fun J => ⟨J,le_rfl,fun C ic _ => count_of_cubic C hr (bound _ C ic)⟩

theorem strict_gap (h : CubicGap) :
    shannonCapacity (cycleGraph 7) < lovaszThetaOddCycle 7 := by
  obtain ⟨r,hr,hr',bound⟩ := h
  apply lt_of_le_of_lt (b:=r*theta)
  · unfold shannonCapacity
    apply ciSup_le
    intro k
    obtain ⟨C,hC⟩ := (strongPow (cycleGraph 7) (k+1)).exists_isNIndepSet_indepNum
    have hn : ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) ≤ (r*theta)^(k+1) :=
      (show ((strongPow (cycleGraph 7) (k+1)).indepNum : ℝ) = (C.card:ℝ) by
        exact_mod_cast hC.card_eq.symm).le.trans
          (count_of_cubic C hr (bound _ C hC.isIndepSet))
    rw [one_div, ← Nat.cast_succ]
    exact (Real.rpow_le_rpow (by positivity) hn (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (mul_pos hr theta_pos).le (Nat.succ_ne_zero k))
  · change r*theta < theta
    simpa using mul_lt_mul_of_pos_right hr' theta_pos

#print axioms SevenCycle.ReceiverMoment.kappa_pos
#print axioms SevenCycle.ReceiverMoment.scale
#print axioms SevenCycle.ReceiverMoment.load_sum
#print axioms SevenCycle.ReceiverMoment.count_of_cubic
#print axioms SevenCycle.ReceiverMoment.upstream
#print axioms SevenCycle.ReceiverMoment.strict_gap
#print axioms SevenCycle.ReceiverMoment.kernel_formula
#print axioms SevenCycle.ReceiverMoment.K_nonneg
#print axioms SevenCycle.ReceiverMoment.K_mass
#print axioms SevenCycle.ReceiverMoment.delta
#print axioms SevenCycle.ReceiverMoment.B_pos
#print axioms SevenCycle.ReceiverMoment.B_symm
#print axioms SevenCycle.ReceiverMoment.B_sub
#print axioms SevenCycle.ReceiverMoment.B_sum
#print axioms SevenCycle.ReceiverMoment.B_smul
#print axioms SevenCycle.ReceiverMoment.gram
#print axioms SevenCycle.ReceiverMoment.bessel
#print axioms SevenCycle.ReceiverMoment.shifted
#print axioms SevenCycle.ReceiverMoment.mixed
#print axioms SevenCycle.ReceiverMoment.cubic
end
end SevenCycle.ReceiverMoment
