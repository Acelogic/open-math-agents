import WindingChecks

/-! A sign test for joint winding. The parity constraint is needed
only on pairs that are near in the unselected coordinates. -/
namespace SevenCycle.JointWinding
open Finset Matrix SevenCycle.WindingChecks
open SevenCycleFourier (theta theta_pos feature Mode origin origin_feature)
open SevenCycle.SeparatorColours (theta_window)
noncomputable section
variable {X I : Type} [Fintype X]

def sig : L → ℤ := ![1,-1,1,-1,-1,1,-1]
def H : L → ℤ := ![253791,184111,184206,128386,128386,184206,184111]
def K : L → ℤ := ![460325,-228767,0,0,0,0,-228767]
def B (d : L) := sig d * H d
def U : L → ℤ := ![0,2,-1,3,-3,1,-2]
def V : L → ℤ := ![0,3,3,2,-2,-3,-3]
def P : L → ℤ := ![0,0,-3,2,-2,3,0]
def Q : L → ℤ := ![0,2,-3,1,-1,3,-2]
def R : L → ℤ := ![0,3,3,-2,2,-3,-3]
def T : L → ℤ := ![3,-1,-3,2,2,-3,-1]
def corr (v : L → ℤ) (d : L) : ℤ := ∑ a : L, v a * v (a+d)

theorem parity : ∀ d : L, sig d = if short d % 2 = 0 then 1 else -1 := by decide +kernel
theorem support : ∀ d : L, ¬small d → K d = 0 := by unfold small; decide +kernel
set_option maxHeartbeats 1500000 in
theorem certificate : ∀ d : L,
    H d-178171 = 1090*corr U d + 1025*corr V d ∧
    1097*(K d+B d) = 10801858*corr P d + 14943230*corr Q d + 1911966*corr R d ∧
    K d-B d = 5582*corr T d := by decide +kernel

def tab (f : L → ℤ) (a : X → L) : Matrix X X ℝ := of fun x y => f (a y-a x)
def ones (X : Type) : Matrix X X ℝ := of fun _ _ => 1
theorem one_psd : (ones X).PosSemidef := by
  simpa [ones,vecMulVec,Matrix.of] using
    (posSemidef_vecMulVec_self_star (fun _ : X => (1:ℝ)))

theorem corr_psd (v : L → ℤ) (a : X → L) : (tab (corr v) a).PosSemidef := by
  let A : Matrix L X ℝ := of fun j x => v (j+a x)
  have he : tab (corr v) a = Aᴴ * A := by
    ext x y
    have r := Equiv.sum_comp (Equiv.addRight (a x))
      (fun i => (v i:ℝ) * (v (i+(a y-a x)):ℝ))
    simp only [Equiv.coe_addRight,add_add_sub_cancel] at r
    simp [tab,corr,A,Matrix.mul_apply,←r]
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

theorem H_psd (a : X → L) : (tab H a - (178171:ℝ) • ones X).PosSemidef := by
  have e : tab H a - (178171:ℝ) • ones X =
      (1090:ℝ) • tab (corr U) a + (1025:ℝ) • tab (corr V) a := by
    ext x y
    simp only [tab,ones,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,of_apply,smul_eq_mul,mul_one]
    exact_mod_cast (certificate (a y-a x)).1
  rw [e]
  exact ((corr_psd U a).smul (by norm_num : (0:ℝ) ≤ 1090)).add
    ((corr_psd V a).smul (by norm_num : (0:ℝ) ≤ 1025))

theorem plus_psd (a : X → L) : (tab K a + tab B a).PosSemidef := by
  have e : (1097:ℝ) • (tab K a + tab B a) =
      (10801858:ℝ) • tab (corr P) a + (14943230:ℝ) • tab (corr Q) a +
      (1911966:ℝ) • tab (corr R) a := by
    ext x y
    simp only [tab,Matrix.smul_apply,Matrix.add_apply,of_apply,smul_eq_mul]
    exact_mod_cast (certificate (a y-a x)).2.1
  have p := (((corr_psd P a).smul (by norm_num : (0:ℝ) ≤ 10801858)).add
    ((corr_psd Q a).smul (by norm_num : (0:ℝ) ≤ 14943230))).add
    ((corr_psd R a).smul (by norm_num : (0:ℝ) ≤ 1911966))
  rw [←e] at p
  simpa [smul_smul] using p.smul (by norm_num : (0:ℝ) ≤ (1097:ℝ)⁻¹)

theorem minus_psd (a : X → L) : (tab K a - tab B a).PosSemidef := by
  have e : tab K a - tab B a = (5582:ℝ) • tab (corr T) a := by
    ext x y
    simp only [tab,Matrix.smul_apply,Matrix.sub_apply,of_apply,smul_eq_mul]
    exact_mod_cast (certificate (a y-a x)).2.2
  rw [e]
  exact (corr_psd T a).smul (by norm_num : (0:ℝ) ≤ 5582)


def Both (A D : Matrix X X ℝ) := (A+D).PosSemidef ∧ (A-D).PosSemidef

omit [Fintype X] in
theorem symm_bound {A D : Matrix X X ℝ} (hp : (A-D).PosSemidef) (hd : D.PosSemidef) :
    Both A D := by
  refine ⟨?_,hp⟩
  simpa using (hp.add hd).add hd

omit [Fintype X] in
theorem combine {A B' C D : Matrix X X ℝ} (u : Both A B') (v : Both C D) :
    Both (A ⊙ C) (B' ⊙ D) := by
  constructor
  · have eq : A ⊙ C + B' ⊙ D =
        (1/2:ℝ) • ((A+B') ⊙ (C+D) + (A-B') ⊙ (C-D)) := by
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,hadamard_apply]
      ring
    rw [eq]
    exact ((u.1.hadamard v.1).add (u.2.hadamard v.2)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  · have eq : A ⊙ C - B' ⊙ D =
        (1/2:ℝ) • ((A+B') ⊙ (C-D) + (A-B') ⊙ (C+D)) := by
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,hadamard_apply]
      ring
    rw [eq]
    exact ((u.1.hadamard v.2).add (u.2.hadamard v.1)).smul (by norm_num : (0:ℝ) ≤ 1/2)

def foldM (A : I → Matrix X X ℝ) (S : Finset I) := of fun x y => ∏ i ∈ S, A i x y

theorem tensor (A D : I → Matrix X X ℝ) (ok : ∀ i, Both (A i) (D i)) (S : Finset I) :
    Both (foldM A S) (foldM D S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have p : Both (ones X) (ones X) := symm_bound (by rw [sub_self]; exact PosSemidef.zero) one_psd
    simpa [foldM,ones] using p
  | @insert i S hi ih =>
    simpa [foldM,hadamard,prod_insert hi] using combine (ok i) ih

def G (a : X → L) : Matrix X X ℝ := of fun x y => ∑ m, feature m (a x) * feature m (a y)
theorem outside (a : X → L) : Both (G a) (ones X) := by
  apply symm_bound _ one_psd
  let V' (m : Mode) := fun x => feature m (a x)
  let A (m : Mode) := vecMulVec (V' m) (star (V' m))
  have e : G a - ones X = ∑ m ∈ univ.erase origin, A m := by
    ext x y
    rw [Matrix.sum_apply,Finset.sum_erase_eq_sub (mem_univ origin)]
    simp [A,V',vecMulVec,G,ones]
    rw [origin_feature (a x),origin_feature (a y),mul_one]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => posSemidef_vecMulVec_self_star _)


variable {J : Type} [Fintype I] [Fintype J]
def price : ℝ := 460325/178171

/-- Selected coordinates cost price instead of theta. The signs may depend on
the entire codeword and need only agree on edges near outside the selection. -/
theorem bound [Nonempty X] (a : X → I → L) (b : X → J → L)
    (sep : ∀ x y, (∀ i, small (a y i-a x i)) → (∀ j, small (b y j-b x j)) → x=y)
    (h : X → ℝ) (unit : ∀ x, h x * h x = 1)
    (edge : ∀ x y, (∀ i, small (a y i-a x i)) →
      h x * h y * (∏ j, (sig (b y j-b x j):ℝ)) = 1) :
    (Fintype.card X : ℝ) ≤ theta ^ Fintype.card I * price ^ Fintype.card J := by
  classical
  let M := foldM (fun i => G (fun x => a x i)) univ
  let D (f : L → ℤ) := foldM (fun j => tab f (fun x => b x j)) univ
  let c := (178171:ℝ)^Fintype.card J
  let r := theta^Fintype.card I * (460325:ℝ)^Fintype.card J
  have out : Both M (ones X) := by
    simpa [M,foldM,ones] using tensor (fun i => G (fun x => a x i))
      (fun _ => ones X) (fun i => outside _) univ
  have aux : Both M M := by
    apply symm_bound (by rw [sub_self]; exact PosSemidef.zero)
    simpa using out.2.add one_psd
  have sel : Both (D K) (D B) :=
    tensor (fun j => tab K (fun x => b x j)) (fun j => tab B (fun x => b x j))
      (fun j => ⟨plus_psd _,minus_psd _⟩) univ
  have pos : Both (D H) (c • ones X) := by
    have p := tensor (fun j => tab H (fun x => b x j))
      (fun _ => (178171:ℝ) • ones X) (fun j => symm_bound (H_psd _)
        (one_psd.smul (by norm_num : (0:ℝ) ≤ 178171))) univ
    have e : foldM (fun _ : J => (178171:ℝ) • ones X) univ = c • ones X := by
      ext x y
      simp [foldM,c,ones]
    rw [e] at p
    exact p
  have near (x y : X) (bad : ¬∀ i, small (a y i-a x i)) : M x y = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp bad
    have g := gram7 _ _ (Or.inr hi)
    rw [if_neg (fun e => hi (by rw [e,sub_self]; exact Or.inl rfl))] at g
    exact prod_eq_zero (mem_univ i) g
  have diag (x y : X) : (M ⊙ D K) x y = if x=y then r else 0 := by
    rw [hadamard_apply]
    split
    next eq =>
      subst y
      simp only [M,D,foldM,of_apply,G,tab,sub_self,gram7 _ _ (Or.inl rfl),if_true,
        show K 0 = 460325 by decide]
      simp [r]
    next ne =>
      by_cases p : ∀ i, small (a y i-a x i)
      · obtain ⟨j,hj⟩ := not_forall.mp (fun w => ne (sep x y p w))
        have z : D K x y = 0 := prod_eq_zero (mem_univ j)
          (show (K (b y j-b x j):ℝ) = 0 by rw [support _ hj]; simp)
        rw [z,mul_zero]
      · rw [near x y p,zero_mul]
  have eq (x y : X) : h x * ((M ⊙ D B) x y * h y) = (M ⊙ D H) x y := by
    rw [hadamard_apply,hadamard_apply]
    by_cases p : ∀ i, small (a y i-a x i)
    · have d : D B x y = (∏ j, (sig (b y j-b x j):ℝ)) * D H x y := by
        simp [D,foldM,tab,B,prod_mul_distrib]
      rw [d]
      linear_combination (M x y * D H x y) * edge x y p
    · simp [near _ _ p]
  have lo := (combine out pos).2.dotProduct_mulVec_nonneg (fun _ => 1)
  have hi := (combine aux sel).2.dotProduct_mulVec_nonneg h
  have oc (x y : X) : (ones X ⊙ (c • ones X)) x y = c := by simp [ones,hadamard_apply]
  simp only [Pi.star_apply,star_trivial,dotProduct,Matrix.mulVec,Matrix.sub_apply,oc,
    mul_one,one_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at lo
  simp only [Pi.star_apply,star_trivial,dotProduct,Matrix.mulVec,Matrix.sub_apply,sub_mul,mul_sum,mul_sub,
    sum_sub_distrib,diag,eq,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    if_true] at hi
  have he (x : X) : h x * (r * h x) = r := by rw [mul_left_comm,unit,mul_one]
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hi
  have q : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [price,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ q
  change _ * (_ * c) ≤ _ * r
  linarith only [hi,lo]


/-- At 53 raw letters per 86 positions, each selected coordinate costs
strictly more than 76 scales of the available slack. -/
theorem cutoff : (460325:ℝ) * theta^6535 < 178171*7^4028 := by
  apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ theta_window.2 theta_pos.le
    (by decide : (6535:ℕ) ≠ 0)) (by norm_num : (0:ℝ)<460325)).trans
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact_mod_cast (show 460325*33176673^6535 < 178171*7^4028*10000000^6535 by decide +kernel)

theorem budget {t q : ℕ} (ht : 0<t) (hq : q ≤ 33*t)
    (cap : (7:ℝ)^(53*t) ≤ theta^(53*t+(33*t-q)) * price^q) : 76*q<t := by
  have ht' := theta_pos
  have hp : 0 < price := by unfold price; norm_num
  have hd : (7:ℝ)^53 < theta^86 := by
    apply lt_trans _ (pow_lt_pow_left₀ theta_window.1 (by norm_num) (by decide : (86:ℕ) ≠ 0))
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 7^53*1000000^86 < 3317667^86 by decide +kernel)
  have lc : price * theta^6535 < 7^4028 := by
    rw [price,div_mul_eq_mul_div,div_lt_iff₀ (by norm_num),mul_comm _ (178171:ℝ)]
    exact cutoff
  have ls := Real.log_le_log (by positivity) cap
  have lm := Real.log_lt_log (by positivity) lc
  have ld := Real.log_lt_log (by positivity) hd
  rw [Real.log_mul (by positivity) (by positivity)] at ls lm
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_sub hq,Nat.cast_mul,Nat.cast_ofNat] at ls lm ld
  have gap : 0 ≤ 86*Real.log theta - 53*Real.log 7 := by linarith only [ld]
  have margin : 76*(86*Real.log theta-53*Real.log 7) < Real.log theta - Real.log price :=
    by linarith only [lm]
  by_contra! bad
  have h : (t:ℝ) ≤ 76*q := by exact_mod_cast bad
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  linarith only [ls,mul_le_mul_of_nonneg_right h gap,mul_lt_mul_of_pos_left margin qpos]

variable {n m : ℕ}
def agree (F : W n → W m) (S : Finset (Fin m)) (x y : W n) :=
  step (y-x) ∧ ∀ i, i ∉ S → small (F y i-F x i)
def signOn (F : W n → W m) (S : Finset (Fin m)) (x y : W n) : ℝ :=
  ∏ j : ↥S, (sig (F y j.val - F x j.val):ℝ)

theorem unit_edge (F : W n → W m) (S : Finset (Fin m)) (x y : W n) :
    signOn F S x y * signOn F S x y = 1 := by
  unfold signOn
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro j _
  exact_mod_cast (show ∀ d : L, sig d * sig d = 1 by decide +kernel) (F y j.val-F x j.val)

theorem symmetric_edge (F : W n → W m) (S : Finset (Fin m)) (x y : W n) :
    signOn F S x y = signOn F S y x := by
  apply prod_congr rfl
  intro j _
  rw [show sig (F y j.val-F x j.val) = sig (F x j.val-F y j.val) from
    (show ∀ u v : L, sig (u-v)=sig (v-u) by decide +kernel) _ _]

theorem systematic {t : ℕ} (ht : 0<t) (F : W (53*t) → W (33*t)) (ok : ZeroError F)
    (S : Finset (Fin (33*t))) (h : W (53*t) → ℝ)
    (unit : ∀ x, h x * h x = 1)
    (edge : ∀ x y, agree F S x y → h x * h y * signOn F S x y = 1) : 76*S.card<t := by
  let A := Fin (53*t) ⊕ ↥(univ \ S)
  let a (x : W (53*t)) : A → L := Sum.elim x (fun j => F x j.val)
  let b (x : W (53*t)) (j : ↥S) := F x j.val
  have ag (x y) (ha : ∀ i, small (a y i-a x i)) : agree F S x y :=
    ⟨fun i => ha (.inl i),fun i hi => ha (.inr ⟨i,mem_sdiff.mpr ⟨mem_univ i,hi⟩⟩)⟩
  have sep (x y) (ha : ∀ i, small (a y i-a x i)) (hb : ∀ j, small (b y j-b x j)) :
      x=y := by
    apply ok x y (ag x y ha).1
    intro j
    by_cases e : j ∈ S
    · exact hb ⟨j,e⟩
    · exact (ag x y ha).2 _ e
  apply budget ht (by simpa using card_le_card (subset_univ S))
  have r := bound a b sep h unit (fun x y ha => edge x y (ag x y ha))
  simpa [A,W,L,Fintype.card_sum,card_sdiff_of_subset,ZMod.card] using r


def toward : L → L := ![0,1,1,1,-1,-1,-1]

theorem three_steps (a : W n) : ∃ u v : W n → W n,
    ∀ x, step (u x-a) ∧ step (v x-u x) ∧ step (x-v x) := by
  let d (x : W n) (i : Fin n) := toward (x i-a i)
  refine ⟨fun x => a+d x,fun x => x-d x,fun x => ?_⟩
  have p : ∀ u v : L, small (u+toward (v-u)-u) ∧
      small (v-toward (v-u)-(u+toward (v-u))) ∧
      small (v-(v-toward (v-u))) := by unfold small; decide +kernel
  exact ⟨fun i => (p (a i) (x i)).1,fun i => (p (a i) (x i)).2.1,
    fun i => (p (a i) (x i)).2.2⟩

/-- Pick any root and any three-step paths from it. At least one
closed walk has odd winding on S, with separation confined to S
on its middle edge. The legs may be padded by stationary steps. -/
theorem odd_walk {t : ℕ} (ht : 0<t) (F : W (53*t) → W (33*t)) (ok : ZeroError F)
    (S : Finset (Fin (33*t))) (big : t ≤ 76*S.card) (a : W (53*t))
    (u v : W (53*t) → W (53*t))
    (paths : ∀ x, step (u x-a) ∧ step (v x-u x) ∧ step (x-v x)) :
    ∃ x y, agree F S x y ∧
      (step (u x-a) ∧ step (v x-u x) ∧ step (x-v x)) ∧
      (step (u y-a) ∧ step (v y-u y) ∧ step (y-v y)) ∧
      signOn F S a (u x) * signOn F S (u x) (v x) * signOn F S (v x) x *
      signOn F S x y * signOn F S y (v y) * signOn F S (v y) (u y) *
      signOn F S (u y) a = -1 := by
  let h := fun x => signOn F S a (u x) * signOn F S (u x) (v x) * signOn F S (v x) x
  have unit (x) : h x * h x = 1 := by
    dsimp [h]
    rw [mul_mul_mul_comm,unit_edge,mul_one,mul_mul_mul_comm,unit_edge,unit_edge,mul_one]
  by_contra bad
  apply (Nat.not_lt.mpr big)
  apply systematic ht F ok S h unit
  intro x y e
  have z : (h x * h y * signOn F S x y)^2 = 1 := by
    rw [pow_two,mul_mul_mul_comm,unit_edge,mul_one,mul_mul_mul_comm,unit,unit,mul_one]
  rcases sq_eq_one_iff.mp z with w|w
  · exact w
  apply False.elim
  apply bad
  refine ⟨x,y,e,paths x,paths y,?_⟩
  rw [symmetric_edge F S y (v y),symmetric_edge F S (v y) (u y),symmetric_edge F S (u y) a]
  dsimp [h] at w
  linear_combination w

end

end SevenCycle.JointWinding

#print axioms SevenCycle.JointWinding.parity
#print axioms SevenCycle.JointWinding.support
#print axioms SevenCycle.JointWinding.certificate
#print axioms SevenCycle.JointWinding.one_psd
#print axioms SevenCycle.JointWinding.corr_psd
#print axioms SevenCycle.JointWinding.H_psd
#print axioms SevenCycle.JointWinding.plus_psd
#print axioms SevenCycle.JointWinding.minus_psd
#print axioms SevenCycle.JointWinding.symm_bound
#print axioms SevenCycle.JointWinding.combine
#print axioms SevenCycle.JointWinding.tensor
#print axioms SevenCycle.JointWinding.outside
#print axioms SevenCycle.JointWinding.bound
#print axioms SevenCycle.JointWinding.cutoff
#print axioms SevenCycle.JointWinding.budget
#print axioms SevenCycle.JointWinding.unit_edge
#print axioms SevenCycle.JointWinding.symmetric_edge
#print axioms SevenCycle.JointWinding.systematic
#print axioms SevenCycle.JointWinding.three_steps
#print axioms SevenCycle.JointWinding.odd_walk
