import ReceiverMoment
import ReceiverLists

/-! A binary shift test for the exact set of separating positions in C₇ codes. -/
namespace SevenCycle.ExactSeparators
open Finset SimpleGraph SevenCycleDual SevenCycle.ReceiverMoment
open SevenCycleFourier (theta theta_pos)
noncomputable section

abbrev Mask (n : ℕ) := Fin n → Bool

def near (x : Letter) := x = 0 ∨ x = 1 ∨ x = -1
def liftBit (a : Bool) : Letter := if a then 3 else 0
def shift {n} (a : Mask n) : Block n := fun i => liftBit (a i)

/-- Agreement of the bits specifies precisely the near coordinates. -/
def matchesMask {n} (a b : Mask n) (x y : Block n) : Prop :=
  ∀ i, near (x i-y i) ↔ a i = b i

def active {n} (C : Finset (Block n)) (a b : Mask n) : Finset (Block n) := by
  classical
  exact C.filter fun x => ∃ y ∈ C, matchesMask a b x y

theorem mem_active {n} {C : Finset (Block n)} {a b : Mask n} {x : Block n} :
    x ∈ active C a b ↔ x ∈ C ∧ ∃ y ∈ C, matchesMask a b x y := by
  classical
  exact mem_filter

theorem subset_active {n} (C : Finset (Block n)) (a b : Mask n) :
    active C a b ⊆ C := fun _ h => (mem_active.mp h).1

theorem active_mono {n} {C D : Finset (Block n)} (h : C ⊆ D) (a b : Mask n) :
    active C a b ⊆ active D a b := by
  intro x hx
  obtain ⟨hc,y,hy,hm⟩ := mem_active.mp hx
  exact mem_active.mpr ⟨h hc,y,h hy,hm⟩

theorem match_symm {n} {a b : Mask n} {x y : Block n} (m : matchesMask a b x y) :
    matchesMask a b y x := by
  have sym : ∀ r s : Letter, near (s-r) ↔ near (r-s) := by unfold near; decide +kernel
  intro i
  exact (sym _ _).trans (m i)

theorem bit_rule : ∀ (r s : Letter) (a b : Bool),
    near (r+liftBit a-(s+liftBit b)) → (near (r-s) ↔ a=b) := by
  unfold near liftBit
  decide +kernel

theorem nonzero_match {n} {x y : Block n} {a b : Mask n}
    (h : K (x + shift a - (y + shift b)) ≠ 0) :
    matchesMask a b x y := by
  intro i
  apply bit_rule
  by_contra hn
  apply h
  apply prod_eq_zero (mem_univ i)
  have z := not_or.mp hn
  change overlap (x i + liftBit (a i) - (y i + liftBit (b i))) = 0
  rw [overlap,if_neg z.1,if_neg z.2]

def vec {n} (C : Finset (Block n)) (a : Mask n) : FieldVec n :=
  ∑ x ∈ C, v (x + shift a)

theorem expand_vec {n} (C D : Finset (Block n)) (a b : Mask n) :
    B (vec C a) (vec D b) =
      ∑ x ∈ C, ∑ y ∈ D, K (x + shift a - (y + shift b)) := by
  unfold vec
  rw [B_sum]
  apply sum_congr rfl
  intro x _
  rw [B_symm, B_sum]
  exact sum_congr rfl fun y _ => (B_symm _ _).trans (gram _ _)

theorem norm_vec {n} {C : Finset (Block n)} (ic : Code C) (a : Mask n) :
    B (vec C a) (vec C a) = C.card := by
  rw [expand_vec]
  have one (x) (hx : x ∈ C) : ∑ y ∈ C, K (x + shift a - (y + shift a)) = 1 := by
    simp_rw [add_sub_add_right_eq_sub]
    exact (sum_congr rfl fun y hy => delta ic hx hy).trans (by simp [hx])
  rw [sum_congr rfl one]
  simp

theorem restrict_vec {n} (C : Finset (Block n)) (a b : Mask n) :
    B (vec C a) (vec C b) =
      B (vec (active C a b) a) (vec (active C a b) b) := by
  rw [expand_vec,expand_vec]
  symm
  refine (sum_congr rfl ?_).trans (sum_subset (subset_active C a b) ?_)
  · intro x hx
    apply sum_subset (subset_active C a b)
    intro y hy hn
    by_contra nz
    exact hn (mem_active.mpr ⟨hy,x,subset_active C a b hx,match_symm (nonzero_match nz)⟩)
  · intro x hx hn
    apply sum_eq_zero
    intro y hy
    by_contra nz
    exact hn (mem_active.mpr ⟨hx,y,hy,nonzero_match nz⟩)

theorem active_bound {n} {C : Finset (Block n)} (ic : Code C) (a b : Mask n) :
    B (vec C a) (vec C b) ≤ (active C a b).card := by
  rw [restrict_vec]
  let D := active C a b
  have id : Code D := fun _ hx _ hy => ic (subset_active C a b hx) (subset_active C a b hy)
  have hp := B_pos (vec D a - vec D b)
  rw [B_sub,B_symm (vec D a) (vec D a - vec D b),B_sub,
    B_symm (vec D b) (vec D a - vec D b),B_sub,norm_vec id,norm_vec id,
    B_symm (vec D b) (vec D a)] at hp
  change B (vec D a) (vec D b) ≤ D.card
  linarith

theorem zero_mode {n} (f : FieldVec n) :
    Complex.normSq (f 0) ≤ theta^n * B f f := by
  unfold B
  rw [mul_div_cancel₀ _ (pow_pos theta_pos n).ne']
  simp_rw [Complex.mul_conj,Complex.ofReal_re]
  have h := single_le_sum (s := (univ : Finset (Block n)))
    (f := fun s => mass s * Complex.normSq (f s))
    (fun s _ => mul_nonneg (mass_nonneg _) (Complex.normSq_nonneg _)) (mem_univ 0)
  simpa [mass,w_zero] using h

theorem total {n} {C : Finset (Block n)} (ic : Code C) (D : Finset (Mask n)) :
    ((D.card:ℝ)*C.card)^2 ≤ theta^n * ∑ a ∈ D, ∑ b ∈ D, ((active C a b).card:ℝ) := by
  let f := ∑ a ∈ D, vec C a
  have h0 : f 0 = ((D.card:ℂ) * C.card) := by
    simp [f,vec,v,tone,Finset.sum_apply]
  have hh := zero_mode f
  rw [h0,Complex.normSq_mul,Complex.normSq_natCast,Complex.normSq_natCast] at hh
  rw [show (D.card:ℝ)*D.card*(C.card*C.card)=((D.card:ℝ)*C.card)^2 by ring] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg theta_pos.le _))
  unfold f
  rw [B_sum]
  apply sum_le_sum
  intro a _
  rw [B_symm,B_sum]
  exact sum_le_sum fun b _ => (B_symm _ _).le.trans (active_bound ic a b)

def hits {n} (C : Finset (Block n)) (D : Finset (Mask n)) (x : Block n) : ℝ :=
  ∑ a ∈ D, ∑ b ∈ D, if x ∈ active C a b then (1:ℝ) else 0

theorem count_hits {n} (C : Finset (Block n)) (D : Finset (Mask n)) :
    ∑ x ∈ C, hits C D x = ∑ a ∈ D, ∑ b ∈ D, ((active C a b).card:ℝ) := by
  unfold hits
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have h : C.filter (fun x => x ∈ active C a b) = active C a b := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2, fun hx => ⟨subset_active C a b hx,hx⟩⟩
  rw [←sum_filter,h]
  simp

theorem hits_mono {n} {C E : Finset (Block n)} (h : E ⊆ C) (D : Finset (Mask n))
    (x : Block n) : hits E D x ≤ hits C D x := by
  unfold hits
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases hx : x ∈ active E a b
  · simp [hx,active_mono h a b hx]
  · simp [hx]; split <;> norm_num

/-- Each exceptional root can have its own set of missing masks. -/
theorem exceptional {n} {C E : Finset (Block n)} (ic : Code C)
    {D : Finset (Mask n)} (hd : D.Nonempty) {p : ℝ} (hp : 0 ≤ p)
    (sub : E ⊆ C) (few : ∀ x ∈ E, hits C D x ≤ p * (D.card:ℝ)^2) :
    (E.card:ℝ) ≤ p * theta^n := by
  have he : Code E := fun _ hx _ hy => ic (sub hx) (sub hy)
  have h := total he D
  rw [←count_hits] at h
  have bound : ∑ x ∈ E, hits E D x ≤ (E.card:ℝ) * (p * (D.card:ℝ)^2) := by
    refine (sum_le_sum fun x hx => (hits_mono sub D x).trans (few x hx)).trans ?_
    simp
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simpa using mul_nonneg hp (pow_nonneg theta_pos.le n)
  have pe : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hne
  have pd : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  apply (mul_le_mul_iff_left₀ (show 0 < (D.card:ℝ)^2*E.card by positivity)).mp
  calc
    _ = ((D.card:ℝ)*E.card)^2 := by ring
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left bound (pow_nonneg theta_pos.le _))
    _ = _ := by ring

/-- Hölder on a set of oriented pairs. In the application a is the product
of R and b is the product of 2J. The latter pays for the tilted mass. -/
theorem sparse_charge {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (tilt : ∀ i ∈ S, a i ^ 61 ≤ b i ^ 60) :
    (∑ i ∈ S, a i) ^ 61 ≤ (S.card:ℝ) * (∑ i ∈ S, b i) ^ 60 := by
  have raise (x : ℝ) (hx : 0 ≤ x) (u : ℝ) (m : ℕ) (h : u * 61 = m) :
      (x ^ u) ^ (61:ℕ) = x ^ m := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hx]
    push_cast
    rw [h,Real.rpow_natCast]
  have point (i) (hi : i ∈ S) : a i ≤ 1 * b i ^ (60/61:ℝ) := by
    rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 61 ≠ 0) (Real.rpow_nonneg (hb i hi) _)
    rw [raise _ (hb i hi) _ 60 (by norm_num)]
    exact tilt i hi
  have pq : Real.HolderConjugate (61:ℝ) (61/60:ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S pq
    (f := fun _ => 1) (g := fun i => b i ^ (60/61:ℝ))
    (fun _ _ => zero_le_one) (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have e : ∑ i ∈ S, (b i ^ (60/61:ℝ))^(61/60:ℝ) = ∑ i ∈ S, b i := by
    apply sum_congr rfl
    intro i hi
    rw [←Real.rpow_mul (hb i hi), show (60/61:ℝ)*(61/60)=1 by norm_num, Real.rpow_one]
  rw [e] at h
  have r := pow_le_pow_left₀ (sum_nonneg ha) ((sum_le_sum point).trans h) 61
  simp only [Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at r
  rw [mul_pow, raise _ (Nat.cast_nonneg _) _ 1 (by norm_num), pow_one,
     raise _ (sum_nonneg hb) _ 60 (by norm_num)] at r
  exact r

section ClosedWalks
open SevenCycle.ReceiverLists (Word wn checkedNear projected_class)

abbrev Bits (k : ℕ) := Fin k → Fin 2

/-- Any pair still near after keeping J must have a nonzero binary label,
unless it is a loop. If labels are differences of vertex colours, fixing
the colour permits puncturing all other checks at once. -/
theorem puncture {d m k : ℕ} (F : Word d → Word m) (J : Finset (Fin m))
    (U : Finset (Word d)) (b : Word d → Word d → Bits k)
    (detect : ∀ x ∈ U, ∀ y ∈ U, checkedNear F J x y → b x y = 0 → x = y)
    (h : Word d → Bits k)
    (flat : ∀ x ∈ U, ∀ y ∈ U, checkedNear F J x y → b x y = h x + h y) :
    (U.card:ℝ) ≤ 2^k * theta^(d+J.card) := by
  classical
  let fiber (u : Bits k) := U.filter fun x => h x = u
  have each (u : Bits k) : ((fiber u).card:ℝ) ≤ theta^(d+J.card) := by
    apply projected_class F J
    intro x hx y hy ne close
    obtain ⟨hxU,hxKey⟩ := mem_filter.mp hx
    obtain ⟨hyU,hyKey⟩ := mem_filter.mp hy
    apply ne
    apply detect x hxU y hyU close
    rw [flat x hxU y hyU close,hxKey,hyKey]
    exact funext fun i => (by show u i + u i = 0; exact (by decide : ∀ a : Fin 2, a+a=0) (u i))
  have count := card_eq_sum_card_fiberwise (s:=U) (t:=univ) (f:=h) (fun x _ => mem_univ _)
  have cast : (U.card:ℝ) = ∑ u : Bits k, ((fiber u).card:ℝ) := by exact_mod_cast count
  rw [cast]
  calc _ ≤ ∑ _u : Bits k, theta^(d+J.card) := sum_le_sum (fun u _ => each u)
       _ = _ := by simp [Bits]

/-- Any raw message can reach any other in three near steps, allowing stays. -/
theorem three_steps {d} (r x : Word d) :
    ∃ a b : Word d, wn r a ∧ wn a b ∧ wn b x := by
  have localPath : ∀ u v : Fin 7, ∃ a b : Fin 7,
      SevenCycle.ReceiverLists.near u a ∧ SevenCycle.ReceiverLists.near a b ∧
      SevenCycle.ReceiverLists.near b v := by decide +kernel
  choose a b h using fun i => localPath (r i) (x i)
  exact ⟨a,b,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

def pathBits {d k} (b : Word d → Word d → Bits k) (r a p x : Word d) :=
  b r a + b a p + b p x

/-- For symmetric b the failure of this equality is a nonzero sum on a
closed walk of seven near steps. Only the middle edge needs near J-checks. -/
theorem walk_witness {d m k : ℕ} (F : Word d → Word m) (J : Finset (Fin m))
    (U : Finset (Word d)) (b : Word d → Word d → Bits k)
    (detect : ∀ x ∈ U, ∀ y ∈ U, checkedNear F J x y → b x y = 0 → x = y)
    (large : 2^k * theta^(d+J.card) < (U.card:ℝ))
    (r : Word d) (a p : Word d → Word d)
    (paths : ∀ x ∈ U, wn r (a x) ∧ wn (a x) (p x) ∧ wn (p x) x) :
    ∃ x ∈ U, ∃ y ∈ U, checkedNear F J x y ∧
      (wn r (a x) ∧ wn (a x) (p x) ∧ wn (p x) x) ∧
      (wn r (a y) ∧ wn (a y) (p y) ∧ wn (p y) y) ∧
      b x y ≠ pathBits b r (a x) (p x) x + pathBits b r (a y) (p y) y := by
  by_contra! contra
  apply large.not_ge
  exact puncture F J U b detect (fun x => pathBits b r (a x) (p x) x)
    (fun x hx y hy hc => contra x hx y hy hc (paths x hx) (paths y hy))

/-- With the full input space the short paths can be found at any root. -/
theorem full_walk {d m k : ℕ} (F : Word d → Word m) (J : Finset (Fin m))
    (b : Word d → Word d → Bits k)
    (detect : ∀ x y, checkedNear F J x y → b x y = 0 → x = y)
    (large : 2^k * theta^(d+J.card) < (7:ℝ)^d) (r : Word d) :
    ∃ x y u v w z : Word d, checkedNear F J x y ∧
      (wn r u ∧ wn u v ∧ wn v x) ∧ (wn r w ∧ wn w z ∧ wn z y) ∧
      b x y ≠ pathBits b r u v x + pathBits b r w z y := by
  choose a p paths using fun x => three_steps r x
  have size : 2^k * theta^(d+J.card) < ((univ : Finset (Word d)).card:ℝ) := by
    simpa [Word] using large
  obtain ⟨x,_,y,_,he,hx,hy,hb⟩ :=
    walk_witness F J univ b (fun x _ y _ => detect x y) size r a p (fun x _ => paths x)
  exact ⟨x,y,a x,p x,a y,p y,he,hx,hy,hb⟩

end ClosedWalks

end
end SevenCycle.ExactSeparators

#print axioms SevenCycle.ExactSeparators.mem_active
#print axioms SevenCycle.ExactSeparators.subset_active
#print axioms SevenCycle.ExactSeparators.active_mono
#print axioms SevenCycle.ExactSeparators.match_symm
#print axioms SevenCycle.ExactSeparators.bit_rule
#print axioms SevenCycle.ExactSeparators.nonzero_match
#print axioms SevenCycle.ExactSeparators.expand_vec
#print axioms SevenCycle.ExactSeparators.norm_vec
#print axioms SevenCycle.ExactSeparators.restrict_vec
#print axioms SevenCycle.ExactSeparators.active_bound
#print axioms SevenCycle.ExactSeparators.zero_mode
#print axioms SevenCycle.ExactSeparators.total
#print axioms SevenCycle.ExactSeparators.count_hits
#print axioms SevenCycle.ExactSeparators.hits_mono
#print axioms SevenCycle.ExactSeparators.exceptional
#print axioms SevenCycle.ExactSeparators.sparse_charge
#print axioms SevenCycle.ExactSeparators.puncture
#print axioms SevenCycle.ExactSeparators.three_steps
#print axioms SevenCycle.ExactSeparators.walk_witness
#print axioms SevenCycle.ExactSeparators.full_walk
