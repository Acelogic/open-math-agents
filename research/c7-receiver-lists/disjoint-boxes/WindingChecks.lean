import SeparatorColours

/-! Lifting integer increments of seven-cycle checks to the pentagon. -/
namespace SevenCycle.WindingChecks
open Finset SevenCycle.ReceiverLists
open SevenCycleFourier (theta theta_pos)
open SevenCycle.SeparatorColours (theta_window)
abbrev L := ZMod 7
abbrev W (n : ℕ) := Fin n → L
variable {n : ℕ}

def short (v : L) : ℤ := if v.val ≤ 3 then v.val else (v.val:ℤ)-7
def small (v : L) := v=0 ∨ v=1 ∨ v= -1
def step (d : W n) := ∀ i, small (d i)
def axis (i : Fin n) : W n := Pi.single i 1
def inc (f : W n → L) (x d : W n) := short (f (x+d) - f x)

/-- Zero winding on every triangle of pairwise near raw messages. -/
def Flat (f : W n → L) := ∀ x u v, step u → step v → step (u+v) →
  inc f x u + inc f (x+u) v = inc f x (u+v)

theorem short_bound : ∀ a : L, |short a| ≤ 3 := by decide +kernel
theorem short_cast : ∀ a : L, (short a : L) = a := by decide +kernel
theorem small_neg : ∀ a : L, small a → small (-a) := by unfold small; decide +kernel
theorem axis_step (i : Fin n) : step (axis i) := by
  intro j
  by_cases h : j=i <;> simp [axis,h,small]

variable {f : W n → L}

/-- An elementary translation commutes with every near step. One of
the two diagonals is near, including when the step uses the axis. -/
theorem square (hf : Flat f) (i : Fin n) (x d : W n) (hd : step d) :
    inc f x (axis i) + inc f (x+axis i) d =
    inc f x d + inc f (x+d) (axis i) := by
  have ha := axis_step i
  by_cases h : d i = 1
  · have he : step (d-axis i) := by
      intro j
      by_cases eq : j=i
      · subst j; simp [axis,h,small]
      · simpa [axis,Pi.single_apply,eq] using hd j
    have p := hf x (axis i) (d-axis i) ha he (by simpa using hd)
    have q := hf (x+axis i) (d-axis i) (axis i) he ha (by simpa using hd)
    rw [add_sub_cancel] at p
    rw [add_assoc,add_sub_cancel,sub_add_cancel] at q
    omega
  · have hs : step (axis i+d) := by
      intro j
      by_cases eq : j=i
      · subst j
        have r := hd i
        rcases r with r|r|r
        · simp [axis,r,small]
        · exact (h r).elim
        · simp [axis,r,small]
      · simpa [axis,Pi.single_apply,eq] using hd j
    rw [hf _ _ _ ha hd hs, hf _ _ _ hd ha (by rwa [add_comm]), add_comm (axis i) d]

/-- Integrating along a path of axes gives the change under an arbitrary
translation. The proof only needs existence of one such path. -/
def transport (f : W n → L) (a : W n) :=
  ∃ h : W n → ℤ, ∀ x d, step d → inc f (x+a) d - inc f x d = h (x+d)-h x

theorem transport_add {a b : W n} (ha : transport f a) (hb : transport f b) :
    transport f (a+b) := by
  obtain ⟨h,hh⟩ := ha
  obtain ⟨g,hg⟩ := hb
  refine ⟨fun x => h x + g (x+a),fun x d hd => ?_⟩
  dsimp only
  rw [←add_assoc, add_right_comm x d a]
  linarith [hh x d hd,hg (x+a) d hd]

theorem transport_all (hf : Flat f) (a : W n) : transport f a := by
  have zero : transport f 0 := ⟨fun _ => 0,by simp⟩
  have one (i : Fin n) : transport f (axis i) :=
    ⟨fun x => inc f x (axis i),by intros x d hd; linarith [square hf i x d hd]⟩
  have many (i : Fin n) (k : ℕ) : transport f (k • axis i) := by
    induction k with
    | zero => simpa using zero
    | succ k ih => rw [succ_nsmul]; exact transport_add ih (one i)
  have part (S : Finset (Fin n)) : transport f (∑ i ∈ S, (a i).val • axis i) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert i S hi ih => rw [sum_insert hi]; exact transport_add (many _ _) ih
  have eq : (∑ i, (a i).val • axis i) = a := by
    funext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp [axis,nsmul_eq_mul]
    · intro i _ ne
      simp [axis,Ne.symm ne]
    · simp
  exact eq ▸ part univ

def total (f : W n → L) (d : W n) := ∑ x, inc f x d
def volume (n : ℕ) : ℤ := Fintype.card (W n)
theorem volume_pos (n : ℕ) : 0 < volume n := by
  unfold volume
  exact_mod_cast Fintype.card_pos

theorem potential (hf : Flat f) :
    ∃ p : W n → ℤ, ∀ x d, step d →
      p (x+d)-p x = volume n * inc f x d - total f d := by
  choose h hh using transport_all hf
  refine ⟨fun x => -∑ a, h a x, fun x d hd => ?_⟩
  have z := sum_congr (s₁:=univ) rfl fun a _ => hh a x d hd
  rw [sum_sub_distrib,sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at z
  have rot : ∑ a, inc f (x+a) d = total f d :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => inc f y d)
  rw [rot] at z
  unfold volume
  linarith

theorem axis_multiple (hf : Flat f) (i : Fin n) :
    volume n ∣ total f (axis i) := by
  obtain ⟨p,hp⟩ := potential hf
  let e := axis i
  let a (j : ℕ) := j • e
  have next (j : ℕ) : a j + e = a (j+1) := by exact (succ_nsmul e j).symm
  have cycle : a 7 = a 0 := by
    funext l
    simp [a,nsmul_eq_mul,show (7:L) = 0 by decide]
  let b (j : ℕ) := inc f (a j) e
  have tel : ∑ j ∈ range 7, ((b j : ℤ) : L) = 0 := by
    have cast (j : ℕ) : ((b j : ℤ) : L) = f (a (j+1)) - f (a j) := by
      unfold b inc
      rw [short_cast,next]
    simp_rw [cast]
    rw [sum_range_sub (fun j => f (a j)), cycle, sub_self]
  rw [← Int.cast_sum] at tel
  have hz : (7:ℤ) ∣ ∑ j ∈ range 7, b j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp tel
  obtain ⟨k,hk⟩ := hz
  have val (j : ℕ) : p (a (j+1))-p (a j) = volume n * b j - total f e := by
    rw [←next]
    exact hp _ _ (axis_step i)
  have h := sum_congr (s₁:=range 7) rfl fun j _ => val j
  rw [sum_range_sub (fun j => p (a j)), cycle, sub_self,sum_sub_distrib,
    ←mul_sum,hk,sum_const,card_range,nsmul_eq_mul] at h
  norm_num at h
  refine ⟨k,?_⟩
  change total f e = _
  linarith

theorem total_add (hf : Flat f) {u v : W n} (hu : step u) (hv : step v)
    (hs : step (u+v)) : total f (u+v) = total f u + total f v := by
  unfold total
  simp_rw [←hf _ u v hu hv hs]
  rw [sum_add_distrib]
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight u) (fun x => inc f x v))

theorem total_zero (f : W n → L) : total f 0 = 0 := by
  simp [total,inc,show short 0=0 by decide]

theorem total_one (hf : Flat f) (i : Fin n) (v : L) (h : small v) :
    total f (Pi.single i v) = short v * total f (axis i) := by
  rcases h with rfl|rfl|rfl
  · simp [total_zero,show short 0=0 by decide,Pi.single_zero]
  · simp [axis,show short 1=1 by decide]
  · have hs : step (-axis i) := fun j => small_neg _ (axis_step i j)
    have eq := total_add hf (axis_step i) hs (by simp [step,small])
    rw [add_neg_cancel,total_zero] at eq
    have he : (Pi.single i (-1) : W n) = -axis i := by
      funext j
      by_cases hj : j=i <;> simp [axis,hj]
    rw [he,show short (-1)= -1 by decide]
    linarith

theorem total_formula (hf : Flat f) (d : W n) (hd : step d) :
    total f d = ∑ i, short (d i)*total f (axis i) := by
  let part (S : Finset (Fin n)) : W n := fun i => if i ∈ S then d i else 0
  have nearPart (S) : step (part S) := by
    intro i
    simp only [part]
    split
    · exact hd i
    · exact Or.inl rfl
  have h (S : Finset (Fin n)) : total f (part S) = ∑ i ∈ S, short (d i)*total f (axis i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show part ∅ = 0 from by funext i; simp [part],total_zero,sum_empty]
    | @insert i S hi ih =>
      have eq : part (insert i S) = Pi.single i (d i) + part S := by
        funext j
        by_cases e : j=i
        · subst j; simp [part,hi]
        · simp [part,e]
      have hs : step (Pi.single i (d i)) := by
        intro j
        by_cases e : j=i
        · subst j; simpa using hd i
        · simp [e,small]
      rw [eq,total_add hf hs (nearPart S) (eq ▸ nearPart (insert i S)),total_one hf i _ (hd i),
        ih,sum_insert hi]
  simpa [part] using h univ

def winding (f : W n → L) := univ.filter fun i => total f (axis i) ≠ 0

theorem sparse (hf : Flat f) : (winding f).card ≤ 3 := by
  let d : W n := fun i => if 0 ≤ total f (axis i) then 1 else -1
  have hd : step d := by intro i; simp only [d]; split <;> simp [small]
  have val (i : Fin n) : short (d i) * total f (axis i) = |total f (axis i)| := by
    simp only [d]
    split
    next h => rw [show short 1=1 by decide,one_mul,abs_of_nonneg h]
    next h => rw [show short (-1)= -1 by decide,neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  have low (i) (hi : i ∈ winding f) : volume n ≤ |total f (axis i)| := by
    have nz := (mem_filter.mp hi).2
    apply Int.le_of_dvd (abs_pos.mpr nz)
    rcases le_total 0 (total f (axis i)) with h|h
    · rw [abs_of_nonneg h]; exact axis_multiple hf i
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr (axis_multiple hf i)
  have high (x : W n) (_ : x ∈ univ) : inc f x d ≤ 3 :=
    (le_abs_self _).trans (short_bound _)
  have h : ((winding f).card:ℤ)*volume n ≤ 3*volume n := by
    calc
      _ = ∑ _ ∈ winding f, volume n := by simp
      _ ≤ ∑ i ∈ winding f, |total f (axis i)| := sum_le_sum low
      _ ≤ ∑ i, |total f (axis i)| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ = total f d := by rw [total_formula hf d hd]; simp_rw [val]
      _ ≤ ∑ _ : W n, (3:ℤ) := sum_le_sum high
      _ = _ := by simp [volume,mul_comm]
  exact_mod_cast (mul_le_mul_iff_left₀ (volume_pos n)).mp h

def confined (B : Finset (Fin n)) (x : W n) := ∀ i ∈ B, x i = 0 ∨ x i = 1
def pNear (u v : ZMod 5) := u=v ∨ u+1=v ∨ v+1=u

theorem lift_check (hf : Flat f) :
    ∃ g : W n → ZMod 5, ∀ x y, confined (winding f) x → confined (winding f) y →
      step (y-x) → pNear (g x) (g y) → small (f y - f x) := by
  obtain ⟨p,hp⟩ := potential hf
  let h (x : W n) := p x + ∑ i, ((x i).val:ℤ)*total f (axis i)
  refine ⟨fun x => ((h x / volume n:ℤ) : ZMod 5),?_⟩
  intro x y hx hy hd near5
  have term (i : Fin n) :
      ((y i).val:ℤ)*total f (axis i) - ((x i).val:ℤ)*total f (axis i) =
        short ((y-x) i)*total f (axis i) := by
    by_cases e : total f (axis i)=0
    · simp [e]
    have hi : i ∈ winding f := mem_filter.mpr ⟨mem_univ i,e⟩
    have calcStep : ∀ a b : L, (a=0 ∨ a=1) → (b=0 ∨ b=1) →
        (b.val:ℤ)-a.val = short (b-a) := by decide +kernel
    rw [←sub_mul,calcStep _ _ (hx i hi) (hy i hi)]
    rfl
  have id : h y = h x + volume n * short (f y-f x) := by
    have a := hp x _ hd
    rw [inc, add_sub_cancel, total_formula hf _ hd] at a
    have b := sum_congr (s₁:=univ) rfl (fun i _ => term i)
    rw [sum_sub_distrib] at b
    unfold h
    linarith
  have shift : h y / volume n = h x / volume n + short (f y-f x) := by
    rw [id,Int.add_mul_ediv_left _ _ (volume_pos n).ne']
  dsimp only at near5
  rw [shift,Int.cast_add] at near5
  have scalar : ∀ (a : ZMod 5) (b : L),
      pNear a (a+(short b : ZMod 5)) → small b := by unfold pNear small; decide +kernel
  exact scalar _ _ near5

open SevenCycleFourier (feature origin Mode origin_feature row dot_row)
open SimpleGraph OMA.S_itp_shannon_capacity_c7

theorem gram7 (a b : L) (h : a=b ∨ ¬small (b-a)) :
    ∑ s, feature s a * feature s b = if a=b then theta else 0 := by
  let u : Word 1 := fun _ => a
  let v : Word 1 := fun _ => b
  have bad : ∀ x y : Fin 7, ¬small ((y:L)-(x:L)) → x ≠ y ∧
      ¬(cycleGraph 7).Adj x y ∧ ¬(cycleGraph 7).Adj y x := by
    have finite : ∀ x y : Fin 7, ¬(y-x=0 ∨ y-x=1 ∨ y-x= -1) → x ≠ y ∧
        ¬(cycleGraph 7).Adj x y ∧ ¬(cycleGraph 7).Adj y x := by decide +kernel
    exact finite
  have ind : (strongPow (cycleGraph 7) 1).IsIndepSet (({u,v}:Finset (Word 1)):Set _) := by
    intro x hx y hy ne he
    have z := he.2 0
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases h with h|h
    · subst b
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> exact ne rfl
    obtain ⟨neq,hn,hn'⟩ := bad a b h
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact ne rfl
    · exact z.elim neq hn
    · exact z.elim (Ne.symm neq) hn'
    · exact ne rfl
  have g := dot_row ind (x:=u) (y:=v) (by simp) (by simp)
  let e : (Fin 1 → Mode) ≃ Mode := Equiv.funUnique (Fin 1) Mode
  rw [←Equiv.sum_comp e (fun s => feature s a * feature s b)]
  have eq : u=v ↔ a=b := ⟨fun t => congrFun t 0,fun t => funext fun _ => t⟩
  simp only [eq] at g
  simpa [row,u,v,e,Equiv.funUnique] using g

noncomputable def pent (a : ZMod 5) : ℝ :=
  if a=0 then 1 else if a=1 ∨ a= -1 then (Real.sqrt 5-1)/4 else -(Real.sqrt 5+1)/4
noncomputable def feature5 (s : Option (ZMod 5)) (a : ZMod 5) : ℝ :=
  match s with
  | none => 1
  | some j => Real.sqrt (2*(Real.sqrt 5-1)/5) * pent (j-a)

theorem gram5 (a b : ZMod 5) (h : a=b ∨ ¬pNear a b) :
    ∑ s, feature5 s a * feature5 s b = if a=b then Real.sqrt 5 else 0 := by
  have pos : 0 ≤ 2*(Real.sqrt 5-1)/5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  rw [Fintype.sum_option]
  have p (j : ZMod 5) : feature5 (some j) a * feature5 (some j) b =
      (2*(Real.sqrt 5-1)/5) * (pent (j-a)*pent (j-b)) := by
    unfold feature5
    dsimp only
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt pos]
  simp_rw [p]
  rw [←mul_sum,←Equiv.sum_comp (Equiv.addRight a) (fun j => pent (j-a)*pent (j-b))]
  have rel : ∀ x y : ZMod 5, (x=y ∨ ¬pNear x y) → x-y=0 ∨ x-y=2 ∨ x-y=3 := by
    unfold pNear; decide +kernel
  have eval (d : ZMod 5) (hd : d=0 ∨ d=2 ∨ d=3) :
      1 + (2*(Real.sqrt 5-1)/5) * (∑ j : ZMod 5, pent j * pent (j+d)) =
        if d=0 then Real.sqrt 5 else 0 := by
    have r := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have five (g : ZMod 5 → ℝ) : ∑ i, g i = g 0+g 1+g 2+g 3+g 4 := by
      rw [show (univ : Finset (ZMod 5)) = {0,1,2,3,4} by decide]
      simp only [sum_insert (by decide : (0:ZMod 5) ∉ ({1,2,3,4}:Finset (ZMod 5))), sum_insert (by decide : (1:ZMod 5) ∉ ({2,3,4}:Finset (ZMod 5))), sum_insert (by decide : (2:ZMod 5) ∉ ({3,4}:Finset (ZMod 5))), sum_insert (by decide : (3:ZMod 5) ∉ ({4}:Finset (ZMod 5))), sum_singleton]
      ring
    rw [five]
    rcases hd with rfl|rfl|rfl <;>
      simp +decide only [pent,ite_true,ite_false] <;>
      ring_nf <;> nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 5) r]
  have g := eval (a-b) (rel _ _ h)
  simp only [sub_eq_zero] at g
  simp only [Equiv.coe_addRight,add_sub_cancel_right,feature5,one_mul,add_sub_assoc]
  simpa [add_sub_assoc] using g

/-- Product of two orthogonal representations with a distinguished
coordinate equal to one. Both blocks can have zero coordinates. -/
theorem mixed_bound {X I J : Type} [Fintype X] [Nonempty X] [Fintype I] [Fintype J]
    (a : X → I → L) (b : X → J → ZMod 5)
    (sep : ∀ x y, (∀ i, small (a y i - a x i)) → (∀ j, pNear (b x j) (b y j)) → x=y) :
    (Fintype.card X : ℝ) ≤ theta ^ Fintype.card I * Real.sqrt 5 ^ Fintype.card J := by
  classical
  let G := (I → Mode) × (J → Option (ZMod 5))
  let v (g : G) (x : X) : ℝ :=
    (∏ i, feature (g.1 i) (a x i)) * (∏ j, feature5 (g.2 j) (b x j))
  let D := theta ^ Fintype.card I * Real.sqrt 5 ^ Fintype.card J
  have dot (x y : X) : ∑ g : G, v g x * v g y = if x=y then D else 0 := by
    have mul :
        (∏ i, ∑ s, feature s (a x i) * feature s (a y i)) *
        (∏ j, ∑ s, feature5 s (b x j) * feature5 s (b y j)) =
        ∑ g : G, v g x * v g y := by
      rw [Fintype.prod_sum,Fintype.prod_sum,sum_mul,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      simp only [v,prod_mul_distrib]
      ring
    rw [←mul]
    split
    next eq =>
      subst y
      simp_rw [gram7 _ _ (Or.inl rfl),gram5 _ _ (Or.inl rfl),if_true]
      simp [D]
    next ne =>
      by_cases raw : ∀ i, small (a y i-a x i)
      · obtain ⟨j,hj⟩ := not_forall.mp (fun h => ne (sep _ _ raw h))
        have z := gram5 _ _ (Or.inr hj)
        rw [if_neg (fun e => hj (Or.inl e))] at z
        rw [prod_eq_zero (mem_univ j) z,mul_zero]
      · obtain ⟨i,hi⟩ := not_forall.mp raw
        have z := gram7 _ _ (Or.inr hi)
        rw [if_neg (fun e => hi (by rw [e,sub_self]; exact Or.inl rfl))] at z
        rw [prod_eq_zero (mem_univ i) z,zero_mul]
  have mass : (∑ g : G, (∑ x, v g x)^2) = (Fintype.card X:ℝ)*D := by
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    have swap (x : X) : (∑ g : G, ∑ y, v g x * v g y) = ∑ y, ∑ g : G, v g x * v g y := sum_comm
    simp_rw [swap,dot]
    simp
  let o : G := (fun _ => origin, fun _ => none)
  have lo := single_le_sum (s:=univ) (f:=fun g : G => (∑ x, v g x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ o)
  have one (x : X) : v o x = 1 := by
    simp [v,o,feature5]
    exact prod_eq_one fun i _ => origin_feature (a x i)
  simp_rw [one] at lo
  rw [mass] at lo
  have pos : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,pow_two] at lo
  exact (mul_le_mul_iff_right₀ pos).mp lo

def slab (B : Finset (Fin n)) : Finset (W n) :=
  Fintype.piFinset fun i => if i ∈ B then {0,1} else (univ : Finset L)

theorem slab_size (B : Finset (Fin n)) : (slab B).card = 2^B.card * 7^(n-B.card) := by
  rw [slab,Fintype.card_piFinset]
  have sz (i : Fin n) : (if i ∈ B then ({0,1}:Finset L) else univ).card =
      if i ∈ B then 2 else 7 := by split <;> decide
  simp_rw [sz]
  simp [prod_ite,filter_notMem_eq_sdiff,card_sdiff_of_subset]

theorem slab_mem {B : Finset (Fin n)} {x : W n} (h : x ∈ slab B) : confined B x := by
  intro i hi
  have a := Fintype.mem_piFinset.mp h i
  simpa [hi] using a

def ZeroError {m : ℕ} (F : W n → W m) :=
  ∀ x y, step (y-x) → step (F y-F x) → x=y

/-- The coordinates with nonzero degree are confined to adjacent pairs.
Every selected flat check can then be replaced by a pentagon. -/
theorem flat_bound {m : ℕ} (F : W n → W m) (ok : ZeroError F) (S : Finset (Fin m))
    (flat : ∀ j ∈ S, Flat (fun x => F x j)) :
    ∃ b : ℕ, b ≤ n ∧ b ≤ 3*S.card ∧
      (2:ℝ)^b * 7^(n-b) ≤ theta^(n-b+(m-S.card)) * Real.sqrt 5 ^ S.card := by
  classical
  let B := S.biUnion fun j => winding (fun x => F x j)
  have bound : B.card ≤ 3*S.card := by
    calc
      B.card ≤ ∑ j ∈ S, (winding (fun x => F x j)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, 3 := sum_le_sum fun j hj => sparse (flat j hj)
      _ = _ := by simp [mul_comm]
  refine ⟨B.card, by simpa using card_le_card (subset_univ B), bound, ?_⟩
  let X := ↥(slab B)
  let I := ↥(univ \ B) ⊕ ↥(univ \ S)
  have pos : 0 < (slab B).card := by rw [slab_size]; positivity
  let _ : Nonempty X := (card_pos.mp pos).to_subtype
  choose g hg using fun j : ↥S => lift_check (flat j.val j.property)
  let a : X → I → L := fun x =>
    Sum.elim (fun i => x.val i.val) (fun j => F x.val j.val)
  let c : X → ↥S → ZMod 5 := fun x j => g j x.val
  have onB (x : X) (j : ↥S) : confined (winding fun z => F z j.val) x.val :=
    fun i hi => slab_mem x.property i (mem_biUnion.mpr ⟨j.val,j.property,hi⟩)
  have sep (x y : X) (ha : ∀ i, small (a y i - a x i)) (hc : ∀ j, pNear (c x j) (c y j)) :
      x=y := by
    have raw : step (y.val-x.val) := by
      intro i
      by_cases h : i ∈ B
      · have shortPair : ∀ a b : L, (a=0 ∨ a=1) → (b=0 ∨ b=1) → small (b-a) := by
          unfold small; decide +kernel
        exact shortPair _ _ (slab_mem x.property i h) (slab_mem y.property i h)
      · exact ha (.inl ⟨i,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩)
    apply Subtype.ext
    apply ok _ _ raw
    intro j
    by_cases h : j ∈ S
    · exact hg ⟨j,h⟩ _ _ (onB x _) (onB y _) raw (hc ⟨j,h⟩)
    · exact ha (.inr ⟨j,mem_sdiff.mpr ⟨mem_univ j,h⟩⟩)
  have h := mixed_bound a c sep
  simpa [X,I,Fintype.card_sum,card_sdiff_of_subset,slab_size] using h

set_option maxRecDepth 16384 in
theorem cutoff : (5:ℝ)*theta^12204 < 2^6*7^7520 := by
  apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ theta_window.2 theta_pos.le
    (by decide : (12204:ℕ) ≠ 0)) (by norm_num : (0:ℝ)<5)).trans
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact_mod_cast (show 5*33176673^12204 < 2^6*7^7520*10000000^12204 by decide +kernel)

theorem budget {b q t : ℕ} (ht : 0<t) (hb : b ≤ 53*t) (hq : q ≤ 33*t)
    (sparseB : b ≤ 3*q)
    (bound : (2:ℝ)^b * 7^(53*t-b) ≤ theta^(53*t-b+(33*t-q)) * Real.sqrt 5 ^ q) :
    71*q < t := by
  have th := theta_pos
  have hd : (7:ℝ)^53 < theta^86 := by
    apply lt_trans _ (pow_lt_pow_left₀ theta_window.1 (by norm_num) (by decide : (86:ℕ) ≠ 0))
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 7^53*1000000^86 < 3317667^86 by decide +kernel)
  have he : (2:ℝ)*theta < 7 := by linarith only [theta_window.2]
  have ls := Real.log_le_log (by positivity) bound
  have lc := Real.log_lt_log (by positivity : (0:ℝ)<5*theta^12204) cutoff
  have ld := Real.log_lt_log (by positivity) hd
  have le := Real.log_lt_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at ls lc
  rw [Real.log_mul (by positivity) (by positivity)] at le
  simp only [Real.log_pow,Real.log_sqrt (by norm_num : (0:ℝ) ≤ 5),Nat.cast_add,
    Nat.cast_sub hb,Nat.cast_sub hq,Nat.cast_mul,Nat.cast_ofNat] at ls lc ld
  have cost : 0 ≤ Real.log 7 - Real.log 2 - Real.log theta := by linarith only [le]
  have gap : 0 ≤ 86*Real.log theta - 53*Real.log 7 := by linarith only [ld]
  have margin : 71*(86*Real.log theta-53*Real.log 7) <
      4*Real.log theta + 3*Real.log 2 - 3*Real.log 7 - Real.log 5/2 := by linarith only [lc]
  by_contra! bad
  have h : (t:ℝ) ≤ 71*q := by exact_mod_cast bad
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have r : (b:ℝ) ≤ 3*q := by exact_mod_cast sparseB
  linarith only [ls, mul_le_mul_of_nonneg_right h gap, mul_le_mul_of_nonneg_right r cost,
    mul_lt_mul_of_pos_left margin qpos]

/-- In a hypothetical code at the proposed systematic rate, fewer than
one check per 71 units can have zero winding on every near triangle. -/
theorem flat_checks {t : ℕ} (ht : 0<t) (F : W (53*t) → W (33*t)) (ok : ZeroError F)
    (S : Finset (Fin (33*t))) (flat : ∀ j ∈ S, Flat (fun x => F x j)) :
    71*S.card < t := by
  obtain ⟨b,hb,hs,count⟩ := flat_bound F ok S flat
  have hq : S.card ≤ 33*t := by simpa using card_le_card (subset_univ S)
  exact budget ht hb hq hs count

/-- At the first 71 scales every single check must exhibit an actual turn. -/
theorem every_check_turns {t : ℕ} (ht : 0<t) (low : t ≤ 71)
    (F : W (53*t) → W (33*t)) (ok : ZeroError F) (j : Fin (33*t)) :
    ∃ x u v, step u ∧ step v ∧ step (u+v) ∧
      inc (fun z => F z j) x u + inc (fun z => F z j) (x+u) v ≠
        inc (fun z => F z j) x (u+v) := by
  by_contra! h
  have f : Flat (fun z => F z j) := h
  have budgetJ := flat_checks ht F ok {j} (by simpa using f)
  simp only [card_singleton,mul_one] at budgetJ
  exact low.not_gt budgetJ

/-- The seven-vertex cycle admits a walk into the pentagon. A pair
of such walks separates adjacent grid squares with five colours. -/
def fold5 (a : L) : ZMod 5 := a.val
def paint (a b : L) := fold5 a + 2 * fold5 b

theorem paint_separates (a b c d : L) (ha : small (c-a)) (hb : small (d-b))
    (eq : paint a b = paint c d) : a=c ∧ b=d := by
  have one : ∀ x y : L, small (y-x) → pNear (fold5 x) (fold5 y) ∧
      (fold5 x=fold5 y → x=y) := by unfold small pNear; decide +kernel
  have two : ∀ a b c d : ZMod 5, pNear a c → pNear b d → a+2*b=c+2*d →
      a=c ∧ b=d := by unfold pNear; decide +kernel
  obtain ⟨p,q⟩ := two _ _ _ _ (one _ _ ha).1 (one _ _ hb).1 eq
  exact ⟨(one _ _ ha).2 p,(one _ _ hb).2 q⟩

def palette (key : Bool) (j : ZMod 5) : L × L :=
  match key, j.val with
  | false,0 => (0,0)
  | false,1 => (6,5)
  | false,2 => (6,3)
  | false,3 => (5,1)
  | false,_ => (4,6)
  | true,0 => (4,4)
  | true,1 => (3,2)
  | true,2 => (2,6)
  | true,3 => (2,4)
  | true,_ => (1,2)

/-- Counterexample to a forced collision with two unrestricted suffix checks. -/
theorem two_inputs (i j : Bool) (a b c d : L) (ha : small (c-a)) (hb : small (d-b))
    (hx : small ((palette j (paint c d)).1-(palette i (paint a b)).1))
    (hy : small ((palette j (paint c d)).2-(palette i (paint a b)).2)) :
    i=j ∧ a=c ∧ b=d := by
  have sep : ∀ i j u v, small ((palette j v).1-(palette i u).1) →
      small ((palette j v).2-(palette i u).2) → i=j ∧ u=v := by
    unfold small
    decide +kernel
  obtain ⟨key,col⟩ := sep _ _ _ _ hx hy
  exact ⟨key,paint_separates a b c d ha hb col⟩

end SevenCycle.WindingChecks

#print axioms SevenCycle.WindingChecks.short_bound
#print axioms SevenCycle.WindingChecks.short_cast
#print axioms SevenCycle.WindingChecks.small_neg
#print axioms SevenCycle.WindingChecks.axis_step
#print axioms SevenCycle.WindingChecks.square
#print axioms SevenCycle.WindingChecks.transport_add
#print axioms SevenCycle.WindingChecks.transport_all
#print axioms SevenCycle.WindingChecks.volume_pos
#print axioms SevenCycle.WindingChecks.potential
#print axioms SevenCycle.WindingChecks.axis_multiple
#print axioms SevenCycle.WindingChecks.total_add
#print axioms SevenCycle.WindingChecks.total_zero
#print axioms SevenCycle.WindingChecks.total_one
#print axioms SevenCycle.WindingChecks.total_formula
#print axioms SevenCycle.WindingChecks.sparse
#print axioms SevenCycle.WindingChecks.lift_check
#print axioms SevenCycle.WindingChecks.gram7
#print axioms SevenCycle.WindingChecks.gram5
#print axioms SevenCycle.WindingChecks.mixed_bound
#print axioms SevenCycle.WindingChecks.slab_size
#print axioms SevenCycle.WindingChecks.slab_mem
#print axioms SevenCycle.WindingChecks.flat_bound
#print axioms SevenCycle.WindingChecks.cutoff
#print axioms SevenCycle.WindingChecks.budget
#print axioms SevenCycle.WindingChecks.flat_checks
#print axioms SevenCycle.WindingChecks.every_check_turns
#print axioms SevenCycle.WindingChecks.paint_separates
#print axioms SevenCycle.WindingChecks.two_inputs
