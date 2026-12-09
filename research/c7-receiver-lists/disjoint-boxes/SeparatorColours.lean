import ReceiverLists

namespace SevenCycle.SeparatorColours
open Finset SevenCycle.ReceiverLists
open SevenCycleFourier (theta theta_pos)
open scoped BigOperators

/-- Every distinct close pair of messages in C is assigned at least one distinguishing check.
An assignment can depend on both complete messages. -/
def Allocation {d m : ℕ} (C : Finset (Word d)) (F : Word d → Word m)
    (E : Fin m → Word d → Word d → Prop) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → wn x y → ∃ j, E j x y) ∧
  (∀ j x y, E j x y → ¬near (F x j) (F y j))

/-- Replace the checks in S by L colours on any message set on which their allocated
edges are properly coloured. Other checks keep their ordinary seven-cycle outputs. -/
theorem subset_colour_bound {d m L : ℕ} {C : Finset (Word d)} {F : Word d → Word m}
    {E : Fin m → Word d → Word d → Prop} (alloc : Allocation C F E)
    (S : Finset (Fin m)) (U : Finset (Word d)) (sub : U ⊆ C)
    (label : Fin m → Word d → Fin L)
    (proper : ∀ j ∈ S, ∀ x ∈ U, ∀ y ∈ U, E j x y → label j x ≠ label j y) :
    (U.card : ℝ) ≤ (L:ℝ)^S.card * theta^(d+(m-S.card)) := by
  classical
  let J := univ \ S
  let key (x : Word d) (j : ↥S) := label j.val x
  let fiber (b : ↥S → Fin L) := U.filter fun x => key x = b
  have each (b : ↥S → Fin L) : ((fiber b).card:ℝ) ≤ theta^(d+J.card) := by
    apply projected_class F J
    intro x hx y hy ne hnear
    obtain ⟨hxU,hxKey⟩ := mem_filter.mp hx
    obtain ⟨hyU,hyKey⟩ := mem_filter.mp hy
    obtain ⟨j,edge⟩ := alloc.1 _ (sub hxU) _ (sub hyU) ne hnear.1
    by_cases hj : j ∈ S
    · exact proper j hj _ hxU _ hyU edge (congrFun (hxKey.trans hyKey.symm) ⟨j,hj⟩)
    · exact alloc.2 j x y edge (hnear.2 j (mem_sdiff.mpr ⟨mem_univ _,hj⟩))
  have count := card_eq_sum_card_fiberwise (s:=U) (t:=univ) (f:=key) (fun x _ => mem_univ _)
  have cast : (U.card:ℝ) = ∑ b : ↥S → Fin L, ((fiber b).card:ℝ) := by exact_mod_cast count
  rw [cast]
  calc _ ≤ ∑ _b : ↥S → Fin L, theta^(d+J.card) := sum_le_sum (fun b _ => each b)
       _ = _ := by simp [J,card_sdiff_of_subset (subset_univ S)]

/-- The lists of checks on which a colouring is proper may vary with the message. -/
theorem partial_colour_moment {d m L : ℕ} {C : Finset (Word d)} {F : Word d → Word m}
    {E : Fin m → Word d → Word d → Prop} (alloc : Allocation C F E)
    (hits : Word d → Finset (Fin m)) (label : Fin m → Word d → Fin L)
    (proper : ∀ j, ∀ x ∈ C, ∀ y ∈ C, j ∈ hits x → j ∈ hits y → E j x y →
      label j x ≠ label j y) {z : ℝ} (hz : 0 ≤ z) :
    (∑ x ∈ C, (1+z)^(hits x).card) ≤ theta^d * (theta+L*z)^m := by
  classical
  let allS := (univ : Finset (Fin m)).powerset
  let U (S : Finset (Fin m)) := C.filter fun x => S ⊆ hits x
  have cap (S : Finset (Fin m)) : ((U S).card:ℝ) ≤ (L:ℝ)^S.card*theta^(d+(m-S.card)) := by
    apply subset_colour_bound alloc S (U S) (filter_subset _ _) label
    intro j hj x hx y hy edge
    exact proper j x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      ((mem_filter.mp hx).2 hj) ((mem_filter.mp hy).2 hj) edge
  have expand (x : Word d) : (1+z)^(hits x).card =
      ∑ S ∈ allS, if S ⊆ hits x then z^S.card else 0 := by
    have cut : allS.filter (fun S => S ⊆ hits x) = (hits x).powerset := by
      ext S
      simp [allS]
    rw [←sum_filter,cut,←prod_const (1+z),prod_one_add]
    simp
  simp_rw [expand]
  rw [sum_comm]
  have rearrange (S : Finset (Fin m)) :
      (∑ x ∈ C, if S ⊆ hits x then z^S.card else 0) = ((U S).card:ℝ)*z^S.card := by
    rw [←sum_filter]
    simp [U]
  simp_rw [rearrange]
  calc _ ≤ ∑ S ∈ allS, ((L:ℝ)^S.card*theta^(d+(m-S.card)))*z^S.card :=
         sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (cap S) (pow_nonneg hz _)
       _ = theta^d * ∑ S ∈ allS, ((L:ℝ)*z)^S.card*theta^(m-S.card) := by
         rw [mul_sum]
         apply sum_congr rfl
         intro S _
         rw [pow_add,mul_pow]
         ring
       _ = _ := by
         have h := Finset.sum_pow_mul_eq_add_pow ((L:ℝ)*z) theta (univ : Finset (Fin m))
         simpa [allS,add_comm] using congrArg (fun a : ℝ => theta^d*a) h

theorem theta_window : (3317667/1000000:ℝ) < theta ∧ theta < (33176673/10000000:ℝ) := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have h3 : 3≤theta := by linarith only [SevenCycleDual.theta_interval.1]
  constructor
  · by_contra! h
    let b : ℝ := 3317667/1000000
    have nonneg : 0 ≤ theta^2+theta*b+b^2+7*(theta+b)-49 := by
      dsimp [b]; nlinarith only [sq_nonneg (theta-3),h3]
    have prod := mul_nonneg (sub_nonneg.mpr h) nonneg
    dsimp [b] at prod
    nlinarith only [cubic,prod]
  · by_contra! h
    let b : ℝ := 33176673/10000000
    have nonneg : 0 ≤ theta^2+theta*b+b^2+7*(theta+b)-49 := by
      dsimp [b]; nlinarith only [sq_nonneg (theta-3),h3]
    have prod := mul_nonneg (sub_nonneg.mpr h) nonneg
    dsimp [b] at prod
    nlinarith only [cubic,prod]

set_option maxRecDepth 8192 in
/-- Exact comparisons on either side of the first possible one-trit scale. -/
theorem trit_boundary : (3:ℝ)*theta^2579 < 7^1590 ∧ (7:ℝ)^1643 < 3*theta^2665 := by
  obtain ⟨low,up⟩ := theta_window
  constructor
  · apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ up theta_pos.le (by decide : (2579:ℕ) ≠ 0))
      (by norm_num : (0:ℝ)<3)).trans
    rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact_mod_cast (show 3*33176673^2579 < 7^1590*10000000^2579 by decide +kernel)
  · apply lt_trans _ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ low (by norm_num) (by decide : (2665:ℕ) ≠ 0))
      (by norm_num : (0:ℝ)<3))
    rw [div_pow]
    rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 7^1643*1000000^2665 < 3*3317667^2665 by decide +kernel)

/-- A full systematic encoder at the submission rate cannot pay for one ternary
check per thirty units, even when the check pairs are assigned after seeing the code. -/
theorem ternary_budget {t q r : ℕ} (ht : 0<t) (length : q+r=86*t)
    (size : (7:ℝ)^(53*t) ≤ 3^q*theta^r) : 30*q < t := by
  have htheta := theta_pos
  have hsize := Real.log_le_log (by positivity) size
  have hedge := Real.log_lt_log (by positivity : (0:ℝ)<3*theta^2579) trit_boundary.1
  rw [Real.log_mul (by positivity) (by positivity)] at hsize hedge
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hsize hedge
  have hlength : (q:ℝ)+r=86*t := by exact_mod_cast length
  have cap : (q:ℝ)*(Real.log theta-Real.log 3) ≤ t*(86*Real.log theta-53*Real.log 7) := by
    nlinarith only [hsize,congrArg (fun a : ℝ => a*Real.log theta) hlength]
  have margin : 30*(86*Real.log theta-53*Real.log 7) < Real.log theta-Real.log 3 := by
    linarith only [hedge]
  have gain : 0 < Real.log theta-Real.log 3 := sub_pos.mpr (Real.log_lt_log (by norm_num)
    (by linarith only [theta_window.1]))
  by_contra! bad
  have hb : (t:ℝ) ≤ 30*q := by exact_mod_cast bad
  nlinarith only [cap,mul_lt_mul_of_pos_left margin (by exact_mod_cast ht : (0:ℝ)<t),
    mul_le_mul_of_nonneg_right hb gain.le]

theorem full_three_colour_budget {t : ℕ} (ht : 0<t) (F : Word (53*t) → Word (33*t))
    (E : Fin (33*t) → Word (53*t) → Word (53*t) → Prop) (alloc : Allocation univ F E)
    (S : Finset (Fin (33*t))) (label : Fin (33*t) → Word (53*t) → Fin 3)
    (proper : ∀ j ∈ S, ∀ x y, E j x y → label j x ≠ label j y) : 30*S.card < t := by
  classical
  have bound := subset_colour_bound alloc S univ (Subset.rfl) label
    (fun j hj x _ y _ h => proper j hj x y h)
  have count : S.card ≤ 33*t := by simpa using card_le_card (subset_univ S)
  apply ternary_budget (q:=S.card) (r:=53*t+(33*t-S.card)) ht (by omega)
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using bound

def starLetter (center s : Fin 7) : Fin 7 :=
  if s=center then 0 else if near center s then 2 else 1

def coreRaw (s : Fin 7) : Word 4 :=
  ![starLetter 0 s, starLetter 2 s, starLetter 4 s, starLetter 6 s]

/-- The seven raw patterns realize precisely the complementary cycle on distinct symbols. -/
theorem core_raw_relation : ∀ a b : Fin 7, wn (coreRaw a) (coreRaw b) ↔ a=b ∨ ¬near a b := by
  decide +kernel

/-- A certificate at seven messages is preserved by every allocation, including one chosen
after seeing all the check functions. -/
theorem private_core_forced {d m : ℕ} {C : Finset (Word d)} {F : Word d → Word m}
    {E : Fin m → Word d → Word d → Prop} (alloc : Allocation C F E) (j : Fin m)
    (v : Fin 7 → Word d) (inside : ∀ a, v a ∈ C) (at_j : ∀ a, F (v a) j = a)
    (raw : ∀ a b, ¬near a b → wn (v a) (v b))
    (others : ∀ a b i, i≠j → near (F (v a) i) (F (v b) i)) :
    ∀ a b, ¬near a b → E j (v a) (v b) := by
  intro a b far
  have ne : v a≠v b := by
    intro h
    exact far (Or.inl ((at_j a).symm.trans ((congrArg (fun x => F x j) h).trans (at_j b))))
  obtain ⟨i,hi⟩ := alloc.1 _ (inside a) _ (inside b) ne (raw a b far)
  by_cases eq : i=j
  · simpa [eq] using hi
  · exact (alloc.2 _ _ _ hi (others a b i eq)).elim

def install {d m : ℕ} (P : Finset (Word d)) (base : Word d → Word m)
    (special : Word d → Word (m+2)) (x : Word d) : Word (m+2) :=
  if x ∈ P then special x else Fin.append (base x) (fun _ : Fin 2 => 0)

/-- Two ordinary check sites protect the whole modification, including a patch aimed at
either one of the two sites. Only one of the two marker values has to separate from zero. -/
theorem install_safe {d m : ℕ} (P : Finset (Word d)) (base : Word d → Word m)
    (special : Word d → Word (m+2))
    (old : ∀ x y, wn x y → wn (base x) (base y) → x=y)
    (patches : ∀ x ∈ P, ∀ y ∈ P, wn x y → wn (special x) (special y) → x=y)
    (mark : ∀ x ∈ P, ∃ i : Fin 2, ¬near (special x (Fin.natAdd m i)) 0) :
    ∀ x y, wn x y → wn (install P base special x) (install P base special y) → x=y := by
  intro x y close outputs
  have sym : ∀ a b : Fin 7, near a b → near b a := by decide +kernel
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
  · exact patches x hx y hy close (by simpa [install,hx,hy] using outputs)
  · obtain ⟨i,hi⟩ := mark x hx
    exact (hi (by simpa [install,hx,hy] using outputs (Fin.natAdd m i))).elim
  · obtain ⟨i,hi⟩ := mark y hy
    exact (hi (sym _ _ (by simpa [install,hx,hy] using outputs (Fin.natAdd m i)))).elim
  · exact old x y close (fun i => by simpa [install,hx,hy] using outputs (Fin.castAdd 2 i))

/-- Exact finite translate-cover criterion. The strict inequality makes the average
number of uncovered points less than one. -/
theorem translate_cover {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k : ℕ)
    (enough : Fintype.card G*(Fintype.card G-A.card)^k < (Fintype.card G)^k) :
    ∃ f : Fin k → G, ∀ x : G, ∃ i, x-f i ∈ A := by
  classical
  let misses (f : Fin k → G) (x : G) := ∀ i, x-f i ∉ A
  have many (x : G) : (univ.filter fun f : Fin k → G => misses f x).card =
      (Fintype.card G-A.card)^k := by
    let flip : G ≃ G := ⟨fun y => x-y, fun y => x-y, fun y => sub_sub_cancel x y,
      fun y => sub_sub_cancel x y⟩
    let outside := (univ \ A).map flip.toEmbedding
    have mem (y : G) : y ∈ outside ↔ x-y ∉ A := by
      simp [outside,flip]
    have eq : (univ.filter fun f : Fin k → G => misses f x) =
        Fintype.piFinset (fun _ : Fin k => outside) := by
      ext f
      simp [misses,Fintype.mem_piFinset,mem]
    rw [eq,Fintype.card_piFinset]
    simp [outside,card_sdiff_of_subset (subset_univ A)]
  have total := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=(univ : Finset (Fin k → G))) (t:=(univ : Finset G)) misses
  simp only [bipartiteAbove,bipartiteBelow,many,sum_const,card_univ,smul_eq_mul] at total
  by_contra! no
  have positive (f : Fin k → G) : 1 ≤ (univ.filter (misses f)).card := by
    obtain ⟨x,hx⟩ := no f
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  apply (not_le_of_gt enough)
  calc _ = ∑ _f : Fin k → G, (1:ℕ) := by simp
       _ ≤ ∑ f : Fin k → G, (univ.filter fun x => misses f x).card := sum_le_sum fun f _ => positive f
       _ = _ := total

/-- A cover by translates of A with one distinguishable output word per translate
encodes every raw word, also when some output positions are noiseless trits. -/
theorem systematic_palette {d r s k : ℕ} (A : Finset (Word d))
    (independent : ∀ x ∈ A, ∀ y ∈ A, wn x y → x=y)
    (f : Fin k → Word d) (cover : ∀ x, ∃ i, x-f i ∈ A)
    (out : Fin k → Word r) (trit : Fin k → Fin s → Fin 3)
    (separate : ∀ i j, wn (out i) (out j) → trit i=trit j → i=j) :
    ∃ F : Word d → Word r, ∃ T : Word d → Fin s → Fin 3,
      ∀ x y, wn x y → wn (F x) (F y) → T x=T y → x=y := by
  classical
  choose ix hi using cover
  refine ⟨fun x => out (ix x),fun x => trit (ix x),?_⟩
  intro x y raw check eq
  have same := separate _ _ check eq
  have shift : ∀ a b c : Fin 7, near a b → near (a-c) (b-c) := by decide +kernel
  have raw' : wn (x-f (ix x)) (y-f (ix x)) := fun j => shift _ _ _ (raw j)
  have hy : y-f (ix x) ∈ A := by rw [same]; exact hi y
  exact sub_left_inj.mp (independent _ (hi x) _ hy raw')

/-- Realize an arbitrary simple graph as the raw near relation on specified messages.
One coordinate per vertex suffices. -/
def graphRaw {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (x z : V) : Fin 7 :=
  if z=x then 0 else if R x z then 1 else 2

theorem graphRaw_near_iff {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ a b, R a b → R b a) {x y : V} (ne : x≠y) :
    (∀ z, near (graphRaw R x z) (graphRaw R y z)) ↔ R x y := by
  constructor
  · intro h
    by_contra hxy
    have hyx : ¬R y x := fun h => hxy (sym _ _ h)
    have bad : ¬near (0:Fin 7) 2 := by decide
    exact bad (by simpa [graphRaw,ne,hyx] using h x)
  · intro h z
    have hyx := sym _ _ h
    by_cases hx : z=x
    · subst z
      simpa [graphRaw,ne,hyx] using (show near (0:Fin 7) 1 by decide)
    by_cases hy : z=y
    · subst z
      simpa [graphRaw,ne.symm,h] using (show near (1:Fin 7) 0 by decide)
    by_cases rx : R x z <;> by_cases ry : R y z <;> simp [graphRaw,hx,hy,rx,ry] <;> decide

open SimpleGraph OMA.S_itp_shannon_capacity_c7

def PaletteFormat (d r s : ℕ) : Prop :=
  ∃ F : Word d → Word r, ∃ T : Word d → Fin s → Fin 3,
    (∀ x y, wn (F x) (F y) → F x=F y) ∧
    ∀ x y, wn x y → wn (F x) (F y) → T x=T y → x=y

private theorem raw_inj {d} {A : Finset (Word d)} (ind : (strongPow (cycleGraph 7) d).IsIndepSet (A:Set _))
    {x y} (hx : x∈A) (hy : y∈A) (close : wn x y) : x=y := by
  by_contra ne
  have cycle : ∀ a b : Fin 7, near a b → a=b ∨ (cycleGraph 7).Adj a b := by decide +kernel
  exact ind hx hy ne ⟨ne,fun i => cycle _ _ (close i)⟩

theorem cover_by_mass {N A K : ℕ} (hN : 0<N) (hA : A≤N)
    (mass : Real.log (N:ℝ) < (K:ℝ)*A/N) : N*(N-A)^K<N^K := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have sub : ((N-A : ℕ):ℝ)=(N:ℝ)-A := Nat.cast_sub hA
  have factor : ((N-A:ℕ):ℝ)/N ≤ Real.exp (-((A:ℝ)/N)) := by
    have he := Real.add_one_le_exp (-((A:ℝ)/N))
    rw [sub,sub_div,div_self hn.ne']
    linarith
  have ev : (N:ℝ)*(((N-A:ℕ):ℝ)/N)^K < 1 := by
    calc _ ≤ (N:ℝ)*Real.exp (-((A:ℝ)/N))^K := mul_le_mul_of_nonneg_left
             (pow_le_pow_left₀ (by positivity) factor K) hn.le
         _ = Real.exp (Real.log (N:ℝ)+(K:ℝ)*(-((A:ℝ)/N))) := by
             rw [Real.exp_add,Real.exp_log hn,Real.exp_nat_mul]
         _ < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith only [mass,
             show (K:ℝ)*(-((A:ℝ)/N))= -((K:ℝ)*A/N) by ring])
         _ = 1 := Real.exp_zero
  rw [div_pow,←mul_div_assoc,div_lt_one (pow_pos hn _)] at ev
  exact_mod_cast ev

theorem palette_from_sets {d r s : ℕ} (A : Finset (Word d)) (P : Finset (Word r))
    (hA : (strongPow (cycleGraph 7) d).IsIndepSet (A:Set _))
    (hP : (strongPow (cycleGraph 7) r).IsIndepSet (P:Set _))
    (mass : Real.log ((7:ℝ)^d) < ((P.card:ℝ)*3^s)*A.card/7^d) : PaletteFormat d r s := by
  classical
  let K := P.card*3^s
  have count : Fintype.card (Word d)=7^d := by simp [Word]
  have criterion := cover_by_mass (N:=7^d) (A:=A.card) (K:=K) (by positivity)
    (by simpa only [←count,card_univ] using card_le_univ A)
    (by simpa only [K,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using mass)
  obtain ⟨f,cover⟩ := translate_cover A K (by simpa only [count] using criterion)
  choose ix hi using cover
  let e : Fin K ≃ ↥P × (Fin s → Fin 3) := Fintype.equivOfCardEq (by simp [K])
  refine ⟨fun x => (e (ix x)).1.val,fun x => (e (ix x)).2,?_,?_⟩
  · intro x y close
    exact raw_inj hP (e (ix x)).1.property (e (ix y)).1.property close
  · intro x y close checks trits
    have same : ix x=ix y := e.injective (Prod.ext
      (Subtype.ext (raw_inj hP (e (ix x)).1.property (e (ix y)).1.property checks)) trits)
    have shift : ∀ a b c : Fin 7, near a b → near (a-c) (b-c) := by decide +kernel
    have hy : y-f (ix x) ∈ A := by rw [same]; exact hi y
    exact sub_left_inj.mp (raw_inj hA (hi x) hy (fun j => shift _ _ _ (close j)))

private theorem seed_product {n} (C : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C:Set _)) (a k : ℕ) :
    ∃ P : Finset (Word (a*(n*k))), (strongPow (cycleGraph 7) (a*(n*k))).IsIndepSet (P:Set _) ∧
      P.card=C.card^(a*k) := by
  obtain ⟨P,hP,size,_⟩ := OMA.R_itp_shannon_capacity_c7_R2.tensor_code (a*k) C ind
  rw [show a*(n*k)=a*k*n by ring]
  exact ⟨P,hP,size⟩

/-- Every single ordinary code above the one-trit threshold generates full systematic
encoders with an independent ordinary palette at arbitrarily large multiples of its width. -/
theorem hybrid_from_seed {n : ℕ} (hn : 0<n) (C : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C:Set _))
    (excess : 7^(1643*n)<3^n*C.card^2665) (lower : ℕ) :
    ∃ s ≥ lower, 0<s ∧ PaletteFormat (1643*s) (1022*s) s := by
  let N : ℝ := 7^(1643*n)
  let V : ℝ := 3^n*(C.card:ℝ)^2665
  have np : 0<N := by dsimp [N]; positivity
  have bigger : N<V := by dsimp only [N,V]; exact_mod_cast excess
  have ratio : 1<V/N := (one_lt_div np).mpr bigger
  have logN : 0<Real.log N := Real.log_pos (by dsimp [N]; exact one_lt_pow₀ (by norm_num) (by omega))
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 1 ratio).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/Real.log N))
  obtain ⟨k,small,hk⟩ := (ev.and (Filter.eventually_ge_atTop (lower+1))).exists
  change (k:ℝ)^1/(V/N)^k < 1/Real.log N at small
  have budget := (div_lt_div_iff₀ (pow_pos (by linarith only [ratio]) _) logN).mp small
  simp only [pow_one,one_mul,div_pow] at budget
  obtain ⟨A,hA,sa⟩ := seed_product C ind 1643 k
  obtain ⟨P,hP,sp⟩ := seed_product C ind 1022 k
  have dims : 1643*(n*k)=(1643*n)*k := by ring
  have numerator : ((P.card:ℝ)*3^(n*k))*A.card=V^k := by
    rw [sa,sp,Nat.cast_pow,Nat.cast_pow]
    simp only [V,mul_pow,←pow_mul]
    rw [mul_comm ((C.card:ℝ)^(1022*k)),mul_assoc,←pow_add]
    congr 2
    ring
  refine ⟨n*k,by nlinarith, Nat.mul_pos hn (by omega),palette_from_sets A P hA hP ?_⟩
  rw [numerator,dims,pow_mul,Real.log_pow]
  exact budget

/-- Open hypothesis on full systematic encoders with an independent ordinary output palette. -/
def NoHybrid31 : Prop := ∀ s : ℕ, 0<s → ¬PaletteFormat (1643*s) (1022*s) s

private noncomputable def upper : ℝ := 3317666/1000000

set_option maxRecDepth 8192 in
private theorem numeric_bound : (7:ℝ)^1643 ≤ 3*upper^2665 := by
  rw [upper,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast (show 7^1643*1000000^2665 ≤ 3*3317666^2665 by decide +kernel)

theorem bound_of_no_hybrid (obs : NoHybrid31) {n : ℕ} (hn : 0<n) (C : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C:Set _)) : (C.card:ℝ) ≤ upper^n := by
  have count : 3^n*C.card^2665 ≤ 7^(1643*n) := by
    by_contra! excess
    obtain ⟨s,_,hs,hybrid⟩ := hybrid_from_seed hn C ind excess 0
    exact obs s hs hybrid
  have realCount : (3:ℝ)^n*(C.card:ℝ)^2665 ≤ 7^(1643*n) := by exact_mod_cast count
  have numeric := pow_le_pow_left₀ (by positivity) numeric_bound n
  rw [mul_pow,←pow_mul,←pow_mul] at numeric
  have reduced : (C.card:ℝ)^2665 ≤ upper^(2665*n) :=
    le_of_mul_le_mul_left (realCount.trans numeric) (by positivity : (0:ℝ)<3^n)
  rw [Nat.mul_comm 2665 n,pow_mul] at reduced
  by_contra! greater
  exact (not_lt_of_ge reduced) (pow_lt_pow_left₀ greater
    (pow_nonneg (by norm_num [upper]) _) (by decide : (2665:ℕ)≠0))

theorem upstream_of_no_hybrid (obs : NoHybrid31) : OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  refine ⟨upper,by norm_num [upper],?_,fun J => ⟨J,le_rfl,fun C ind _ => ?_⟩⟩
  · change upper<theta
    exact (by norm_num [upper] : upper<(3317667/1000000:ℝ)).trans theta_window.1
  · exact bound_of_no_hybrid obs (Nat.mul_pos (by decide) (Nat.factorial_pos J)) C ind

theorem strict_gap_of_no_hybrid (obs : NoHybrid31) :
    shannonCapacity (cycleGraph 7)<lovaszThetaOddCycle 7 := by
  have cap : shannonCapacity (cycleGraph 7) ≤ upper := by
    apply ciSup_le
    intro i
    let G := strongPow (cycleGraph 7) (i+1)
    obtain ⟨C,hm⟩ := G.maximumIndepSet_exists
    have size := maximumIndepSet_card_eq_indepNum C hm
    have bound := bound_of_no_hybrid obs (Nat.succ_pos i) C hm.isIndepSet
    have ix : (G.indepNum:ℝ) ≤ upper^(i+1) := size ▸ bound
    change (G.indepNum:ℝ)^((1:ℝ)/((i:ℝ)+1)) ≤ upper
    have mono := Real.rpow_le_rpow (by positivity : 0≤(G.indepNum:ℝ)) ix (by positivity : 0≤1/((i:ℝ)+1))
    rw [one_div,←Nat.cast_succ,Real.pow_rpow_inv_natCast (by norm_num [upper]) (Nat.succ_ne_zero i)] at mono
    simpa [one_div] using mono
  exact cap.trans_lt ((by norm_num [upper] : upper<(3317667/1000000:ℝ)).trans theta_window.1)

namespace DenseTile

def syndrome (x : Word 4) : Fin 7 := x 0+2*x 2+4*x 3
def digit (x : Word 4) : Fin 7 := (![2,1,3,0,6,4,5] : Fin 7 → Fin 7) (syndrome x)
def firstShift : Fin 7 → Fin 7 := ![0,1,0,1,0,1,0]
def secondShift : Fin 7 → Fin 7 := ![0,6,0,6,6,6,0]
def lin (v : Word 4) : Word 3 := ![0, 2*v 1+v 2+2*v 3, 2*v 1+5*v 3]
def offsets (a : Fin 7) : Word 3 := ![a,firstShift a,secondShift a]
def check (x : Word 4) : Word 3 := lin (x-coreRaw (digit x))+offsets (digit x)
def step (s : Fin 3) : Fin 7 := (![0,1,6] : Fin 3 → Fin 7) s

theorem digit_core : ∀ a : Fin 7, digit (coreRaw a)=a := by decide +kernel

private theorem syndrome_add (x h : Word 4) : syndrome (x+h)=syndrome x+syndrome h := by
  simp only [syndrome,Pi.add_apply,mul_add]
  ac_rfl

private theorem lin_add (x h : Word 4) : lin (x+h)=lin x+lin h := by
  funext j
  fin_cases j <;> simp [lin,mul_add] <;> ac_rfl

theorem check_translate (x h : Word 4) (zero : syndrome h=0) : check (x+h)=check x+lin h := by
  have fixed : digit (x+h)=digit x := by simp [digit,syndrome_add,zero]
  simp only [check,fixed,add_sub_right_comm,lin_add]
  abel

/-- Only 567 comparisons are needed after translating a raw point to the tile representative. -/
theorem representatives : ∀ (a : Fin 7) (v : Fin 4 → Fin 3),
    wn (check (coreRaw a)) (check (coreRaw a+(fun i => step (v i)))) → ∀ i, step (v i)=0 := by
  decide +kernel

theorem zero_error (x y : Word 4) (raw : wn x y) (out : wn (check x) (check y)) : x=y := by
  have offset : ∀ a b : Fin 7, near a b → ∃ s : Fin 3, b=a+step s := by decide +kernel
  choose v hv using fun i => offset _ _ (raw i)
  let a := digit x
  let h := x-coreRaw a
  have inv : ∀ x : Fin 7, syndrome (coreRaw ((![2,1,3,0,6,4,5] : Fin 7 → Fin 7) x))=x := by decide +kernel
  have zero : syndrome h=0 := by
    have e : syndrome h+syndrome (coreRaw a)=syndrome x := by rw [←syndrome_add]; simp [h]
    rw [show syndrome (coreRaw a)=syndrome x from inv _] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  let d : Word 4 := fun i => step (v i)
  have ex : coreRaw a+h=x := by simp [h]
  have ey : coreRaw a+d+h=y := by
    rw [add_right_comm,ex]; exact funext fun i => (hv i).symm
  have sep : wn (check (coreRaw a)) (check (coreRaw a+d)) := by
    have cancel : ∀ u v c : Fin 7, near (u+c) (v+c) → near u v := by decide +kernel
    rw [←ex,←ey,check_translate _ h zero,check_translate _ h zero] at out
    exact fun i => cancel _ _ _ (out i)
  have dz := representatives a v sep
  exact funext fun i => by simpa [dz i] using (hv i).symm

/-- Every translated tile contains the full private complementary seven-cycle at check zero. -/
theorem private_every_tile (h : Word 4) (zero : syndrome h=0) (a b : Fin 7) (far : ¬near a b) :
    wn (coreRaw a+h) (coreRaw b+h) ∧
    ¬near (check (coreRaw a+h) 0) (check (coreRaw b+h) 0) ∧
    ∀ j : Fin 3, j≠0 → near (check (coreRaw a+h) j) (check (coreRaw b+h) j) := by
  have shift : ∀ u v c : Fin 7, near u v → near (u+c) (v+c) := by decide +kernel
  have base : ∀ a b : Fin 7, ¬near a b →
      ¬near (check (coreRaw a) 0) (check (coreRaw b) 0) ∧
      ∀ j : Fin 3, j≠0 → near (check (coreRaw a) j) (check (coreRaw b) j) := by decide +kernel
  have info := base a b far
  rw [check_translate _ h zero,check_translate _ h zero]
  exact ⟨fun i => shift _ _ _ ((core_raw_relation a b).mpr (Or.inr far) i),
    by simpa [lin] using info.1,fun j hj => shift _ _ _ (info.2 j hj)⟩

end DenseTile

#print axioms subset_colour_bound
#print axioms partial_colour_moment
#print axioms trit_boundary
#print axioms ternary_budget
#print axioms full_three_colour_budget
#print axioms core_raw_relation
#print axioms private_core_forced
#print axioms install_safe
#print axioms translate_cover
#print axioms systematic_palette
#print axioms graphRaw_near_iff
#print axioms cover_by_mass
#print axioms palette_from_sets
#print axioms hybrid_from_seed
#print axioms bound_of_no_hybrid
#print axioms upstream_of_no_hybrid
#print axioms strict_gap_of_no_hybrid
#print axioms DenseTile.zero_error
#print axioms DenseTile.private_every_tile
end SevenCycle.SeparatorColours
