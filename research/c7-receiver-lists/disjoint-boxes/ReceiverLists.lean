import ErasureOrthogonal

namespace SevenCycle.ReceiverLists
open Finset
open scoped BigOperators

abbrev side (z a : Fin 7) : Prop := a=z ∨ a=z+1
abbrev near (a b : Fin 7) : Prop := a=b ∨ a+1=b ∨ b+1=a
abbrev Word (n : ℕ) := Fin n → Fin 7
abbrev contains {n : ℕ} (z x : Word n) : Prop := ∀ i, side (z i) (x i)

theorem scalar_overlap : ∀ a b : Fin 7,
    (univ.filter (fun z => side z a ∧ side z b)).card =
      if a=b then 2 else if near a b then 1 else 0 := by decide +kernel

def edgeWords (k : ℕ) (a b : Fin 7) : Finset (Word k) :=
  Fintype.piFinset fun _ => {a,b}

/-- Ordered k further letters that can share a receiver with a prescribed letter. -/
theorem rooted_tuples (k : ℕ) (x : Fin 7) :
    ((edgeWords k (x-1) x) ∪ (edgeWords k x (x+1))).card + 1 = 2^(k+1) := by
  classical
  have one : ∀ a b : Fin 7, (b=a-1 ∨ b=a) → (b=a ∨ b=a+1) → b=a := by decide +kernel
  have lc : ∀ a : Fin 7, ({a-1,a}:Finset (Fin 7)).card=2 := by decide +kernel
  have rc : ∀ a : Fin 7, ({a,a+1}:Finset (Fin 7)).card=2 := by decide +kernel
  have overlap : edgeWords k (x-1) x ∩ edgeWords k x (x+1) = {fun _ => x} := by
    ext f
    simp only [mem_inter,edgeWords,Fintype.mem_piFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨l,r⟩
      exact funext fun i => one _ _ (l i) (r i)
    · rintro rfl
      exact ⟨fun _ => Or.inr rfl,fun _ => Or.inl rfl⟩
  have h := card_union_add_card_inter (edgeWords k (x-1) x) (edgeWords k x (x+1))
  rw [overlap,card_singleton] at h
  simpa [edgeWords,lc,rc,pow_succ,Nat.mul_two] using h

theorem receiver_overlap {n : ℕ} (x y : Word n) :
    (univ.filter (fun z => contains z x ∧ contains z y)).card =
      ∏ i, (if x i=y i then 2 else if near (x i) (y i) then 1 else 0) := by
  classical
  have sets : (univ.filter (fun z => contains z x ∧ contains z y)) =
      Fintype.piFinset (fun i => univ.filter fun z => side z (x i) ∧ side z (y i)) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,contains]
    exact forall_and.symm
  rw [sets,Fintype.card_piFinset]
  simp_rw [scalar_overlap]

/-- Count every other sender sharing a receiver with a fixed sender, with its multiplicity. -/
theorem receiver_incidence {n : ℕ} (C : Finset (Word n)) (x : Word n) :
    (∑ z ∈ univ.filter (fun z => contains z x), ((C.erase x).filter (contains z)).card) =
      ∑ y ∈ C.erase x, ∏ i, (if x i=y i then 2 else if near (x i) (y i) then 1 else 0) := by
  classical
  let Q := univ.filter fun z => contains z x
  calc _ = ∑ y ∈ C.erase x, (Q.filter (fun z => contains z y)).card :=
         sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=Q) (t:=C.erase x) (fun z y => contains z y)
       _ = _ := by
         apply sum_congr rfl
         intro y _
         simpa only [Q,filter_filter] using receiver_overlap x y

variable {V : Type*} [DecidableEq V]

/-- Iterate a one-point extension ratio from a subset to its superset. -/
theorem deletion_chain (N : Finset V → ℝ) {u : ℝ} (hu : 0 ≤ u) (A B : Finset V)
    (sub : B ⊆ A) (step : ∀ R ⊆ A, ∀ x ∈ R, u*N (R.erase x) ≤ N R) :
    u^(A.card-B.card)*N B ≤ N A := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases eq : A ⊆ B
    · have h := Subset.antisymm eq sub
      subst B
      simp
    · obtain ⟨x,hx,hb⟩ := Finset.not_subset.mp eq
      have keep := subset_erase.mpr ⟨sub,hb⟩
      have lower := ih (A.erase x) (erase_ssubset hx) B keep
        (fun R hR y hy => step R (hR.trans (erase_subset _ _)) y hy)
      have sz := card_erase_add_one hx
      have le := card_le_card keep
      rw [show A.card-B.card=((A.erase x).card-B.card)+1 by omega,pow_succ]
      calc _ = u*(u^((A.erase x).card-B.card)*N B) := by ring
           _ ≤ u*N (A.erase x) := mul_le_mul_of_nonneg_left lower hu
           _ ≤ N A := step A (Subset.rfl) x hx

/-- An entropy-compression count for forbidden tuples of equal size. A member T of bad S x
is the part of S left after deleting the tuple that includes x. -/
theorem extension_count (N : Finset V → ℝ) (bad : Finset V → V → Finset (Finset V))
    (k : ℕ) (K u w : ℝ) (hn : ∀ S, 0 ≤ N S) (hu : 0 < u) (hw : 0 ≤ w)
    (arity : ∀ S x, ∀ T ∈ bad S x, T ⊆ S.erase x ∧ (S.erase x).card-T.card=k)
    (budget : ∀ S, ∀ x ∈ S, ((bad S x).card:ℝ)*w ≤ (K-u)*u^k)
    (extend : ∀ S, ∀ x ∈ S, K*N (S.erase x) ≤ N S + ∑ T ∈ bad S x, w*N T)
    (S : Finset V) : ∀ x ∈ S, u*N (S.erase x) ≤ N S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx
    have hus := pow_pos hu k
    have small (T) (hT : T ∈ bad S x) : u^k*N T ≤ N (S.erase x) := by
      obtain ⟨hs,hc⟩ := arity S x T hT
      rw [←hc]
      exact deletion_chain N hu.le _ T hs (fun R hR => ih R (hR.trans_ssubset (erase_ssubset hx)))
    have error : u^k*(∑ T ∈ bad S x, w*N T) ≤ (K-u)*u^k*N (S.erase x) := by
      calc _ = ∑ T ∈ bad S x, w*(u^k*N T) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
           _ ≤ ∑ _T ∈ bad S x, w*N (S.erase x) :=
             sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (small T hT) hw
           _ = ((bad S x).card:ℝ)*w*N (S.erase x) := by simp [mul_assoc]
           _ ≤ _ := mul_le_mul_of_nonneg_right (budget S x hx) (hn _)
    have raw := mul_le_mul_of_nonneg_left (extend S x hx) hus.le
    apply le_of_mul_le_mul_right (a := u^k) _ hus
    nlinarith only [error,raw]

theorem list_thirteen_inputs : (16383:ℕ)^86 < 7^(13*33) := by decide +kernel
theorem list_thirteen_above : (16383:ℕ)^159 < 7^(13*61) := by decide +kernel
theorem list_twelve_inputs : (7:ℕ)^(12*33) < 8191^86 := by decide +kernel
theorem list_thirteen_slack : 2^14 < Nat.factorial 13 := by decide +kernel
theorem marker_thirteen_inputs : (4:ℕ)^14*16383^85 ≤ 3^13*(Nat.factorial 13)*7^(13*32) := by decide +kernel
theorem marker_thirteen_above : (4:ℕ)^14*16383^158 ≤ 3^13*(Nat.factorial 13)*7^(13*60) := by decide +kernel
theorem palette_fortyfive : (331767*(2^46-1):ℕ)^265 < 100000^265*367^(33*45) := by decide +kernel
theorem palette_fortyfour : (367:ℕ)^(33*44) < (2^45-1)^265*367^53 := by decide +kernel

def paletteBudget (t : ℕ) : Prop :=
  6*3^45*(331767*(2^46-1):ℕ)^(53*t) ≤ (Nat.factorial 45)*100000^(53*t)*
    (367^((33*t-1)/5)*3^((33*t-1)%5))^45

theorem palette_initial : ∀ i : Fin 5, paletteBudget (i.val+1) := by
  unfold paletteBudget
  decide +kernel

theorem long_pair_margin : (10:ℕ)*100004^2000 < 9*100010^2000 := by decide +kernel
theorem marker_factor : (4:ℕ)^14*7^13 < 3^13*(Nat.factorial 13)*16383 := by decide +kernel

abbrev dist {n : ℕ} (x y : Word n) := (univ.filter (fun i => x i ≠ y i)).card
abbrev wn {n : ℕ} (x y : Word n) : Prop := ∀ i, near (x i) (y i)
abbrev letterWeight (a b : Fin 7) : ℕ := if a=b then 200000 else if near a b then 1 else 0

private theorem weight_sum : ∀ a : Fin 7, (∑ b : Fin 7, letterWeight a b) = 200002 := by
  decide +kernel

/-- Exact generating-function bound on a systematic raw neighborhood with few changes. -/
theorem raw_ball {d h : ℕ} (x : Word d) (T : Finset (Word d))
    (short : ∀ y ∈ T, wn x y ∧ dist x y ≤ h) :
    T.card*200000^(d-h) ≤ 200002^d := by
  classical
  let w (i : Fin d) (b : Fin 7) := letterWeight (x i) b
  have total : (∑ y : Word d, ∏ i, w i (y i)) = 200002^d := by
    rw [←Fintype.prod_sum]
    simp [w,weight_sum]
  have row (y : Word d) (hy : y ∈ T) : 200000^(d-h) ≤ ∏ i, w i (y i) := by
    obtain ⟨hn,hh⟩ := short y hy
    have each (i : Fin d) : w i (y i) = if x i = y i then 200000 else 1 := by
      simp [w,letterWeight,hn i]
    simp_rw [each]
    have split := card_filter_add_card_filter_not (s:=(univ : Finset (Fin d))) (fun i => x i=y i)
    simp only [card_univ,Fintype.card_fin] at split
    change (univ.filter fun i => ¬x i=y i).card ≤ h at hh
    simp [prod_ite]
    exact Nat.pow_le_pow_right (by decide : 0 < (200000:ℕ)) (by omega)
  calc _ = ∑ _y ∈ T, 200000^(d-h) := by simp
       _ ≤ ∑ y ∈ T, ∏ i, w i (y i) := sum_le_sum row
       _ ≤ ∑ y : Word d, ∏ i, w i (y i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
       _ = _ := total

/-- Greedy deletion of closed neighborhoods gives an independent subset at least a
1/K fraction as large as the original set. The relation may include loops. -/
theorem greedy_independent (R : V → V → Prop) [DecidableRel R] (symm : ∀ x y, R x y → R y x)
    (C : Finset V) (K : ℕ) (cap : ∀ x ∈ C, (C.filter (fun y => y=x ∨ R x y)).card ≤ K) :
    ∃ I ⊆ C, (∀ x ∈ I, ∀ y ∈ I, x≠y → ¬R x y) ∧ C.card ≤ K*I.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨x,hx⟩ := ne
      let B := C.filter (fun y => y=x ∨ R x y)
      let D := C \ B
      have hB : x ∈ B := mem_filter.mpr ⟨hx,Or.inl rfl⟩
      have ds : D ⊆ C := sdiff_subset
      have miss : x ∉ D := fun hh => (mem_sdiff.mp hh).2 hB
      have lt : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨ds,fun eq => miss (eq ▸ hx)⟩
      have localCap (z) (hz : z∈D) : (D.filter (fun y => y=z ∨ R z y)).card ≤ K := by
        exact (card_le_card (filter_subset_filter _ ds)).trans (cap z (ds hz))
      obtain ⟨I,hI,ind,num⟩ := ih D lt localCap
      have far (y) (hy : y∈I) : ¬R x y := fun hr =>
        (mem_sdiff.mp (hI hy)).2 (mem_filter.mpr ⟨ds (hI hy),Or.inr hr⟩)
      refine ⟨insert x I,insert_subset hx (hI.trans ds),?_,?_⟩
      · intro a ha b hb diff
        rcases mem_insert.mp ha with hax|haI
        · subst a
          rcases mem_insert.mp hb with hbx|hbI
          · exact (diff hbx.symm).elim
          · exact far _ hbI
        · rcases mem_insert.mp hb with hbx|hbI
          · subst b
            exact fun hr => far _ haI (symm _ _ hr)
          · exact ind a haI b hbI diff
      · rw [card_insert_of_notMem (fun hi => miss (hI hi)),Nat.mul_succ]
        have hc : D.card + B.card = C.card := card_sdiff_add_card_eq_card (filter_subset _ _)
        have hb : B.card ≤ K := cap x hx
        omega
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

open SevenCycleFourier SevenCycleDual SevenCycleRobust SimpleGraph

private theorem far_separates : ∀ a b : Fin 7, ¬near a b → a≠b ∧ ¬(cycleGraph 7).Adj a b := by
  decide +kernel

theorem independent_cap {n : ℕ} (I : Finset (Word n))
    (ind : ∀ x ∈ I, ∀ y ∈ I, x≠y → ¬wn x y) : (I.card:ℝ) ≤ theta^n := by
  classical
  let J : Finset (Block n) := I
  have safe : robust (cycleGraph 7) 0 J := by
    intro x hx y hy hne
    obtain ⟨i,hi⟩ := Classical.not_forall.mp (ind x hx y hy hne)
    apply card_pos.mpr
    exact ⟨i,by simpa only [separating,mem_filter,mem_univ,true_and] using far_separates _ _ hi⟩
  change (J.card:ℝ) ≤ theta^n
  simpa using weighted_erasure_bound (t:=0) J safe

/-- Apply to the words left unmatched by a maximal matching of long raw collisions after
puncturing checks. The raw projection is injective because every raw symbol is retained. -/
theorem unmatched_bound {n d h : ℕ} (U : Finset (Word n)) (raw : Word n → Word d)
    (inj : Set.InjOn raw (U:Set _))
    (short : ∀ x ∈ U, ∀ y ∈ U, wn x y → wn (raw x) (raw y) ∧ dist (raw x) (raw y) ≤ h) :
    (U.card:ℝ)*200000^(d-h) ≤ 200002^d*theta^n := by
  classical
  let K := 200002^d / 200000^(d-h)
  have cap (x) (hx : x∈U) : (U.filter (fun y => y=x ∨ wn x y)).card ≤ K := by
    let N := U.filter (fun y => y=x ∨ wn x y)
    have nr (y) (hy : y∈N) : wn x y := by
      rcases (mem_filter.mp hy).2 with rfl|hh
      · exact fun _ => Or.inl rfl
      · exact hh
    have bound := raw_ball (h:=h) (raw x) (N.image raw) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact short x hx y (mem_filter.mp hy).1 (nr y hy))
    rw [card_image_of_injOn (fun a ha b hb => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1)] at bound
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr bound
  have sym : ∀ (x y : Word n), wn x y → wn y x := by
    intro x y hn i
    rcases hn i with he|he|he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)
  obtain ⟨I,_hi,ind,num⟩ := greedy_independent (fun (x y : Word n) => wn x y) sym U K (by simpa using cap)
  have nc : (U.card:ℝ) ≤ (K:ℝ)*I.card := by exact_mod_cast num
  have kc : (K:ℝ)*200000^(d-h) ≤ 200002^d := by
    exact_mod_cast (Nat.div_mul_le_self (200002^d) (200000^(d-h)))
  have ic := independent_cap I ind
  calc _ ≤ ((K:ℝ)*I.card)*200000^(d-h) := mul_le_mul_of_nonneg_right nc (by positivity)
       _ = ((K:ℝ)*200000^(d-h))*I.card := by ring
       _ ≤ _ := mul_le_mul kc ic (by positivity) (by positivity)

/-- Every repair-color class is an ordinary independent code. -/
theorem repair_bound {n : ℕ} {J : Type*} [Fintype J]
    (C : Finset (Block n)) (color : Block n → J)
    (proper : ∀ x ∈ C, ∀ y ∈ C, x≠y → color x=color y → 0 < (separating (cycleGraph 7) x y).card) :
    (C.card:ℝ) ≤ (Fintype.card J:ℝ)*theta^n := by
  classical
  let fiber (j : J) := C.filter fun x : Block n => color x=j
  have each (j : J) : ((fiber j).card:ℝ) ≤ theta^n := by
    have safe : robust (cycleGraph 7) 0 (fiber j) := by
      intro x hx y hy hne
      change x ∈ C.filter (fun z => color z=j) at hx
      change y ∈ C.filter (fun z => color z=j) at hy
      obtain ⟨hxC,hxj⟩ := mem_filter.mp hx
      obtain ⟨hyC,hyj⟩ := mem_filter.mp hy
      exact proper x hxC y hyC hne (hxj.trans hyj.symm)
    simpa using weighted_erasure_bound (t:=0) (fiber j) safe
  have total := card_eq_sum_card_fiberwise (s:=C) (t:=univ) (f:=color) (fun x _ => mem_univ _)
  have cast : (C.card:ℝ) = ∑ j : J, ((fiber j).card:ℝ) := by exact_mod_cast total
  exact cast.le.trans ((sum_le_sum (s:=univ) (fun j _ => each j)).trans (by simp))

theorem repair_margin : (theta*(10001/10000:ℝ))^159 < 7^98 := by
  apply (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right theta_decimal_window.2 (by norm_num : (0:ℝ)<10001/10000))
    (mul_nonneg theta_pos.le (by norm_num)) (by decide : (159:ℕ)≠0)).trans
  rw [show (331767/100000:ℝ)*(10001/10000)=(331767*10001)/(100000*10000) by ring,div_pow]
  apply (div_lt_iff₀ (by positivity)).mpr
  exact_mod_cast (show (331767*10001:ℕ)^159 < 7^98*(100000*10000)^159 by decide +kernel)

theorem repair_growth {t J : ℕ} (ht : 0<t) (bound : (7:ℝ)^(98*t) ≤ J*theta^(159*t)) :
    (10001/10000:ℝ)^(159*t) < J := by
  have lower := pow_lt_pow_left₀ repair_margin
    (pow_nonneg (mul_nonneg theta_pos.le (by norm_num : (0:ℝ)≤10001/10000)) 159) ht.ne'
  rw [←pow_mul,←pow_mul,mul_pow] at lower
  apply lt_of_mul_lt_mul_left (a := theta^(159*t))
  simpa only [mul_comm (J:ℝ)] using lower.trans_le bound
  exact (pow_pos theta_pos _).le

abbrev Mask (m : ℕ) := Fin m → Fin 16
def retained {m : ℕ} (b : Mask m) := univ.filter fun i => b i ≠ 0

/-- Fifteen of sixteen labels keep a check. Count masks which keep a prescribed set of checks. -/
theorem containing_masks {m : ℕ} (T : Finset (Fin m)) :
    (univ.filter (fun b : Mask m => T ⊆ retained b)).card = 15^T.card*16^(m-T.card) := by
  classical
  let D (i : Fin m) : Finset (Fin 16) := if i∈T then univ.erase 0 else univ
  have sets : (univ.filter (fun b : Mask m => T ⊆ retained b)) = Fintype.piFinset D := by
    ext b
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i∈T
      · simpa [D,hi] using (mem_filter.mp (h hi)).2
      · simp [D,hi]
    · intro h i hi
      exact mem_filter.mpr ⟨mem_univ _,by simpa [D,hi] using h i⟩
  rw [sets,Fintype.card_piFinset]
  have size (i : Fin m) : (D i).card = if i∈T then 15 else 16 := by
    by_cases hi : i∈T <;> simp [D,hi]
  simp_rw [size]
  simp [prod_ite,filter_notMem_eq_sdiff,card_sdiff_of_subset]

private theorem digit_sum (u : ℝ) :
    (∑ j : Fin 16, if j≠0 then u else 1) = 1+15*u := by
  simp [Fin.sum_univ_succ]

theorem mask_moment (m : ℕ) (u : ℝ) :
    (∑ b : Mask m, u^(retained b).card) = (1+15*u)^m := by
  classical
  have row (b : Mask m) : (∏ i, (if b i≠0 then u else 1))=u^(retained b).card := by
    simp [retained,prod_ite]
  simp_rw [←row]
  rw [←Fintype.prod_sum (fun (_i : Fin m) (j : Fin 16) => if j≠0 then u else 1)]
  simp only [digit_sum,prod_const,card_univ,Fintype.card_fin]

omit [DecidableEq V] in
/-- The selected checks T x may differ at every input. A bound on each mask controls them all. -/
theorem adaptive_mass {m : ℕ} (U : Finset V) (T : V → Finset (Fin m)) (A u : ℝ)
    (cap : ∀ b : Mask m, ((U.filter (fun x => T x ⊆ retained b)).card:ℝ) ≤ A*u^(retained b).card) :
    (∑ x ∈ U, (15:ℝ)^(T x).card*16^(m-(T x).card)) ≤ A*(1+15*u)^m := by
  classical
  have inc : (∑ x ∈ U, 15^(T x).card*16^(m-(T x).card)) =
      ∑ b : Mask m, (U.filter (fun x => T x ⊆ retained b)).card := by
    simpa only [bipartiteAbove,bipartiteBelow,containing_masks] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=U) (t:=univ) (fun x b => T x ⊆ retained b))
  have cast : (∑ x ∈ U, (15:ℝ)^(T x).card*16^(m-(T x).card)) =
      ∑ b : Mask m, ((U.filter (fun x => T x ⊆ retained b)).card:ℝ) := by exact_mod_cast inc
  rw [cast]
  calc _ ≤ ∑ b : Mask m, A*u^(retained b).card := sum_le_sum (fun b _ => cap b)
       _ = _ := by rw [←mul_sum,mask_moment]

abbrev checkedNear {d m : ℕ} (F : Word d → Word m) (J : Finset (Fin m)) (x y : Word d) : Prop :=
  wn x y ∧ ∀ j ∈ J, near (F x j) (F y j)

private theorem symmetric_letter : ∀ a b : Fin 7, near a b → near b a := by decide +kernel

/-- Encode the retained check sites consecutively after the raw input. -/
private def project {d m : ℕ} (F : Word d → Word m) (J : Finset (Fin m))
    (x : Word d) : Word (d+J.card) :=
  Fin.append x (fun i => F x ((J.orderIsoOfFin rfl) i))

theorem projected_class {d m : ℕ} (F : Word d → Word m) (J : Finset (Fin m)) (I : Finset (Word d))
    (ind : ∀ x ∈ I, ∀ y ∈ I, x≠y → ¬checkedNear F J x y) : (I.card:ℝ) ≤ theta^(d+J.card) := by
  classical
  have inj : Function.Injective (project F J) := by
    intro x y eq
    exact funext fun i => by simpa only [project,Fin.append_left] using congrFun eq (Fin.castAdd J.card i)
  have upper := independent_cap (I.image (project F J)) (by
    intro a ha b hb different close
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    apply ind x hx y hy (fun eq => different (congrArg _ eq))
    constructor
    · intro i
      simpa only [project,Fin.append_left] using close (Fin.castAdd J.card i)
    · intro j hj
      let e := J.orderIsoOfFin rfl
      let i := e.symm ⟨j,hj⟩
      have he : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
      have h := close (Fin.natAdd d i)
      simpa only [project,Fin.append_right,←he] using h)
  rwa [card_image_of_injective _ inj] at upper

/-- Check sets depend on the input. The bound uses the actual number of other words
near both in the raw input and in the chosen checks, including the root itself. -/
theorem adaptive_projected {d m : ℕ} (F : Word d → Word m) (U : Finset (Word d))
    (T : Word d → Finset (Fin m)) (D : ℕ)
    (few : ∀ x ∈ U, (univ.filter (fun y => checkedNear F (T x) x y)).card ≤ D) :
    (∑ x ∈ U, (15:ℝ)^(T x).card*16^(m-(T x).card)) ≤ D*theta^d*(1+15*theta)^m := by
  classical
  apply adaptive_mass
  intro b
  let E := U.filter (fun x => T x ⊆ retained b)
  let R := checkedNear F (retained b)
  have sym : ∀ x y, R x y → R y x := fun x y nearXY =>
    ⟨fun i => symmetric_letter _ _ (nearXY.1 i),fun j hj => symmetric_letter _ _ (nearXY.2 j hj)⟩
  have cap (x) (hx : x∈E) : (E.filter (fun y => y=x ∨ R x y)).card ≤ D := by
    apply (card_le_card (t:=univ.filter (fun y => checkedNear F (T x) x y)) ?_).trans (few x (mem_filter.mp hx).1)
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hy).2 with eq|rel
    · subst y
      exact ⟨fun _ => Or.inl rfl,fun _ _ => Or.inl rfl⟩
    · exact ⟨rel.1,fun j hj => rel.2 j ((mem_filter.mp hx).2 hj)⟩
  obtain ⟨I,_,ind,num⟩ := greedy_independent R sym E D (by simpa only using cap)
  have bound := projected_class F (retained b) I ind
  have count : (E.card:ℝ) ≤ (D:ℝ)*I.card := by exact_mod_cast num
  calc (E.card:ℝ) ≤ (D:ℝ)*I.card := count
       _ ≤ (D:ℝ)*theta^(d+(retained b).card) := mul_le_mul_of_nonneg_left bound (by positivity)
       _ = _ := by rw [pow_add,mul_assoc]

/-- The short inputs cost at most the raw Hamming-ball budget, even when each root
chooses its own checks and its own surviving long neighbors. -/
theorem adaptive_long {d m h : ℕ} (F : Word d → Word m) (U : Finset (Word d))
    (T : Word d → Finset (Fin m)) (B : ℕ)
    (few : ∀ x ∈ U, (univ.filter (fun y => checkedNear F (T x) x y ∧ h<dist x y)).card ≤ B) :
    (∑ x ∈ U, (15:ℝ)^(T x).card*16^(m-(T x).card)) ≤
      ((200002^d / 200000^(d-h) + B : ℕ):ℝ)*theta^d*(1+15*theta)^m := by
  classical
  apply adaptive_projected
  intro x hx
  let N := univ.filter (fun y => checkedNear F (T x) x y)
  let A := N.filter (fun y => dist x y ≤ h)
  have ball := raw_ball x A (by
    intro y hy
    obtain ⟨hyN,hyShort⟩ := mem_filter.mp hy
    exact ⟨(mem_filter.mp hyN).2.1,hyShort⟩)
  have boundA : A.card ≤ 200002^d / 200000^(d-h) := (Nat.le_div_iff_mul_le (by positivity)).mpr ball
  have boundB : (N.filter (fun y => ¬dist x y ≤ h)).card ≤ B := by
    simpa only [N,filter_filter,not_le] using few x hx
  have total := card_filter_add_card_filter_not (s:=N) (fun y => dist x y≤h)
  exact total ▸ Nat.add_le_add boundA boundB

private theorem mask_lower {a k m : ℕ} (small : a ≤ k) (fits : k ≤ m) :
    (15:ℕ)^k*16^(m-k) ≤ 15^a*16^(m-a) := by
  calc _ = 15^a*15^(k-a)*16^(m-k) := by rw [←pow_add,show a+(k-a)=k by omega]
       _ ≤ 15^a*16^(k-a)*16^(m-k) := by gcongr; decide
       _ = _ := by rw [Nat.mul_assoc,←pow_add,show k-a+(m-k)=m-a by omega]

/-- Finite bound when each input chooses at most k checks. The hypotheses are tested
on the original encoder, without requiring any uniform choice of checks. -/
theorem adaptive_certificate_bound {d m h k : ℕ} (F : Word d → Word m) (U : Finset (Word d))
    (T : Word d → Finset (Fin m)) (B : ℕ) (fits : k ≤ m) (small : ∀ x ∈ U, (T x).card ≤ k)
    (few : ∀ x ∈ U, (univ.filter (fun y => checkedNear F (T x) x y ∧ h<dist x y)).card ≤ B) :
    (U.card:ℝ)*(15^k*16^(m-k)) ≤ ((200002^d/200000^(d-h)+B:ℕ):ℝ)*theta^d*(1+15*theta)^m := by
  have one (x) (hx : x ∈ U) : (15:ℝ)^k*16^(m-k) ≤ 15^(T x).card*16^(m-(T x).card) := by
    exact_mod_cast mask_lower (small x hx) fits
  have lower := sum_le_sum (s:=U) one
  rw [sum_const,nsmul_eq_mul] at lower
  exact lower.trans (adaptive_long F U T B few)

/-- Rational powers comparing 68 percent of the checks to a 0.99 per-scale bound. -/
theorem adaptive_arithmetic :
    (100015*331767:ℕ)^(53*25)*(100000+15*331767)^(33*25)*100^25*16^561 <
      (100000*100000*7)^(53*25)*(16*100000)^(33*25)*99^25*15^561 := by decide +kernel

theorem raw_weight_margin : (2:ℕ)*100000^5300 < 100015^5300 := by decide +kernel

/-- Delete any sites on which every pair of the restricted code is already near.
All distinguishing sites are then among J. -/
theorem retained_independent {n : ℕ} (C : Finset (Word n)) (J : Finset (Fin n))
    (separates : ∀ x ∈ C, ∀ y ∈ C, x≠y → ∃ j ∈ J, ¬near (x j) (y j)) :
    (C.card:ℝ) ≤ theta^J.card := by
  classical
  let e := J.orderIsoOfFin rfl
  let p (x : Word n) : Word J.card := fun i => x (e i)
  have distinguishes (x) (hx : x∈C) (y) (hy : y∈C) (hn : x≠y) : ¬wn (p x) (p y) := by
    obtain ⟨j,hj,far⟩ := separates x hx y hy hn
    intro close
    have h := close (e.symm ⟨j,hj⟩)
    exact far (by simpa only [p,e.apply_symm_apply] using h)
  have inj : Set.InjOn p (C:Set _) := by
    intro x hx y hy eq
    by_contra h
    exact distinguishes _ hx _ hy h (fun i => Or.inl (congrFun eq i))
  have upper := independent_cap (C.image p) (by
    intro a ha b hb diff
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact distinguishes _ hx _ hy (fun e => diff (congrArg p e)))
  rwa [card_image_of_injOn inj] at upper

/-- The Lovász bound applies to any finite index type for the transmitted coordinates. -/
theorem distinct_projection {X κ : Type*} [Fintype κ] (U : Finset X) (code : X → κ → Fin 7)
    (safe : ∀ x ∈ U, ∀ y ∈ U, (∀ j, near (code x j) (code y j)) → x=y) :
    (U.card:ℝ) ≤ theta^(Fintype.card κ) := by
  classical
  let e := Fintype.equivFin κ
  let p (x : X) : Word (Fintype.card κ) := fun j => code x (e.symm j)
  have identifies (x) (hx : x∈U) (y) (hy : y∈U) (close : wn (p x) (p y)) : x=y := by
    exact safe x hx y hy (fun j => by simpa only [p,e.symm_apply_apply] using close (e j))
  have inj : Set.InjOn p (U:Set _) := fun x hx y hy eq => identifies x hx y hy (fun j => Or.inl (congrFun eq j))
  have upper := independent_cap (U.image p) (by
    intro a ha b hb diff close
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact diff (congrArg p (identifies _ hx _ hy close)))
  rwa [card_image_of_injOn inj] at upper

theorem block_pair {a n : ℕ} (localCode : Word a → Word n) (excess : theta^n < (7:ℝ)^a) :
    ∃ x y, x≠y ∧ wn (localCode x) (localCode y) := by
  classical
  by_contra! no
  have H := distinct_projection (univ : Finset (Word a)) localCode (by
    intro x _ y _ hn
    by_contra h
    exact no x y h hn)
  exact (not_lt_of_ge (by simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] using H)) excess

/-- Complete product construction for arbitrary local maps and arbitrary joint global checks.
Only the local outputs of retained blocks A are transmitted after the restrictions. -/
theorem mixed_projection {ι : Type*} [Fintype ι] [DecidableEq ι] (a n : ι → ℕ) {g : ℕ}
    (L : ∀ i, Word (a i) → Word (n i)) (G : ((i : ι) → Word (a i)) → Word g)
    (safe : ∀ x y, (∀ i, wn (L i (x i)) (L i (y i))) → wn (G x) (G y) → x=y)
    (A : Finset ι) (S : ∀ i, Finset (Word (a i)))
    (discard : ∀ i ∉ A, ∀ x ∈ S i, ∀ y ∈ S i, wn (L i x) (L i y)) :
    (∏ i, ((S i).card:ℝ)) ≤ theta^(g+∑ i ∈ A, n i) := by
  classical
  let κ := Fin g ⊕ (Σ i : A, Fin (n i))
  let transmit (x : (i : ι) → Word (a i)) : κ → Fin 7 := Sum.elim (G x) fun j => L j.1 (x j.1) j.2
  let D := Fintype.piFinset S
  have H := distinct_projection D transmit (by
    intro x hx y hy close
    apply safe
    · intro i
      by_cases hi : i∈A
      · exact fun j => close (Sum.inr ⟨⟨i,hi⟩,j⟩)
      · exact discard i hi _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i)
    · exact fun j => close (Sum.inl j))
  simpa [D,κ,Fintype.card_piFinset,Fintype.card_sigma,Finset.sum_attach A n] using H

theorem component_numbers :
    (331767:ℕ)^73 < 7^45*100000^73 ∧ 331767^25 < 2^47*100000^25 ∧
    331767^1754 < 7^1081*100000^1754 ∧ 33176673^589 < 7^363*10000000^589 := by decide +kernel

set_option maxRecDepth 8192 in
theorem block_log_constants :
    let u := Real.log 7 / Real.log theta
    let v := Real.log 2 / Real.log theta
    73 < 45*u ∧ 25 < 47*v ∧ 1754 < 1081*u ∧ 589 ≤ 363*u := by
  let z : ℝ := 33176673/10000000
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have h3 : 3≤theta := by linarith only [SevenCycleDual.theta_interval.1]
  have sharp : theta<z := by
    by_contra! h
    have pos : 0≤theta^2+theta*z+z^2+7*(theta+z)-49 := by
      dsimp [z]; nlinarith only [sq_nonneg (theta-3),h3]
    have product := mul_nonneg (sub_nonneg.mpr h) pos
    dsimp [z] at product
    nlinarith only [cubic,product]
  have lift {e k a b : ℕ} (p : ℕ) (hb : 0<b) (upper : theta<(a:ℝ)/b) (he : e≠0)
      (raw : a^e < p^k*b^e) : (e:ℝ)*Real.log theta < k*Real.log (p:ℝ) := by
    have power : theta^e < (p:ℝ)^k := by
      apply (pow_lt_pow_left₀ upper theta_pos.le he).trans
      rw [div_pow,div_lt_iff₀ (by positivity)]
      exact_mod_cast raw
    simpa only [Real.log_pow] using Real.log_lt_log (pow_pos theta_pos _) power
  obtain ⟨h₁,h₂,h₃,h₄⟩ := component_numbers
  have ht : 0<Real.log theta := Real.log_pos (by linarith)
  dsimp only
  simp only [←mul_div_assoc,lt_div_iff₀ ht,le_div_iff₀ ht]
  exact ⟨lift (e:=73) (k:=45) (a:=331767) (b:=100000) 7 (by decide) theta_decimal_window.2 (by decide) h₁,
    lift (e:=25) (k:=47) (a:=331767) (b:=100000) 2 (by decide) theta_decimal_window.2 (by decide) h₂,
    lift (e:=1754) (k:=1081) (a:=331767) (b:=100000) 7 (by decide) theta_decimal_window.2 (by decide) h₃,
    (lift (e:=589) (k:=363) (a:=33176673) (b:=10000000) 7 (by decide) sharp (by decide) h₄).le⟩

/-- For a block of at most 85 sites, the three choices of fixing its input,
varying a confusable pair or retaining the full block give a common linear budget.
u and v are base-theta logarithms of 7 and 2. -/
theorem small_block_charge {a n : ℕ} (u v w : ℝ) (tiny : n ≤ 85)
    (u73 : 73 < 45*u) (v25 : 25 < 47*v) (u1754 : 1754 < 1081*u)
    (fixed : 0≤w) (full : (a:ℝ)*u-n≤w) (pair : (n:ℝ)<a*u → v≤w) :
    5*(13*(a:ℝ)-8*n) ≤ 47*w := by
  by_cases lo : 13*a ≤ 8*n
  · have h : 13*(a:ℝ) ≤ 8*n := by exact_mod_cast lo
    linarith
  · have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
    by_cases hi : 13*a ≤ 8*n+5
    · have farey : 45*n ≤ 73*a := by omega
      have farey' : 45*(n:ℝ) ≤ 73*a := by exact_mod_cast farey
      have cross : (n:ℝ)<a*u := by nlinarith only [farey',mul_lt_mul_of_pos_left u73 ap]
      have upper : 13*(a:ℝ) ≤ 8*n+5 := by exact_mod_cast hi
      linarith only [upper,v25,pair cross]
    · have farey : 23*n ≤ 37*a := by
        by_cases hn : n ≤ 74
        · omega
        · have lower : 75 ≤ n := by omega
          interval_cases n <;> omega
      have farey' : 23*(n:ℝ) ≤ 37*a := by exact_mod_cast farey
      nlinarith only [farey',mul_lt_mul_of_pos_left u1754 ap,full]

/-- The whole-block choice suffices for the longer components. -/
theorem large_block_charge (a n u w : ℝ) (hw : 0≤w)
    (slope : 589≤363*u) (full : a*u-n≤w) (ha : 0≤a) :
    5*(13*a-8*n) ≤ (35/589)*n+47*w := by
  nlinarith only [full,mul_le_mul_of_nonneg_left slope ha,hw]

/-- Summing the local charges after fixing k inputs and deleting g arbitrary check functions. -/
theorem coupled_budget {ι : Type*} (I : Finset ι) (a n w big : ι → ℝ)
    (t k g : ℝ) (inputs : ∑ i ∈ I, a i = 53*t-k)
    (sites : ∑ i ∈ I, n i = 86*t-k-g)
    (global : ∑ i ∈ I, w i ≤ g)
    (localBound : ∀ i ∈ I, 5*(13*a i-8*n i) ≤ (35/589)*big i+47*w i) :
    589*(5*t-25*k-7*g) ≤ 35*∑ i ∈ I, big i := by
  have sum := sum_le_sum (s:=I) localBound
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,inputs,sites] at sum
  linarith only [global,sum]

theorem small_coupled_budget {t k g : ℕ} (bound : (589:ℝ)*(5*t-25*k-7*g)≤0) :
    5*t ≤ 25*k+7*g := by
  exact_mod_cast (show 5*(t:ℝ) ≤ 25*k+7*g by linarith)

#print axioms extension_count
#print axioms unmatched_bound
#print axioms adaptive_certificate_bound
#print axioms adaptive_arithmetic
#print axioms repair_growth
#print axioms retained_independent
#print axioms mixed_projection
#print axioms block_log_constants
#print axioms small_block_charge
#print axioms coupled_budget

end SevenCycle.ReceiverLists
