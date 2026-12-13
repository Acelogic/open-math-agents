import TensorFactors

/-!
A test reused on one sufficiently long, exactly balanced code problem
already has a large partition rank. Only a large set of labels of one
composition is needed. One column per ordered pair retains any failure of the repeated-test property.
-/
namespace SevenCycle.TensorBalanced
open Finset SevenCycle.TensorFusion SevenCycle.TensorCuts SevenCycle.TensorBias
  SevenCycle.TensorBiasLower SevenCycle.TensorBiasUpper SevenCycle.TensorPartition
  SevenCycle.TensorFactors
noncomputable section
open Classical

variable {I V K J : Type} [Field K] [Fintype I] {m : ℕ}

theorem on_subset (T : (I → Word m) → K) (safe : Safe apart univ (fun w => T w ≠ 0))
    (D : Finset (Word m)) (hd : ∀ v ∈ D, T (fun _ => v) ≠ 0) {i : I} {r : ℕ}
    (p : Splits T i r) : D.card ≤ 2^m * r := by
  obtain ⟨L,fl,ft,U,hn,e,h⟩ := model p ((Fintype.card I-1)^D.card)
  have ok : Safe apart univ (fun w => U w ≠ 0) := by
    intro C hc
    exact safe C (fun w hw q => hc w hw ((e _).mpr q))
  have hz (x : Word m) : ¬ apart x x := by
    rintro ⟨j,h⟩
    exact h.1 (sub_self _)
  have z := bias_bound (delete L m) hz univ U ok i (mem_univ i) D
    (fun v hv => by rw [diag_univ]; exact fun t => hd _ hv ((e _).mp t))
  rw [card_univ] at z
  have hp := pow_pos (q_pos (K:=L)) r
  have p' := (mul_le_mul_of_nonneg_left (bias_lower (oriented 0 h))
    (pow_nonneg (q_pos (K:=L)).le (limit D))).trans z
  rw [←mul_div_assoc,mul_one,div_le_iff₀ hp] at p'
  have large : ((Fintype.card I-1:ℕ):ℝ)^D.card < q L := by unfold q; exact_mod_cast hn
  apply le_trans (limit_mul D)
  apply Nat.mul_le_mul_left
  by_contra! hl
  have t := pow_le_pow_right₀ (q_big (K:=L)).le (Nat.succ_le_of_lt hl)
  rw [pow_succ'] at t
  exact (mul_lt_mul_of_pos_right large hp).not_ge (t.trans p')

def restrict (T : (I → V) → K) (D : Finset V) (w : I → V) : K :=
  if ∀ i, w i ∈ D then T w else 0

theorem keep {T : (I → V) → K} (D : Finset V) {i : I} {r : ℕ}
    (p : Splits T i r) : Splits (restrict T D) i r := by
  obtain ⟨S,a,b,t,e⟩ := p
  let mask (A : Finset I) (f : (I → V) → K) (w : I → V) :=
    if ∀ i ∈ A, w i ∈ D then f w else 0
  have dep (A : Finset I) (f : (I → V) → K) (hf : Depends A f) :
      Depends A (mask A f) := by
    intro x y h
    have eq : (∀ i ∈ A, x i ∈ D) ↔ (∀ i ∈ A, y i ∈ D) :=
      ⟨fun d i hi => h i hi ▸ d i hi,fun d i hi => (h i hi).symm ▸ d i hi⟩
    unfold mask
    simp only [eq,hf _ _ h]
  refine ⟨S,fun j => mask (S j) (a j),fun j => mask (S j)ᶜ (b j),
    fun j => ⟨(t j).1,(t j).2.1,dep _ _ (t j).2.2.1,dep _ _ (t j).2.2.2⟩,?_⟩
  intro w
  have q : restrict T D w = ∑ j, if ∀ i, w i ∈ D then a j w * b j w else 0 := by
    by_cases p : ∀ i, w i ∈ D <;> simp [restrict,p,e]
  rw [q]
  apply sum_congr rfl
  intro j _
  by_cases h : ∀ i, w i ∈ D
  · simp [mask,h]
  rw [if_neg h]
  simp only [mask]
  split_ifs with u v
  · exfalso
    apply h
    intro x
    by_cases hx : x ∈ S j
    · exact u _ hx
    exact v _ (mem_compl.mpr hx)
  all_goals simp

def count (w : Word m) (a : ZMod 7) : ℕ := (univ.filter fun i => w i = a).card

theorem sum_count (w : Word m) : (∑ a, count w a) = m := by
  have h := card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin m)))
    (t:=(univ : Finset (ZMod 7))) (f:=w) (by simp)
  simpa [count] using h.symm

theorem large_type (m : ℕ) :
    ∃ (D : Finset (Word m)) (w : Word m),
      7^m ≤ (m+1)^7 * D.card ∧ ∀ u ∈ D, count u = count w := by
  let tag (x : Word m) (a : ZMod 7) : Fin (m+1) :=
    ⟨count x a,Nat.lt_succ_of_le (by simpa [count] using
      (card_filter_le (s:=(univ : Finset (Fin m))) (p:=fun i => x i = a)))⟩
  let F (b : ZMod 7 → Fin (m+1)) := univ.filter fun x => tag x = b
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => (F b).card) univ_nonempty
  have card : 7^m ≤ (m+1)^7 * (F b).card := by
    have h := card_eq_sum_card_fiberwise (s:=(univ : Finset (Word m)))
      (t:=univ) (f:=tag) (by simp)
    have q := sum_le_sum (s:=univ) hb
    rw [sum_const,smul_eq_mul] at q
    exact (by simpa [F,Word,ZMod.card] using h.trans_le q)
  have nz : (F b).Nonempty := by
    by_contra p
    rw [not_nonempty_iff_eq_empty.mp p,card_empty,mul_zero] at card
    exact Nat.not_le.mpr (by positivity) card
  obtain ⟨w,hw⟩ := nz
  refine ⟨F b,w,card,fun u hu => ?_⟩
  have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
  exact funext fun a => congrArg Fin.val (congrFun eq a)

theorem padding (n m : ℕ) (d : ZMod 7 → ℕ) (h : ∑ a, d a = n*m) :
    ∃ w : Fin n → Word m, ∀ a, ∑ j, count (w j) a = d a := by
  let e : (Fin n × Fin m) ≃ (Σ a, Fin (d a)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  refine ⟨fun j k => (e (j,k)).1,fun a => ?_⟩
  have f := Equiv.sum_comp e (fun z => if z.1 = a then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type,Fintype.sum_sigma] at f
  have z (x : ZMod 7) :
      (∑ _ : Fin (d x), if x = a then 1 else (0:ℕ)) = if x = a then d x else 0 := by
    by_cases h : x = a <;> simp [h]
  simp only [z,Fintype.sum_ite_eq'] at f
  simpa [count] using f


/-- Validity at a single balanced length. The column set may be any finite type. -/
def AtLength (J : Type) [Fintype J] (T : (I → Word m) → K) (b : ℕ) : Prop :=
  ∀ x : J → I → Word m, (∀ t, T (x t) ≠ 0) →
    (∀ i a, ∑ t, count (x t i) a = b) →
    (∀ i j, (∀ t, x t i = x t j) ∨ ∃ t, apart (x t i) (x t j)) →
    ∀ i j t, x t i = x t j

theorem short_test {P : (I → Word m) → Prop}
    (h : ∀ x : I × I → I → Word m, (∀ t, P (x t)) →
      (∀ i j, (∀ t, x t i = x t j) ∨ ∃ t, apart (x t i) (x t j)) →
      ∀ i j t, x t i = x t j) : Safe apart univ P := by
  intro C hc sep i _ j _ w hw
  have choose_one (z : I × I) : ∃ u ∈ C,
      (∀ v ∈ C, v z.1 = v z.2) ∨ apart (u z.1) (u z.2) := by
    rcases sep z.1 (mem_univ _) z.2 (mem_univ _) with e | ⟨u,hu,q⟩
    · exact ⟨w,hw,Or.inl e⟩
    exact ⟨u,hu,Or.inr q⟩
  choose x hx hfar using choose_one
  have eq := h x (fun t => hc _ (hx t)) (by
    intro a b
    rcases hfar (a,b) with e|e
    · exact Or.inl (fun t => e _ (hx t))
    exact Or.inr ⟨(a,b),e⟩)
  rcases hfar (i,j) with e | ⟨k,hk⟩
  · exact e _ hw
  change far (x (i,j) i k) (x (i,j) j k) at hk
  rw [eq i j (i,j)] at hk
  exact (hk.1 (sub_self _)).elim

theorem safe_type {n b : ℕ} {T : (I → Word m) → K}
    (hd : ∀ v, T (fun _ => v) ≠ 0)
    (valid : AtLength ((I × I) ⊕ Fin n) T b)
    (size : (Fintype.card (I × I) + n) * m = 7*b)
    (D : Finset (Word m)) (w : Word m) (same : ∀ u ∈ D, count u = count w)
    (room : ∀ a, Fintype.card (I × I) * count w a ≤ b) :
    Safe apart univ (fun x => restrict T D x ≠ 0) := by
  let d (a) := b - Fintype.card (I × I)*count w a
  have h : ∑ a, d a = n*m := by
    have h1 : ∑ a, (Fintype.card (I × I)*count w a + d a) = ∑ _a : ZMod 7, b :=
      sum_congr rfl fun a _ => Nat.add_sub_of_le (room a)
    rw [sum_add_distrib,←mul_sum,sum_count,sum_const,card_univ,ZMod.card,smul_eq_mul] at h1
    rw [add_mul] at size
    omega
  obtain ⟨pad,hp⟩ := padding n m d h
  apply short_test
  intro x hx sep
  have input (t : I × I) : (∀ i, x t i ∈ D) ∧ T (x t) ≠ 0 := by
    have y := hx t
    unfold restrict at y
    split at y
    · tauto
    contradiction
  let z : ((I × I) ⊕ Fin n) → I → Word m :=
    Sum.elim x (fun t _ => pad t)
  have ok : ∀ t, T (z t) ≠ 0 := by
    rintro (t|t)
    · exact (input t).2
    · exact hd _
  have c (i : I) (a : ZMod 7) : ∑ t, count (z t i) a = b := by
    rw [Fintype.sum_sum_type]
    change (∑ t, count (x t i) a) + (∑ t, count (pad t) a) = _
    have u (t) : count (x t i) a = count w a := congrFun (same _ ((input t).1 i)) a
    simp only [u,hp,sum_const,card_univ,smul_eq_mul]
    exact Nat.add_sub_of_le (room a)
  have p := valid z ok c (by
    intro i j
    rcases sep i j with eq|⟨t,ht⟩
    · left
      rintro (t|t)
      · exact eq t
      · rfl
    · exact Or.inr ⟨Sum.inl t,ht⟩)
  exact fun i j t => p i j (Sum.inl t)

theorem balanced_rank {n b : ℕ} (T : (I → Word m) → K)
    (hd : ∀ v, T (fun _ => v) ≠ 0)
    (valid : AtLength ((I × I) ⊕ Fin n) T b)
    (size : (Fintype.card (I × I) + n) * m = 7*b)
    (room : Fintype.card (I × I) * m ≤ b)
    {i : I} {r : ℕ} (p : Splits T i r) :
    7^m ≤ (m+1)^7 * (2^m * r) := by
  obtain ⟨D,w,t,hs⟩ := large_type m
  have e (a : ZMod 7) : count w a ≤ m :=
    by simpa [count] using card_filter_le univ (fun j => w j = a)
  have safe := safe_type hd valid size D w hs (fun a =>
    (Nat.mul_le_mul_left _ (e a)).trans room)
  refine t.trans (Nat.mul_le_mul_left _ (on_subset _ safe D ?_ (keep D p)))
  intro v hv
  simp [restrict,hv,hd]


set_option exponentiation.threshold 1100 in
theorem clear_polynomial {m : ℕ} (hm : 1000 ≤ m) :
    (m+1)^7 * 20^m < 21^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    have a : 200 * (m+2) ≤ 201 * (m+1) := by omega
    have b := Nat.pow_le_pow_left a 7
    rw [mul_pow,mul_pow] at b
    have c : 201^7 * (20:ℕ) ≤ 200^7 * 21 := by decide
    have p : (m+2)^7 * 20 ≤ (m+1)^7 * 21 := by
      apply le_of_mul_le_mul_left _ (show (0:ℕ) < 200^7 by decide)
      calc
        _ = (200^7 * (m+2)^7) * 20 := by ring
        _ ≤ (201^7 * (m+1)^7) * 20 := Nat.mul_le_mul_right _ b
        _ = (201^7 * 20) * (m+1)^7 := by ring
        _ ≤ (200^7 * 21) * (m+1)^7 := Nat.mul_le_mul_right _ c
        _ = _ := by ring
    calc
      _ = ((m+2)^7 * 20) * 20^m := by rw [pow_succ 20]; ring
      _ ≤ ((m+1)^7 * 21) * 20^m := Nat.mul_le_mul_right _ p
      _ = ((m+1)^7 * 20^m) * 21 := by ring
      _ < 21^m * 21 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := (pow_succ _ _).symm

theorem strict_rate {n b : ℕ} (T : (I → Word m) → K)
    (hd : ∀ v, T (fun _ => v) ≠ 0)
    (valid : AtLength ((I × I) ⊕ Fin n) T b)
    (size : (Fintype.card (I × I) + n) * m = 7*b)
    (room : Fintype.card (I × I) * m ≤ b)
    {i : I} {r : ℕ} (p : Splits T i r) (hm : 1000 ≤ m) :
    10^m < 3^m * r := by
  have h := balanced_rank T hd valid size room p
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m+1)^7 * 2^m from Nat.zero_le _)
  calc
    _ = (m+1)^7 * 20^m := by rw [mul_assoc,←mul_pow,show (2:ℕ)*10=20 by decide]
    _ < 21^m := clear_polynomial hm
    _ = 7^m * 3^m := by rw [←mul_pow,show (7:ℕ)*3=21 by decide]
    _ ≤ ((m+1)^7 * (2^m * r)) * 3^m := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end

end SevenCycle.TensorBalanced

#print axioms SevenCycle.TensorBalanced.on_subset
#print axioms SevenCycle.TensorBalanced.keep
#print axioms SevenCycle.TensorBalanced.sum_count
#print axioms SevenCycle.TensorBalanced.large_type
#print axioms SevenCycle.TensorBalanced.padding
#print axioms SevenCycle.TensorBalanced.short_test
#print axioms SevenCycle.TensorBalanced.safe_type
#print axioms SevenCycle.TensorBalanced.balanced_rank
#print axioms SevenCycle.TensorBalanced.clear_polynomial
#print axioms SevenCycle.TensorBalanced.strict_rate
