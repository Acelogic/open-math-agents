import TensorCuts

/-!
A finite counting proof of the information inequality for noisy broadcasts.
All expectations below are sums over equiprobable binary strings, without
the common normalizing factor. No probabilistic independence of errors is used.
-/
namespace SevenCycle.TensorInformation
open Finset SevenCycle.TensorCuts
noncomputable section
open Classical

variable {I B : Type} [Fintype I]
abbrev Bits (I : Type) := I → Bool

def cell (Y : Bits I → B) (S : Finset I) (x : Bits I) : Finset (Bits I) :=
  univ.filter fun y => Y x = Y y ∧ ∀ i ∉ S, x i = y i

def size (Y : Bits I → B) (S : Finset I) (x : Bits I) : ℝ := (cell Y S x).card

def uncertainty (Y : Bits I → B) (S : Finset I) : ℝ :=
  ∑ x, Real.log (size Y S x)

def info (Y : Bits I → B) (S : Finset I) : ℝ :=
  Fintype.card (Bits I) * (S.card:ℝ) * Real.log 2 - uncertainty Y S

theorem cell_mem {Y : Bits I → B} {S : Finset I} {x y : Bits I} :
    y ∈ cell Y S x ↔ Y x = Y y ∧ ∀ i ∉ S, x i = y i := by simp [cell]

theorem self_mem (Y : Bits I → B) (S : Finset I) (x : Bits I) :
    x ∈ cell Y S x := cell_mem.mpr ⟨rfl,fun _ _ => rfl⟩

theorem size_pos (Y : Bits I → B) (S : Finset I) (x : Bits I) : 0 < size Y S x := by
  unfold size
  exact_mod_cast (card_pos.mpr ⟨x,self_mem Y S x⟩ : 0 < (cell Y S x).card)

theorem cell_symm {Y : Bits I → B} {S : Finset I} {x y : Bits I}
    (h : y ∈ cell Y S x) : x ∈ cell Y S y := by
  obtain ⟨e,q⟩ := cell_mem.mp h
  exact cell_mem.mpr ⟨e.symm,fun i hi => (q i hi).symm⟩

theorem cell_trans {Y : Bits I → B} {S : Finset I} {x y z : Bits I}
    (h : y ∈ cell Y S x) (k : z ∈ cell Y S y) : z ∈ cell Y S x := by
  obtain ⟨e,q⟩ := cell_mem.mp h
  obtain ⟨f,w⟩ := cell_mem.mp k
  exact cell_mem.mpr ⟨e.trans f,fun i hi => (q i hi).trans (w i hi)⟩

theorem cell_mono {S T : Finset I} {Y : Bits I → B} {x y : Bits I} (h : S ⊆ T)
    (p : y ∈ cell Y S x) : y ∈ cell Y T x := by
  obtain ⟨e,q⟩ := cell_mem.mp p
  exact cell_mem.mpr ⟨e,fun i hi => q i (fun a => hi (h a))⟩

theorem size_eq {Y : Bits I → B} {S : Finset I} {x y : Bits I}
    (h : y ∈ cell Y S x) : size Y S y = size Y S x := by
  have e : cell Y S y = cell Y S x :=
    Finset.ext fun _ => ⟨cell_trans h,cell_trans (cell_symm h)⟩
  rw [size,size,e]

theorem inside (Y : Bits I → B) (S : Finset I) (U : Finset (Bits I))
    (h : ∀ x ∈ U, ∀ y ∈ U, y ∈ cell Y S x) :
    ∑ x ∈ U, 1 / size Y S x ≤ 1 := by
  by_cases hn : U.Nonempty
  · obtain ⟨y,hy⟩ := hn
    have sub : U ⊆ cell Y S y := fun x hx => h y hy x hx
    calc
      _ = ∑ _x ∈ U, 1 / size Y S y :=
        sum_congr rfl fun x hx => by rw [size_eq (sub hx)]
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one (size_pos _ _ _)]
        exact Nat.cast_le.mpr (card_le_card sub)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem log_compare {α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ x, 0 < p x)
    (h : ∑ x, p x ≤ (Fintype.card α:ℝ)) : ∑ x, Real.log (p x) ≤ 0 := by
  calc
    _ ≤ ∑ x, (p x - 1) := sum_le_sum fun x _ => Real.log_le_sub_one_of_pos (hp x)
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr h

theorem double_count (Y : Bits I → B) (S : Finset I) (p : Bits I → ℝ) :
    ∑ x, size Y S x * p x = ∑ y, ∑ x ∈ cell Y S y, p x := by
  simp only [cell,size,sum_filter]
  rw [sum_comm (s:=univ) (t:=univ) (f:= fun y x =>
    if Y y = Y x ∧ ∀ i ∉ S, y i = x i then p x else 0)]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  congr 3
  ext y
  simp [eq_comm]

theorem sub_count (Y : Bits I → B) (S T : Finset I) (y : Bits I) :
    ∑ x ∈ cell Y S y, size Y T x / size Y (S ∩ T) x ≤ size Y (S ∪ T) y := by
  let D := cell Y (S ∪ T) y
  have sub (x : Bits I) (hx : x ∈ cell Y S y) : cell Y T x ⊆ D :=
    fun z hz => cell_trans (cell_mono subset_union_left hx) (cell_mono subset_union_right hz)
  calc
    _ = ∑ x ∈ cell Y S y, ∑ z ∈ D, if z ∈ cell Y T x then
          1 / size Y (S ∩ T) x else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub x hx),sum_const,nsmul_eq_mul]
      simp [size,div_eq_mul_inv]
    _ ≤ ∑ _z ∈ D, (1:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      rw [←sum_filter]
      apply inside
      intro a ha b hb
      obtain ⟨hay,haz⟩ := mem_filter.mp ha
      obtain ⟨hby,hbz⟩ := mem_filter.mp hb
      obtain ⟨h1,q1⟩ := cell_mem.mp (cell_trans (cell_symm hay) hby)
      have q2 := (cell_mem.mp (cell_trans haz (cell_symm hbz))).2
      refine cell_mem.mpr ⟨h1,fun i hi => ?_⟩
      by_cases h : i ∈ S
      · exact q2 i (fun u => hi (mem_inter.mpr ⟨h,u⟩))
      exact q1 i h
    _ = _ := by simp [D,size]

theorem supermodular (Y : Bits I → B) (S T : Finset I) :
    uncertainty Y S + uncertainty Y T ≤ uncertainty Y (S ∪ T) + uncertainty Y (S ∩ T) := by
  let p := fun x => (size Y T x / size Y (S ∩ T) x) / size Y (S ∪ T) x
  have count : ∑ x, size Y S x * p x ≤ (Fintype.card (Bits I):ℝ) := by
    rw [double_count]
    calc
      _ ≤ ∑ _y : Bits I, (1:ℝ) := by
        apply sum_le_sum
        intro y _
        calc
          _ = ∑ x ∈ cell Y S y, (size Y T x / size Y (S ∩ T) x) / size Y (S ∪ T) y :=
            sum_congr rfl fun x hx => by
              unfold p
              rw [size_eq (cell_mono (T:=S ∪ T) subset_union_left hx)]
          _ ≤ 1 := by
            rw [← sum_div,div_le_one (size_pos _ _ _)]
            exact sub_count Y S T y
      _ = _ := by simp
  have h := log_compare _ (fun x => mul_pos (size_pos _ _ _)
    (div_pos (div_pos (size_pos _ _ _) (size_pos _ _ _)) (size_pos _ _ _))) count
  simp only [Real.log_mul (size_pos _ _ _).ne' (div_pos (div_pos (size_pos _ _ _)
    (size_pos _ _ _)) (size_pos _ _ _)).ne',
    Real.log_div (div_pos (size_pos _ _ _) (size_pos _ _ _)).ne' (size_pos _ _ _).ne',
    Real.log_div (size_pos _ _ _).ne' (size_pos _ _ _).ne',sum_add_distrib,sum_sub_distrib] at h
  unfold uncertainty
  linarith


theorem predict_bound (Y : Bits I → B) (S : Finset I) {i : I} (hi : i ∉ S)
    (p : Bits I → Bool → ℝ)
    (hp : ∀ x b, 0 < p x b) (sum1 : ∀ x, ∑ b, p x b = 1)
    (consistent : ∀ x y, x ∈ cell Y (insert i S) y → p x = p y) :
    (Fintype.card (Bits I):ℝ) * Real.log 2 + ∑ x, Real.log (p x (x i)) ≤
      info Y (insert i S) - info Y S := by
  have local_bound (y : Bits I) :
      ∑ x ∈ cell Y (insert i S) y, p x (x i) / size Y S x ≤ 1 := by
    calc
      _ = ∑ b : Bool, p y b * ∑ x ∈ (cell Y (insert i S) y).filter (fun x => x i = b),
          1 / size Y S x := by
        simp only [sum_filter,mul_sum,mul_ite,mul_zero]
        rw [sum_comm]
        refine sum_congr rfl fun x hx => ?_
        simp [consistent x y hx,div_eq_mul_inv]
      _ ≤ ∑ b, p y b := by
        refine sum_le_sum fun b _ => mul_le_of_le_one_right (hp y b).le ?_
        apply inside
        intro a ha c hc
        obtain ⟨hy,e1⟩ := mem_filter.mp ha
        obtain ⟨hz,e2⟩ := mem_filter.mp hc
        obtain ⟨q,t⟩ := cell_mem.mp (cell_trans (cell_symm hy) hz)
        refine cell_mem.mpr ⟨q,fun j hj => ?_⟩
        by_cases e : j = i
        · rw [e,e1,e2]
        exact t _ (by simp [e,hj])
      _ = 1 := sum1 y
  have count : ∑ x, size Y (insert i S) x * (p x (x i) / size Y S x) ≤
      (Fintype.card (Bits I):ℝ) := by
    rw [double_count]
    simpa using sum_le_sum (s:=univ) (fun y _ => local_bound y)
  have h := log_compare _ (fun x => mul_pos (size_pos _ _ _) (div_pos (hp _ _) (size_pos _ _ _))) count
  simp only [Real.log_mul (size_pos _ _ _).ne' (div_pos (hp _ _) (size_pos _ _ _)).ne',
    Real.log_div (hp _ _).ne' (size_pos _ _ _).ne',sum_add_distrib,sum_sub_distrib] at h
  simp only [info,uncertainty,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith

theorem info_mono (Y : Bits I → B) {S T : Finset I} (h : S ⊆ T) : info Y S ≤ info Y T := by
  have aux (P : Finset I) : info Y S ≤ info Y (S ∪ P) := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert i P hp ih =>
      rw [union_insert]
      by_cases hi : i ∈ S ∪ P
      · rwa [insert_eq_of_mem hi]
      have z := predict_bound Y (S ∪ P) hi (fun _ _ => 1/2)
        (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ _ _ => rfl)
      simp only [sum_const,card_univ,nsmul_eq_mul,one_div,Real.log_inv] at z
      linarith
  simpa [union_eq_right.mpr h] using aux T

theorem info_sub (Y : Bits I → B) (S T : Finset I) :
    info Y (S ∪ T) + info Y (S ∩ T) ≤ info Y S + info Y T := by
  have h := supermodular Y S T
  have c : ((S ∪ T).card:ℝ) + (S ∩ T).card = (S.card:ℝ) + T.card :=
    by exact_mod_cast card_union_add_card_inter S T
  unfold info
  linarith only [h,congrArg (fun a : ℝ => Fintype.card (Bits I) * a * Real.log 2) c]

theorem info_empty (Y : Bits I → B) : info Y ∅ = 0 := by
  have h (x : Bits I) : cell Y ∅ x = {x} := by
    ext y
    rw [cell_mem,mem_singleton]
    exact ⟨fun q => funext fun i => (q.2 i (by simp)).symm,by rintro rfl; simp⟩
  simp [info,uncertainty,size,h]

theorem info_top [Fintype B] [Nonempty B] (Y : Bits I → B) :
    info Y univ ≤ (Fintype.card (Bits I):ℝ) * Real.log (Fintype.card B) := by
  let n := (Fintype.card (Bits I):ℝ)
  let k := (Fintype.card B:ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hk : 0 < k := by unfold k; positivity
  have c : ∑ x, 1 / size Y univ x ≤ k := by
    calc
      _ = ∑ b : B, ∑ x ∈ univ.filter (fun x => Y x = b), 1 / size Y univ x := by
        simp only [sum_filter]
        rw [sum_comm]
        simp
      _ ≤ ∑ _b : B, (1:ℝ) := by
        refine sum_le_sum fun b _ => inside _ _ _ ?_
        intro x hx y hy
        rw [cell_mem,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
        simp
      _ = k := by simp [k]
  have e : ∑ x, (n/k)*(1 / size Y univ x) ≤ n := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left c (div_pos hn hk).le).trans_eq (div_mul_cancel₀ _ hk.ne')
  have h := log_compare _ (fun x =>
    mul_pos (div_pos hn hk) (div_pos zero_lt_one (size_pos _ _ _))) e
  simp only [Real.log_mul (div_pos hn hk).ne' (div_pos zero_lt_one (size_pos _ _ _)).ne',
    Real.log_div hn.ne' hk.ne',Real.log_div one_ne_zero (size_pos _ _ _).ne',Real.log_one,
    sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul] at h
  have a : Real.log n = (Fintype.card I:ℝ)*Real.log 2 := by
    simp [n,Bits,Real.log_pow]
  rw [a] at h
  simp only [info,uncertainty,card_univ]
  unfold k at h
  linarith


def stake (a b : Bool) : ℝ := if a = b then 4/5 else 1/5

theorem stake_pos (a b : Bool) : 0 < stake a b := by unfold stake; split <;> norm_num

theorem stake_sum (a : Bool) : ∑ b, stake a b = 1 := by
  cases a <;> norm_num [stake,Fintype.sum_bool]

theorem payoff (a b : Bool) :
    Real.log 2 * (1/2 - 2 * (if a = b then 0 else 1)) ≤
      Real.log 2 + Real.log (stake a b) := by
  have p := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ (2*(4/5))^2)
  rw [Real.log_pow,Real.log_mul (by norm_num) (by norm_num)] at p
  have q := Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (1/5:ℝ) ≠ 0)
  rw [show (4:ℝ) * (1/5) = 4/5 by norm_num,show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at q
  norm_num only [Nat.cast_ofNat] at p q
  unfold stake
  split <;> linarith

def estimate (Y : Bits I → B) (S : Finset I) (i : I)
    (good : Bits I → Prop) (x : Bits I) : Bool :=
  decide (∃ z ∈ cell Y S x, good z ∧ z i = true)

theorem estimate_eq (Y : Bits I → B) {S : Finset I} (i : I)
    (good : Bits I → Prop) {x y : Bits I} (h : x ∈ cell Y S y) :
    estimate Y S i good x = estimate Y S i good y := by
  have e : cell Y S x = cell Y S y :=
    Finset.ext fun _ => ⟨cell_trans h,cell_trans (cell_symm h)⟩
  unfold estimate
  simp only [e]

theorem predict_good (Y : Bits I → B) (S : Finset I) (i : I)
    (good : Bits I → Prop)
    (decodes : ∀ x y, y ∈ cell Y S x → good x → good y → x i = y i)
    (x : Bits I) (hx : good x) : estimate Y S i good x = x i := by
  unfold estimate
  cases e : x i with
  | true => exact decide_eq_true ⟨x,self_mem _ _ _,hx,e⟩
  | false =>
    apply decide_eq_false
    rintro ⟨z,hz,hg,ht⟩
    exact Bool.false_ne_true (e.symm.trans ((decodes x z hz hx hg).trans ht))


theorem gain_bit (Y : Bits I → B) (S : Finset I) {i : I} (hi : i ∉ S)
    (c e : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (loss : Bits I → ℝ) (hl : ∀ x, 0 ≤ loss x)
    (hmean : ∑ x, loss x ≤ Fintype.card (Bits I)*e)
    (decodes : ∀ x y, y ∈ cell Y (insert i S) x → loss x < c → loss y < c → x i = y i) :
    (Fintype.card (Bits I):ℝ) * Real.log 2 * (c/2-2*e) ≤
      info Y (insert i S) - info Y S := by
  let good := fun x => loss x < c
  let a := estimate Y (insert i S) i good
  have h := predict_bound Y S hi (fun x => stake (a x)) (fun _ => stake_pos _)
    (fun _ => stake_sum _) (fun _ _ hz => congrArg stake (estimate_eq _ _ _ hz))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have line (x : Bits I) :
      Real.log 2 * (c/2-2*loss x) ≤ c * (Real.log 2 + Real.log (stake (a x) (x i))) := by
    have he : c * (if a x = x i then (0:ℝ) else 1) ≤ loss x := by
      split
      · simpa using hl x
      · rename_i hne
        rw [mul_one]
        exact not_lt.mp (fun z => hne (predict_good _ _ _ good decodes _ z))
    exact (show _ ≤ c * (Real.log 2 * (1/2 - 2 * (if a x = x i then (0:ℝ) else 1))) by
      linarith only [mul_le_mul_of_nonneg_left he h2.le]).trans
        (mul_le_mul_of_nonneg_left (payoff _ _) hc)
  have total := sum_le_sum (s:=univ) (fun x _ => line x)
  rw [←mul_sum,←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  have q := info_mono Y (subset_insert i S)
  apply le_trans _ (mul_le_of_le_one_left (sub_nonneg.mpr q) hc')
  apply le_trans _ (mul_le_mul_of_nonneg_left h hc)
  linarith only [total,mul_le_mul_of_nonneg_left hmean h2.le]

variable {m : ℕ}

def bucket (lab : I → Word m) (S : Set (Word m)) : Finset I :=
  univ.filter fun i => lab i ∈ S

theorem bucket_mem {lab : I → Word m} {S : Set (Word m)} {i : I} :
    i ∈ bucket lab S ↔ lab i ∈ S := by simp [bucket]

theorem bucket_budget (Y : Bits I → B) (lab : I → Word m) :
    Budget (fun S => info Y (bucket lab S)) := by
  constructor
  · intro S T h
    exact info_mono Y (fun i hi => bucket_mem.mpr (h (bucket_mem.mp hi)))
  · intro S T
    have hu : bucket lab (S ∪ T) = bucket lab S ∪ bucket lab T := by
      ext i
      simp [bucket_mem]
    have hn : bucket lab (S ∩ T) = bucket lab S ∩ bucket lab T := by
      ext i
      simp [bucket_mem]
    rw [hu,hn]
    exact info_sub _ _ _

def hidden (lab : I → Word m) (i j : I) : Prop :=
  lab i = lab j ∨ apart (lab i) (lab j)

theorem gains (Y : Bits I → B) (lab : I → Word m) (g : I → ℝ)
    (hm : ∀ i S, i ∉ S → (∀ j ∈ S, hidden lab i j) →
      g i ≤ info Y (insert i S) - info Y S) :
    ∑ i, g i ≤ 2^m * info Y univ := by
  let G (w : Word m) := ∑ i ∈ univ.filter (fun i => lab i = w), g i
  have step (w : Word m) (S : Set (Word m)) (hs : ∀ z ∈ S, apart w z) :
      info Y (bucket lab S) + G w ≤ info Y (bucket lab (insert w S)) := by
    have hn : w ∉ S := by
      intro h
      obtain ⟨i,hi⟩ := hs _ h
      exact hi.1 (sub_self _)
    have aux (T : Finset I) (hT : ∀ j ∈ T, lab j = w) :
        info Y (bucket lab S) + ∑ j ∈ T, g j ≤ info Y (T ∪ bucket lab S) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        have e := hT i (mem_insert_self _ _)
        have hsub := ih (fun j hj => hT j (mem_insert_of_mem hj))
        have a : i ∉ T ∪ bucket lab S := by simp [hi,bucket_mem,e,hn]
        have q := hm i _ a (by
          intro j hj
          unfold hidden
          rw [e]
          rcases mem_union.mp hj with h|h
          · exact Or.inl (hT _ (mem_insert_of_mem h)).symm
          · exact Or.inr (hs _ (bucket_mem.mp h)))
        rw [sum_insert hi,insert_union]
        linarith
    have t := aux (univ.filter fun i => lab i = w) (fun _ hi => (mem_filter.mp hi).2)
    have e : (univ.filter fun i => lab i = w) ∪ bucket lab S = bucket lab (insert w S) := by
      ext i
      simp [bucket_mem]
    rw [e] at t
    exact t
  have t := budget_words _ (bucket_budget Y lab) G step
  have he : bucket lab ∅ = ∅ := by ext; simp [bucket_mem]
  have hu : bucket lab Set.univ = univ := by ext; simp [bucket_mem]
  have s : ∑ w, G w = ∑ i, g i := by
    simp only [G,sum_filter]
    rw [sum_comm]
    simp
  rwa [s,he,hu,info_empty,sub_zero] at t

theorem broadcast [Fintype B] [Nonempty B] (Y : Bits I → B) (lab : I → Word m)
    (c e : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1)
    (loss : I → Bits I → ℝ) (hl : ∀ i x, 0 ≤ loss i x)
    (hmean : ∀ i, ∑ x, loss i x ≤ Fintype.card (Bits I)*e i)
    (decodes : ∀ i x y, Y x = Y y → (∀ j, ¬ hidden lab i j → x j = y j) →
      loss i x < c i → loss i y < c i → x i = y i) :
    Real.log 2 * (∑ i, (c i / 2 - 2 * e i)) ≤ 2^m * Real.log (Fintype.card B) := by
  let g (i : I) := (Fintype.card (Bits I):ℝ) * Real.log 2 * (c i / 2 - 2 * e i)
  have p := gains Y lab g (by
    intro i S hi hs
    apply gain_bit Y S hi _ _ (hc i) (hc' i) (loss i) (hl i) (hmean i)
    intro x y h
    obtain ⟨a,b⟩ := cell_mem.mp h
    apply decodes i x y a
    intro j hj
    apply b
    intro eq
    rcases mem_insert.mp eq with rfl | h'
    · exact hj (Or.inl rfl)
    exact hj (hs _ h'))
  simp only [g,← mul_sum] at p
  have b := mul_le_mul_of_nonneg_left (info_top Y) (show 0 ≤ (2:ℝ)^m by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Bits I) by positivity)
  linarith only [p,b]

end

end SevenCycle.TensorInformation

#print axioms SevenCycle.TensorInformation.cell_mem
#print axioms SevenCycle.TensorInformation.self_mem
#print axioms SevenCycle.TensorInformation.size_pos
#print axioms SevenCycle.TensorInformation.cell_symm
#print axioms SevenCycle.TensorInformation.cell_trans
#print axioms SevenCycle.TensorInformation.cell_mono
#print axioms SevenCycle.TensorInformation.size_eq
#print axioms SevenCycle.TensorInformation.inside
#print axioms SevenCycle.TensorInformation.log_compare
#print axioms SevenCycle.TensorInformation.double_count
#print axioms SevenCycle.TensorInformation.sub_count
#print axioms SevenCycle.TensorInformation.supermodular
#print axioms SevenCycle.TensorInformation.predict_bound
#print axioms SevenCycle.TensorInformation.info_mono
#print axioms SevenCycle.TensorInformation.info_sub
#print axioms SevenCycle.TensorInformation.info_empty
#print axioms SevenCycle.TensorInformation.info_top
#print axioms SevenCycle.TensorInformation.stake_pos
#print axioms SevenCycle.TensorInformation.stake_sum
#print axioms SevenCycle.TensorInformation.payoff
#print axioms SevenCycle.TensorInformation.estimate_eq
#print axioms SevenCycle.TensorInformation.predict_good
#print axioms SevenCycle.TensorInformation.gain_bit
#print axioms SevenCycle.TensorInformation.bucket_mem
#print axioms SevenCycle.TensorInformation.bucket_budget
#print axioms SevenCycle.TensorInformation.gains
#print axioms SevenCycle.TensorInformation.broadcast
