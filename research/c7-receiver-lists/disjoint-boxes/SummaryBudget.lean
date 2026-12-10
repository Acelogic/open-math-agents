import Systematic35
import SeparatorColours

namespace SevenCycle.SummaryBudget
open Finset SevenCycle.ReceiverLists
open SevenCycleFourier (theta theta_pos)
open SevenCycle.SeparatorColours (theta_window)

abbrev Records (I : Type*) (q d : ℕ) := (Fin q → I) × Word d

/-- Each retained pair of records over near remainders has near raw witnesses.
Keeping the remainder and check word embeds all records into an independent code. -/
theorem records_bound {A I : Type*} [Fintype I] {q d r : ℕ} (rawNear : A → A → Prop)
    (summary : A → Records I q d) (out : Records I q d → Word r)
    (works : ∀ x y, rawNear x y → wn (out (summary x)) (out (summary y)) → x=y)
    (witness : ∀ a b : Records I q d, wn a.2 b.2 →
      ∃ x y, summary x=a ∧ summary y=b ∧ rawNear x y) :
    (Fintype.card I : ℝ)^q * 7^d ≤ theta^(d+r) := by
  classical
  let W (a : Records I q d) : Word (d+r) := Fin.append a.2 (out a)
  have apart (a b : Records I q d) (h : wn (W a) (W b)) : a=b := by
    have tail : wn a.2 b.2 := fun i => by simpa [W] using h (Fin.castAdd r i)
    have check : wn (out a) (out b) := fun i => by simpa [W] using h (Fin.natAdd d i)
    obtain ⟨x,y,hx,hy,rel⟩ := witness a b tail
    have same := works x y rel (by simpa only [hx,hy] using check)
    exact hx.symm.trans ((congrArg summary same).trans hy)
  have inj : Function.Injective W := fun a b eq => apart a b (fun i => Or.inl (congrFun eq i))
  let C := univ.image W
  have upper := independent_cap C (by
    intro x hx y hy distinct h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact distinct (congrArg W (apart a b h)))
  have size : C.card = (Fintype.card I)^q * 7^d := by
    rw [show C=univ.image W by rfl, card_image_of_injective _ inj, card_univ]
    simp [Records, Word]
  rw [size] at upper
  exact_mod_cast upper

/-- At the submitted dimensions a 49-response block can occur fewer than once per 48 scales. -/
theorem raw_block_budget {d q t : ℕ} (positive : 0<t) (length : d+5*q=53*t)
    (size : (49:ℝ)^q * 7^d ≤ theta^(d+33*t)) : 48*q<t := by
  let D : ℝ := 10033/10000
  have rate : theta^86 < D * 7^53 :=
    (pow_le_pow_left₀ theta_pos.le theta_window.2.le 86).trans_lt (by norm_num [D])
  have gain : D^48 * 7^5 < 49*theta^5 :=
    (by norm_num [D] : D^48 * 7^5 < 49*(3317667/1000000:ℝ)^5).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) theta_window.1.le 5) (by norm_num))
  have logs := Real.log_le_log (by positivity) size
  have upper := Real.log_lt_log (pow_pos theta_pos 86) rate
  have lower := Real.log_lt_log (by positivity : 0<D^48*7^5) gain
  rw [Real.log_mul (by positivity) (by positivity)] at logs
  rw [Real.log_mul (by norm_num [D]) (by positivity)] at upper
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by norm_num) (pow_pos theta_pos _).ne'] at lower
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at logs upper lower
  have dims : (d:ℝ)+5*q=53*t := by exact_mod_cast length
  have compare : (q:ℝ)*(Real.log 49+5*Real.log theta-5*Real.log 7) ≤
      t*(86*Real.log theta-53*Real.log 7) := by
    nlinarith only [logs,congrArg (fun x : ℝ => x*Real.log theta) dims,
      congrArg (fun x : ℝ => x*Real.log 7) dims]
  by_contra! bad
  have tq : (t:ℝ) ≤ 48*q := by exact_mod_cast bad
  have tp : (0:ℝ)<t := by exact_mod_cast positive
  have qp : 0<q := by omega
  have qp' : (0:ℝ)<q := by exact_mod_cast qp
  have ld : 0 < Real.log D := Real.log_pos (by norm_num [D])
  nlinarith only [compare,mul_lt_mul_of_pos_left upper tp,mul_lt_mul_of_pos_left lower qp',
    mul_le_mul_of_nonneg_right tq ld.le]

abbrev Raw (q d : ℕ) := (Fin q → Systematic35.Word 5) × Word d
abbrev Labels := Systematic35.Letter × Systematic35.Letter

def record {q d : ℕ} (x : Raw q d) : Records Labels q d :=
  (fun i => Systematic35.syndrome (x.1 i), x.2)

def inputNear {q d : ℕ} (x y : Raw q d) : Prop :=
  (∀ i, Systematic35.Near (x.1 i) (y.1 i)) ∧ wn x.2 y.2

theorem syndrome_bound {q d r : ℕ} (out : Records Labels q d → Word r)
    (works : ∀ x y, inputNear x y → wn (out (record x)) (out (record y)) → x=y) :
    (49:ℝ)^q * 7^d ≤ theta^(d+r) := by
  have cap := records_bound inputNear record out works (by
    intro a b tail
    choose x y hx hy near using fun i => Systematic35.syndrome_cross (a.1 i) (b.1 i)
    exact ⟨(x,a.2),(y,b.2),Prod.ext (funext hx) rfl,Prod.ext (funext hy) rfl,near,tail⟩)
  simpa [Labels,Systematic35.Letter,ZMod.card] using cap

theorem only_few_local_syndromes {q d t : ℕ} (ht : 0<t) (len : d+5*q=53*t)
    (out : Records Labels q d → Word (33*t))
    (works : ∀ x y, inputNear x y → wn (out (record x)) (out (record y)) → x=y) :
    48*q<t := raw_block_budget ht len (syndrome_bound out works)

/-- Even a joint nonlinear decoder cannot recode these ten syndromes and the full tail into 34 checks. -/
theorem no_34_recode {t : ℕ} (ht : 0<t) (out : Records Labels (10*t) (3*t) → Word (34*t)) :
    ¬ (∀ x y, inputNear x y → wn (out (record x)) (out (record y)) → x=y) := by
  intro works
  have cap := syndrome_bound out works
  have base : theta^37 < (49:ℝ)^10 * 7^3 :=
    (pow_le_pow_left₀ theta_pos.le theta_window.2.le 37).trans_lt (by norm_num)
  have gain := pow_lt_pow_left₀ base (pow_nonneg theta_pos.le _) ht.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at gain
  rw [show 3*t+34*t=37*t by omega] at cap
  exact gain.not_ge cap

private theorem wn_symm {n : ℕ} {x y : Word n} (h : wn x y) : wn y x := by
  have scalar : ∀ a b : Fin 7, near a b → near b a := by decide +kernel
  exact fun i => scalar _ _ (h i)

abbrev IndependentWords {n : ℕ} (C : Finset (Word n)) :=
  ∀ x ∈ C, ∀ y ∈ C, wn x y → x=y

private theorem near_between_fibers {n K : ℕ} (U V : Finset (Word n))
    (iu : IndependentWords U) (iv : IndependentWords V)
    (cap : ∀ C : Finset (Word n), IndependentWords C → C.card ≤ K)
    (large : K < U.card + V.card) : ∃ x ∈ U, ∃ y ∈ V, wn x y := by
  classical
  by_contra! miss
  have dis : Disjoint U V := disjoint_left.mpr fun a hu hv =>
    miss a hu a hv (fun _ => Or.inl rfl)
  have ind : IndependentWords (U ∪ V) := by
    intro a ha b hb h
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact iu _ ha _ hb h
    · exact (miss _ ha _ hb h).elim
    · exact (miss _ hb _ ha (wn_symm h)).elim
    · exact iv _ ha _ hb h
  have high := cap _ ind
  rw [card_union_of_disjoint dis] at high
  omega

noncomputable def localFiber {d b r : ℕ} (F : Word d → Word b → Word r)
    (z : Word d) (y : Word r) : Finset (Word b) :=
  univ.filter fun u => F z u = y

noncomputable def heavyRecords {d b r : ℕ} (F : Word d → Word b → Word r)
    (K : ℕ) : Finset (Word d × Word r) :=
  univ.filter fun a => K < 2 * (localFiber F a.1 a.2).card

private theorem localFiber_independent {d b r : ℕ} (F : Word d → Word b → Word r)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v)
    (z : Word d) (y : Word r) : IndependentWords (localFiber F z y) := by
  intro u hu v hv rel
  have h1 := (mem_filter.mp hu).2
  have h2 := (mem_filter.mp hv).2
  apply (works z z u v (fun _ => Or.inl rfl) rel ?_).2
  exact fun i => Or.inl (congrFun (h1.trans h2.symm) i)

/-- For any encoder, deleting a raw block and retaining the output fibers larger
than half of its independence bound gives an independent code on the remaining sites. -/
theorem heavy_records_bound {d b r K : ℕ} (F : Word d → Word b → Word r)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v)
    (cap : ∀ C : Finset (Word b), IndependentWords C → C.card ≤ K) :
    ((heavyRecords F K).card : ℝ) ≤ theta^(d+r) := by
  classical
  let W (a : Word d × Word r) : Word (d+r) := Fin.append a.1 a.2
  have inj : Function.Injective W := by
    intro a c eq
    exact Prod.ext (funext fun i => by simpa [W] using congrFun eq (Fin.castAdd r i))
      (funext fun i => by simpa [W] using congrFun eq (Fin.natAdd d i))
  let C := (heavyRecords F K).image W
  have upper := independent_cap C (by
    intro x hx y hy distinct close
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    have tail : wn a.1 c.1 := fun i => by simpa [W] using close (Fin.castAdd r i)
    have checks : wn a.2 c.2 := fun i => by simpa [W] using close (Fin.natAdd d i)
    have aSize := (mem_filter.mp ha).2
    have cSize := (mem_filter.mp hc).2
    obtain ⟨u,hu,v,hv,rel⟩ := near_between_fibers (localFiber F a.1 a.2)
      (localFiber F c.1 c.2) (localFiber_independent F works _ _)
      (localFiber_independent F works _ _) cap (by omega)
    have h1 : F a.1 u=a.2 := (mem_filter.mp hu).2
    have h2 : F c.1 v=c.2 := (mem_filter.mp hv).2
    obtain ⟨hz,hw⟩ := works a.1 c.1 u v tail rel (by simpa only [h1,h2] using checks)
    have middle : F a.1 u = F c.1 v := by rw [hz,hw]
    exact distinct (congrArg W (Prod.ext hz (h1.symm.trans (middle.trans h2)))))
  simpa only [C, card_image_of_injective _ inj] using upper

private theorem slice_count {d b r K : ℕ} (F : Word d → Word b → Word r)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v)
    (cap : ∀ C : Finset (Word b), IndependentWords C → C.card ≤ K) (z : Word d) :
    7^b ≤ (univ.image (F z)).card * (K/2) +
      ((heavyRecords F K).filter (fun a => a.1=z)).card * (K-K/2) := by
  classical
  let I := univ.image (F z)
  let H := I.filter (fun y => K < 2 * (localFiber F z y).card)
  have sized (y) : (localFiber F z y).card ≤ K/2 +
      (if K<2*(localFiber F z y).card then K-K/2 else 0) := by
    have up := cap _ (localFiber_independent F works z y)
    split <;> omega
  have total : 7^b = ∑ y ∈ I, (localFiber F z y).card := by
    simpa [I,localFiber,Word] using card_eq_sum_card_image (F z) univ
  have extras : (∑ y ∈ I, if K < 2*(localFiber F z y).card then K-K/2 else 0) =
      H.card * (K-K/2) := by rw [← sum_filter]; simp [H]
  have subset : H.image (Prod.mk z) ⊆ (heavyRecords F K).filter (fun a => a.1=z) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩
  have hcard := card_le_card subset
  rw [card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)] at hcard
  rw [total]
  calc
    _ ≤ _ := sum_le_sum (s:=I) (fun y _ => sized y)
    _ = I.card * (K/2) + H.card * (K-K/2) := by rw [sum_add_distrib,extras]; simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _

private theorem sparse_context {A B : Type*} [Fintype A] [DecidableEq A]
    (H : Finset (A × B)) (k : ℕ) (small : H.card < Fintype.card A * (k+1)) :
    ∃ z : A, (H.filter (fun a => a.1=z)).card ≤ k := by
  by_contra! fail
  have split : H.card = ∑ z : A, (H.filter (fun a => a.1=z)).card :=
    card_eq_sum_card_fiberwise (s:=H) (t:=univ) (f:=Prod.fst) (fun a _ => mem_univ a.1)
  have lower := sum_le_sum (s:=univ) (fun z _ => show k+1 ≤ (H.filter (fun a => a.1=z)).card from fail z)
  rw [← split] at lower
  exact small.not_ge (by simpa using lower)

private theorem large_local_image {d b r K M P : ℕ} (F : Word d → Word b → Word r)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v)
    (cap : ∀ C : Finset (Word b), IndependentWords C → C.card ≤ K)
    (rate : theta^(d+r) < ((P+1 : ℕ):ℝ) * 7^d)
    (small : M * (K/2) + P * (K-K/2) < 7^b) :
    ∃ z, M < (univ.image (F z)).card := by
  classical
  let H := heavyRecords F K
  have realcap := (heavy_records_bound F works cap).trans_lt rate
  have cardA : Fintype.card (Word d) = 7^d := by simp [Word]
  have natcap : H.card < Fintype.card (Word d) * (P+1) := by
    rw [cardA, Nat.mul_comm]
    exact_mod_cast realcap
  obtain ⟨z,hz⟩ := sparse_context H P natcap
  refine ⟨z,?_⟩
  by_contra! bad
  exact small.not_ge ((slice_count F works cap z).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ bad) (Nat.mul_le_mul_right _ hz)))

private theorem theta81 : theta^81 < 42*(7:ℝ)^48 :=
  (pow_le_pow_left₀ theta_pos.le theta_window.2.le 81).trans_lt (by norm_num)

/-- Every choice of five raw sites has a context needing at least 43 outputs. -/
theorem some_slice_43 (F : Word 48 → Word 5 → Word 33)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v) :
    ∃ z, 43 ≤ (univ.image (F z)).card := by
  apply large_local_image (K:=401) (M:=42) (P:=41) F works _ theta81 (by decide)
  intro C hC
  have upper := independent_cap C (fun x hx y hy ne rel => ne (hC x hx y hy rel))
  have small : theta^5 < 402 :=
    (pow_le_pow_left₀ theta_pos.le theta_window.2.le 5).trans_lt (by norm_num)
  have integral : C.card < 402 := by exact_mod_cast upper.trans_lt small
  omega

/-- The published five-site independence bound of 392 raises the local minimum to 45. -/
theorem some_slice_45_of_cap392 (F : Word 48 → Word 5 → Word 33)
    (works : ∀ z w u v, wn z w → wn u v → wn (F z u) (F w v) → z=w ∧ u=v)
    (cap : ∀ C : Finset (Word 5), IndependentWords C → C.card ≤ 392) :
    ∃ z, 45 ≤ (univ.image (F z)).card :=
  large_local_image (K:=392) (M:=44) (P:=41) F works cap theta81 (by decide)

end SevenCycle.SummaryBudget

#print axioms SevenCycle.SummaryBudget.records_bound
#print axioms SevenCycle.SummaryBudget.raw_block_budget
#print axioms SevenCycle.SummaryBudget.syndrome_bound
#print axioms SevenCycle.SummaryBudget.only_few_local_syndromes
#print axioms SevenCycle.SummaryBudget.no_34_recode
#print axioms SevenCycle.SummaryBudget.heavy_records_bound
#print axioms SevenCycle.SummaryBudget.some_slice_43
#print axioms SevenCycle.SummaryBudget.some_slice_45_of_cap392
