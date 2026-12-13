import Mathlib

/-!
Cut ranks for controlled tensor tests on the seven-cycle.
The one-letter dimension argument is the fractional Haemers odd-cycle
obstruction of Bukh and Cox, used here with conditional dimensions.
-/

namespace SevenCycle.TensorCuts
open Module Submodule LinearMap Finset
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Space (K V : Type) [Field K] [AddCommGroup V] [Module K V] := Submodule K V
abbrev Word (m : ℕ) := Fin m → ZMod 7

abbrev far (a b : ZMod 7) : Prop := a - b ≠ 0 ∧ a - b ≠ 1 ∧ a - b ≠ -1

def apart {m : ℕ} (x y : Word m) : Prop := ∃ i, far (x i) (y i)

def vol (c : ℕ) (U : Space K V) : ℕ := c * finrank K U

theorem vol_mono (c : ℕ) {U W : Space K V} (h : U ≤ W) : vol c U ≤ vol c W :=
  Nat.mul_le_mul_left _ (Submodule.finrank_mono h)

theorem vol_add (c : ℕ) (U W : Space K V) :
    vol c (U ⊔ W) + vol c (U ⊓ W) = vol c U + vol c W := by
  unfold vol
  rw [← Nat.mul_add, ← Nat.mul_add, Submodule.finrank_sup_add_finrank_inf_eq]

theorem gain {c d : ℕ} {U W Z : Space K V} (h : W ≤ Z)
    (hd : vol c Z + d ≤ vol c (Z ⊔ U)) :
    vol c W + d ≤ vol c (W ⊔ U) := by
  have a := vol_mono c (inf_le_inf h (le_refl U))
  have b := vol_add c W U
  have e := vol_add c Z U
  omega

theorem separate_letter {c d : ℕ} (U Z : ZMod 7 → Space K V) (L W : Space K V)
    (base : L ≤ W) (up : ∀ i, U i ≤ W) (low : ∀ i, L ≤ Z i)
    (kill : ∀ i j, far i j → U j ≤ Z i)
    (diag : ∀ i, vol c (Z i) + d ≤ vol c (Z i ⊔ U i)) :
    2 * vol c L + 7 * d ≤ 2 * vol c W := by
  have one (i) := gain (low i) (diag i)
  have pair (i j : ZMod 7) (h : far j i) :=
    gain (sup_le (low j) (kill j i h)) (diag j)
  have four (i j a b : ZMod 7) (h1 : far a i) (h2 : far a j)
      (h3 : far b i) (h4 : far b j) (h5 : far b a) :
      vol c (L ⊔ U i ⊔ U j) + 2*d ≤ vol c W := by
    have x := gain (sup_le (sup_le (low a) (kill a i h1)) (kill a j h2)) (diag a)
    have y := gain (sup_le (sup_le (sup_le (low b) (kill b i h3)) (kill b j h4))
      (kill b a h5)) (diag b)
    have z := vol_mono c (sup_le (sup_le (sup_le (sup_le base (up i)) (up j)) (up a)) (up b))
    omega
  have left := four 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have right := four 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have sub : L ⊔ U 1 ≤ (L ⊔ U 0 ⊔ U 1) ⊓ (L ⊔ U 1 ⊔ U 2) := by
    exact le_inf (sup_le (le_sup_left.trans le_sup_left) le_sup_right) le_sup_left
  have un : L ⊔ U 0 ⊔ U 2 ≤ (L ⊔ U 0 ⊔ U 1) ⊔ (L ⊔ U 1 ⊔ U 2) := by
    exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have mid := vol_add c (L ⊔ U 0 ⊔ U 1) (L ⊔ U 1 ⊔ U 2)
  have h1 := vol_mono c sub
  have h2 := vol_mono c un
  have h3 := one 0
  have h4 := one 1
  have h5 := pair 0 2 (by decide)
  omega


def push {m : ℕ} (i : ZMod 7) (x : Word m) : Word (m+1) :=
  Fin.cons (α:=fun _ => ZMod 7) i x

theorem separate_words {m d : ℕ} (U Z : Word m → Space K V) (L W : Space K V)
    (base : L ≤ W) (up : ∀ x, U x ≤ W) (low : ∀ x, L ≤ Z x)
    (kill : ∀ x y, apart x y → U y ≤ Z x)
    (diag : ∀ x, finrank K (Z x) + d ≤ finrank K ↥(Z x ⊔ U x)) :
    vol (2^m) L + 7^m * d ≤ vol (2^m) W := by
  induction m generalizing L W with
  | zero =>
    let z : Word 0 := 0
    have h := gain (c:=1) (d:=d) (U:= U z) (low z) (by simpa [vol] using diag z)
    simpa using h.trans (vol_mono 1 (sup_le base (up z)))
  | succ m ih =>
    let A := fun i => ⨆ x : Word m, U (push i x)
    let B := fun i => ⨅ x : Word m, Z (push i x)
    have ha (i) : A i ≤ W := iSup_le fun _ => up _
    have hb (i) : L ≤ B i := le_iInf fun _ => low _
    have koff (i j) (hf : far i j) : A j ≤ B i := by
      refine iSup_le fun y => le_iInf fun x => kill _ _ ⟨0,?_⟩
      simpa [push] using hf
    have next (i) : vol (2^m) (B i) + 7^m*d ≤ vol (2^m) (B i ⊔ A i) := by
      refine ih (fun x => U (push i x)) (fun x => Z (push i x)) (B i) (B i ⊔ A i)
        le_sup_left (fun x => ?_) (fun x => ?_) ?_ (fun x => diag (push i x))
      · exact (le_iSup (fun y => U (push i y)) x).trans le_sup_right
      · exact iInf_le (fun y => Z (push i y)) x
      · rintro x y ⟨j,hj⟩
        exact kill _ _ ⟨j.succ,by simpa [push] using hj⟩
    have q := separate_letter A B L W base ha hb koff next
    simp only [vol,pow_succ'] at q ⊢
    simpa only [mul_assoc] using q

variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem rank_increment (u : X →ₗ[K] V) (g : V →ₗ[K] Y) :
    finrank K g.ker + finrank K (g.comp u).range ≤ finrank K ↥(g.ker ⊔ u.range) := by
  let S := g.ker ⊔ u.range
  let f := g.comp S.subtype
  have h : (g.comp u).range ≤ f.range := by
    rintro _ ⟨x,rfl⟩
    have hx : u x ∈ S := (show u.range ≤ S from le_sup_right) (mem_range_self u x)
    exact ⟨⟨_,hx⟩,rfl⟩
  have e : f.ker.map S.subtype = g.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      have hs : x ∈ S := (show g.ker ≤ S from le_sup_left) hx
      exact ⟨⟨x,hs⟩, hx,rfl⟩
  have h' := Submodule.finrank_mono h
  have k := Submodule.finrank_map_subtype_eq S f.ker
  rw [e] at k
  change _ ≤ finrank K S
  have q := f.finrank_range_add_finrank_ker
  omega

theorem controlled_cut {m d : ℕ} (u : Word m → X →ₗ[K] V) (g : Word m → V →ₗ[K] Y)
    (kill : ∀ x y, apart x y → (g x).comp (u y) = 0)
    (diag : ∀ x, d ≤ finrank K ((g x).comp (u x)).range) :
    7^m * d ≤ 2^m * finrank K V := by
  have h := separate_words (fun x => (u x).range) (fun x => (g x).ker) ⊥ ⊤
    bot_le (fun _ => le_top) (fun _ => bot_le)
    (fun x y hxy => LinearMap.range_le_ker_iff.mpr (kill x y hxy))
    (fun x => le_trans (Nat.add_le_add_left (diag x) _) (rank_increment (u x) (g x)))
  simpa [vol] using h


/-- Only monotonicity and submodularity are needed. -/
structure Budget {α : Type} (H : Set α → ℝ) : Prop where
  mono : Monotone H
  sub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B

theorem budget_letter (H : Set (ZMod 7) → ℝ) (f : Budget H) (g : ZMod 7 → ℝ)
    (hg : ∀ i B, (∀ j ∈ B, far i j) → H B + g i ≤ H (insert i B)) :
    (∑ i, g i) ≤ 2 * (H Set.univ - H ∅) := by
  have one (i) : H ∅ + g i ≤ H {i} := by simpa using hg i ∅ (by simp)
  have two : H {0} + g 2 ≤ H {2,0} := by
    exact hg 2 {0} (by simp only [Set.mem_singleton_iff,forall_eq]; decide)
  have four (i j a b : ZMod 7) (h1 : far a i) (h2 : far a j)
      (h3 : far b i) (h4 : far b j) (h5 : far b a) :
      H {i,j} + g a + g b ≤ H Set.univ := by
    have x := hg a {i,j} (by
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> assumption)
    have y := hg b {a,i,j} (by
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl <;> assumption)
    exact (add_le_add_left x _).trans (y.trans (f.mono (Set.subset_univ _)))
  have left := four 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have right := four 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have mid := f.sub {0,1} {1,2}
  have iu := f.mono (show ({2,0}:Set (ZMod 7)) ⊆ {0,1} ∪ {1,2} by
    intro a; simp; tauto)
  have ii := f.mono (show ({1}:Set (ZMod 7)) ⊆ {0,1} ∩ {1,2} by
    intro a; simp; tauto)
  have all : (univ : Finset (ZMod 7)) = {0,1,2,3,4,5,6} := by decide
  rw [all]
  simp only [sum_insert (by decide : (0:ZMod 7) ∉ ({1,2,3,4,5,6}:Finset (ZMod 7))),
    sum_insert (by decide : (1:ZMod 7) ∉ ({2,3,4,5,6}:Finset (ZMod 7))),
    sum_insert (by decide : (2:ZMod 7) ∉ ({3,4,5,6}:Finset (ZMod 7))),
    sum_insert (by decide : (3:ZMod 7) ∉ ({4,5,6}:Finset (ZMod 7))),
    sum_insert (by decide : (4:ZMod 7) ∉ ({5,6}:Finset (ZMod 7))),
    sum_insert (by decide : (5:ZMod 7) ∉ ({6}:Finset (ZMod 7))),sum_singleton]
  linarith only [one 0,one 1,two,mid,iu,ii,left,right]

def firstPart {m : ℕ} (B : Set (ZMod 7)) : Set (Word (m+1)) := {x | x 0 ∈ B}

def prepend {m : ℕ} (B : Set (ZMod 7)) (i : ZMod 7) (S : Set (Word m)) :
    Set (Word (m+1)) := {x | x 0 ∈ B ∨ x 0 = i ∧ Fin.tail x ∈ S}

theorem budget_prepend {m : ℕ} {H : Set (Word (m+1)) → ℝ} (h : Budget H)
    (B : Set (ZMod 7)) (i : ZMod 7) : Budget (fun S => H (prepend B i S)) where
  mono := by
    intro A C e
    apply h.mono
    intro x hx
    exact hx.imp_right fun t => ⟨t.1,e t.2⟩
  sub := by
    intro A C
    have ha : prepend B i (A ∪ C) = prepend B i A ∪ prepend B i C := by
      ext x; simp only [prepend,Set.mem_ofPred_eq,Set.mem_union]; tauto
    have hb : prepend B i (A ∩ C) = prepend B i A ∩ prepend B i C := by
      ext x; simp only [prepend,Set.mem_ofPred_eq,Set.mem_inter_iff]; tauto
    rw [ha,hb]
    exact h.sub _ _

theorem prepend_insert {m : ℕ} (B : Set (ZMod 7)) (i : ZMod 7)
    (x : Word m) (S : Set (Word m)) :
    prepend B i (insert x S) = insert (push i x) (prepend B i S) := by
  ext y
  have eq : y = push i x ↔ y 0 = i ∧ Fin.tail y = x := by
    constructor
    · rintro rfl; simp [push]
    · rintro ⟨rfl,rfl⟩; exact (Fin.cons_self_tail y).symm
  simp only [prepend,Set.mem_ofPred_eq,Set.mem_insert_iff,eq]
  tauto

/-- Weighted conditional gains add at a loss of exactly 2 per coordinate. -/
theorem budget_words {m : ℕ} (H : Set (Word m) → ℝ) (h : Budget H) (g : Word m → ℝ)
    (hg : ∀ x B, (∀ y ∈ B, apart x y) → H B + g x ≤ H (insert x B)) :
    (∑ x, g x) ≤ 2^m * (H Set.univ - H ∅) := by
  induction m with
  | zero =>
    let z : Word 0 := 0
    have all : insert z (∅ : Set (Word 0)) = Set.univ := by ext x; simp [Subsingleton.elim x z]
    have t := hg z ∅ (by simp)
    rw [all] at t
    have hu : (univ : Finset (Word 0)) = {z} := by
      ext x
      simp only [mem_univ,mem_singleton,true_iff]
      exact Subsingleton.elim _ _
    rw [hu,sum_singleton,pow_zero,one_mul]
    linarith
  | succ m ih =>
    let F := fun B => (2:ℝ)^m * H (firstPart B)
    let w := fun i => ∑ x : Word m, g (push i x)
    have hf : Budget F := by
      constructor
      · intro A B e
        exact mul_le_mul_of_nonneg_left (h.mono (fun y (hy : y 0 ∈ A) => e hy)) (by positivity)
      · intro A B
        unfold F
        rw [←mul_add,←mul_add]
        exact mul_le_mul_of_nonneg_left (h.sub (firstPart A) (firstPart B)) (by positivity)
    have step (i B) (e : ∀ j ∈ B, far i j) : F B + w i ≤ F (insert i B) := by
      have s := ih _ (budget_prepend h B i) (fun x => g (push i x)) (by
        intro x A ha
        rw [prepend_insert]
        refine hg _ _ fun y hy => ?_
        rcases hy with hi|⟨hi,hs⟩
        · exact ⟨0, by simpa [push] using e (y 0) hi⟩
        obtain ⟨j,hj⟩ := ha (Fin.tail y) hs
        exact ⟨j.succ,by simpa [push,Fin.tail] using hj⟩)
      have full : prepend B i (Set.univ : Set (Word m)) = firstPart (insert i B) := by
        ext y; simp [prepend,firstPart,or_comm]
      have zero : prepend B i (∅ : Set (Word m)) = firstPart B := by
        ext y; simp [prepend,firstPart]
      rw [full,zero,mul_sub] at s
      unfold F w
      linarith
    have t := budget_letter F hf w step
    have full : firstPart (m:=m) Set.univ = Set.univ := by ext; simp [firstPart]
    have zero : firstPart (m:=m) ∅ = ∅ := by ext; simp [firstPart]
    unfold F at t
    rw [full,zero,←mul_sub,←mul_assoc,←pow_succ'] at t
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => ZMod 7)) g,Fintype.sum_prod_type]
    exact t


theorem combined_gains {m : ℕ} (H : Set (Word m) → ℝ) (h : Budget H)
    (g : Word m → ℝ) (hg : ∀ x B, (∀ y ∈ B, apart x y) → H B + g x ≤ H (insert x B))
    {d cap : ℝ} (hl : 7^m * d ≤ ∑ x, g x) (hr : H Set.univ - H ∅ ≤ cap) :
    (7/2:ℝ)^m * d ≤ cap := by
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm cap]
  exact le_trans hl ((budget_words H h g hg).trans (mul_le_mul_of_nonneg_left hr (by positivity)))

theorem noisy_cut {m : ℕ} (H : Set (Word m) → ℝ) (h : Budget H)
    (loss : Word m → ℝ) {d r b e : ℝ}
    (hg : ∀ x B, (∀ y ∈ B, apart x y) → H B + (d - loss x) ≤ H (insert x B))
    (err : ∑ x, loss x ≤ 7^m*d*e)
    (cap : H Set.univ - H ∅ ≤ (b+1)*r) :
    (7/2:ℝ)^m * (d*(1-e)) ≤ (b+1)*r := by
  refine combined_gains H h (fun x => d-loss x) hg ?_ cap
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have c : (Fintype.card (Word m) : ℝ) = 7^m := by simp [Word,ZMod.card]
  rw [c]
  linarith only [err]

theorem log_cost {m : ℕ} {a b : ℝ} (hb : 0 < b)
    (hr : 7^m * b ≤ 2^m * a) :
    m * Real.log (7/2) ≤ Real.log a - Real.log b := by
  have h : (7/2:ℝ)^m * b ≤ a := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm a]
    exact hr
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hb.ne',Real.log_pow] at l
  exact le_sub_iff_add_le.mpr l

/-- Each index j represents a cut. k j counts the split control groups. -/
theorem product_cost {I : Type} [Fintype I] (mass : I → ℝ) (k : I → ℕ)
    (before after : I → ℝ) (hm : ∀ i, 0 ≤ mass i) {rate : ℝ} (hr : 0 ≤ rate)
    (diag : ∀ i, after i ≤ before i)
    (clean : ∀ i, k i = 0 → rate ≤ before i - after i) :
    (∑ i, mass i * (1 - (k i:ℝ))) * rate ≤
    ∑ i, mass i * before i - ∑ i, mass i * after i := by
  rw [sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hm i)
  by_cases h : k i = 0
  · simpa [h] using clean i h
  have one : (1:ℝ) ≤ k i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr one) hr)
    (sub_nonneg.mpr (diag i))

theorem mixed_cost {I J : Type} [Fintype I] (mass : I → ℝ) (k : I → ℕ)
    (before : J → I → ℝ) (after envelope : I → ℝ) {rate penalty : ℝ}
    (hm : ∀ i, 0 ≤ mass i) (hr : 0 ≤ rate)
    (diag : ∀ i, after i ≤ envelope i + penalty)
    (clean : ∀ i, k i = 0 → rate ≤ envelope i + penalty - after i)
    (j : J) :
    (∑ i, mass i * (1 - (k i:ℝ))) * rate ≤
      (∑ i, mass i * before j i) - (∑ i, mass i * after i) +
        (∑ i, mass i * (envelope i - before j i)) + (∑ i, mass i) * penalty := by
  have f := product_cost mass k (fun i => envelope i + penalty) after hm hr diag clean
  simp only [mul_add,sum_add_distrib,← sum_mul] at f
  simp only [mul_sub,sum_sub_distrib] at f ⊢
  linarith

end

end SevenCycle.TensorCuts

#print axioms SevenCycle.TensorCuts.vol_mono
#print axioms SevenCycle.TensorCuts.vol_add
#print axioms SevenCycle.TensorCuts.gain
#print axioms SevenCycle.TensorCuts.separate_letter
#print axioms SevenCycle.TensorCuts.separate_words
#print axioms SevenCycle.TensorCuts.rank_increment
#print axioms SevenCycle.TensorCuts.controlled_cut
#print axioms SevenCycle.TensorCuts.budget_letter
#print axioms SevenCycle.TensorCuts.budget_prepend
#print axioms SevenCycle.TensorCuts.prepend_insert
#print axioms SevenCycle.TensorCuts.budget_words
#print axioms SevenCycle.TensorCuts.combined_gains
#print axioms SevenCycle.TensorCuts.noisy_cut
#print axioms SevenCycle.TensorCuts.log_cost
#print axioms SevenCycle.TensorCuts.product_cost
#print axioms SevenCycle.TensorCuts.mixed_cost
