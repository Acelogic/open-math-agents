import FlatWitness

/-!
The weighted independence inequalities seen by a proposed difference
distribution on a region. The proof works for an arbitrary projection
whose fibers have bounded size. No product shape of the fibers is needed.
-/
namespace SevenCycle.FlatCover
open Finset SevenCycle.PairSeed SevenCycle.FlatProduct SevenCycle.FlatWitness
noncomputable section

variable {I J : Type}

def Code (C : Finset (Words I)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Close (x-y)

def Price (B : Finset (Words I)) (r : ℝ) : Prop :=
  ∀ w : Words I → ℝ, (∀ x, 0 ≤ w x) → ∀ M : ℝ, 0 ≤ M →
    (∀ C ⊆ B, Code C → ∑ x ∈ C, w x ≤ M) →
      ∑ x ∈ B, w x ≤ r*M

theorem by_cover {Ω : Type} [Fintype Ω] (B : Finset (Words I))
    (good : Ω → Words I → Prop) [∀ a, DecidablePred (good a)]
    (m : ℕ) (hm : 0 < m)
    (count : ∀ x ∈ B, ((univ : Finset Ω).filter (fun a => good a x)).card = m)
    (ok : ∀ a, Code (B.filter (good a))) :
    Price B ((Fintype.card Ω : ℝ) / m) := by
  intro w _ M _ h
  have p : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  have e (x : Words I) (hx : x ∈ B) : w x * (m:ℝ) = ∑ a : Ω, if good a x then w x else 0 := by
    rw [←sum_filter,sum_const,count x hx,nsmul_eq_mul,mul_comm]
  rw [sum_mul,sum_congr rfl e,sum_comm]
  calc
    _ ≤ ∑ _a : Ω, M := by
      apply sum_le_sum
      intro a _
      rw [←sum_filter]
      exact h _ (filter_subset _ _) (ok a)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem projection [DecidableEq J] [Fintype J]
    (B : Finset (Words I)) (π : Words I → Words J)
    {b : ℕ} (label : Words I → Fin b)
    (sep : ∀ x ∈ B, ∀ y ∈ B, Close (x-y) → Close (π x - π y))
    (inj : ∀ x ∈ B, ∀ y ∈ B, label x = label y → π x = π y → x = y)
    (D : Finset (Words J)) (nz : D.Nonempty) (ind : Code D) :
    Price B ((b:ℝ)*7^(Fintype.card J)/(D.card:ℝ)) := by
  let accepts (a : Fin b × Words J) (x : Words I) := label x = a.1 ∧ π x + a.2 ∈ D
  have cnt (x : Words I) (_ : x ∈ B) :
      ((univ : Finset (Fin b × Words J)).filter (fun a => accepts a x)).card = D.card := by
    apply card_bij' (fun a _ => π x+a.2) (fun d _ => (label x, d-π x))
    · intro a ha
      exact (mem_filter.mp ha).2.2
    · intro d hd
      exact mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩
    · intro a ha
      exact Prod.ext (mem_filter.mp ha).2.1 (by simp)
    · intro d _
      simp
  have code (a : Fin b × Words J) : Code (B.filter (accepts a)) := by
    intro x hx y hy hn close
    obtain ⟨xb,lx,xD⟩ := mem_filter.mp hx
    obtain ⟨yb,ly,yD⟩ := mem_filter.mp hy
    have hne : π x + a.2 ≠ π y + a.2 :=
      fun h => hn (inj x xb y yb (lx.trans ly.symm) (add_right_cancel h))
    apply ind _ xD _ yD hne
    rw [add_sub_add_right_eq_sub]
    exact sep x xb y yb close
  have z := by_cover B accepts D.card (card_pos.mpr nz) cnt code
  simpa [Words,Fintype.card_fun,Letter,ZMod.card] using z

theorem combine [Fintype I] [DecidableEq I] {L : Type} (s : Finset L)
    (B : L → Finset (Words I)) (r : L → ℝ) (hp : ∀ i ∈ s, Price (B i) (r i)) :
    Price (s.biUnion B) (∑ i ∈ s, r i) := by
  intro w hw M m h
  rw [sum_mul]
  have sub (i : L) (hi : i ∈ s) : B i ⊆ s.biUnion B :=
    fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  calc
    _ ≤ ∑ i ∈ s, ∑ x ∈ B i, w x := by
      clear sub hp h
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [biUnion_insert, sum_insert hi]
        have a : (∑ x ∈ B i ∪ s.biUnion B, w x) + (∑ x ∈ B i ∩ s.biUnion B, w x) =
            (∑ x ∈ B i, w x) + (∑ x ∈ s.biUnion B, w x) := sum_union_inter
        have e : 0 ≤ ∑ x ∈ B i ∩ s.biUnion B, w x := sum_nonneg (fun x _ => hw x)
        linarith only [a,e,ih]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact hp i hi w hw M m (fun c hc => h c (hc.trans (sub i hi)))


variable [Fintype I] [DecidableEq I]

theorem respect {t : ℕ} {f : Words I → ℝ} (hf : Witness t f)
    {B : Finset (Words I)} {r : ℝ} (hp : Price B r)
    (hr : (9/5)*u^(Fintype.card I) * r ≤ 1) (w : Words I → ℝ)
    {M : ℝ} (h : ∀ C ⊆ B, Code C → (∀ x ∈ C, ¬ Close x) → ∑ x ∈ C, w x ≤ M) :
    ∑ x ∈ B.erase 0, w x * f x ≤ M := by
  classical
  let ok (x : Words I) := ¬ Close x ∧ 0 ≤ w x
  let pr (x : Words I) := if ok x then w x else 0
  have nn (x : Words I) : 0 ≤ pr x := by
    unfold pr
    split
    · rename_i e; exact e.2
    · exact le_rfl
  have m : 0 ≤ M := by
    simpa using h ∅ (empty_subset _) (by simp [Code]) (by simp)
  have bound (C : Finset (Words I)) (sub : C ⊆ B) (code : Code C) :
      ∑ x ∈ C, pr x ≤ M := by
    unfold pr
    rw [←sum_filter]
    apply h _ ((filter_subset _ _).trans sub)
    · exact fun x hx y hy => code _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    · exact fun x hx => (mem_filter.mp hx).2.1
  have price := hp pr nn M m bound
  let d := 9/5*u^(Fintype.card I)
  have d0 : 0 ≤ d := mul_nonneg (by norm_num) (pow_nonneg u_pos.le _)
  calc
    _ ≤ ∑ x ∈ B.erase 0, d*pr x := by
      apply sum_le_sum
      intro x hx
      by_cases near : Close x
      · rw [hf.vanish _ near (mem_erase.mp hx).1,mul_zero]
        exact mul_nonneg d0 (nn x)
      by_cases pos : 0 ≤ w x
      · rw [show pr x = w x by exact if_pos ⟨near,pos⟩,mul_comm]
        exact mul_le_mul_of_nonneg_right (hf.range _ near).2 pos
      apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (hf.nonneg _))
      exact mul_nonneg d0 (nn x)
    _ ≤ ∑ x ∈ B, d*pr x := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun x _ _ => mul_nonneg d0 (nn x))
    _ ≤ d*(r*M) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left price d0
    _ ≤ M := by rw [←mul_assoc]; exact mul_le_of_le_one_left m hr

theorem test_witness {t : ℕ} {f : Words I → ℝ} (hf : Witness t f)
    {B : Finset (Words I)} {r : ℝ} (hp : Price B r)
    (hr : (9/5)*u^(Fintype.card I) * r ≤ 1) (w : Words I → ℝ) :
    ∃ C ⊆ B, Code C ∧ (∀ x ∈ C, ¬ Close x) ∧
      (∑ x ∈ B.erase 0, w x * f x) ≤ ∑ x ∈ C, w x := by
  classical
  let L := B.powerset.filter fun C => Code C ∧ ∀ x ∈ C, ¬ Close x
  have nz : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Code], by simp⟩⟩
  obtain ⟨C,hC,m⟩ := exists_max_image L (fun C => ∑ x ∈ C, w x) nz
  obtain ⟨sub,ind,far⟩ := mem_filter.mp hC
  refine ⟨C,mem_powerset.mp sub,ind,far,respect hf hp hr w ?_⟩
  intro D hD d g
  exact m D (mem_filter.mpr ⟨mem_powerset.mpr hD,d,g⟩)

end

end SevenCycle.FlatCover

#print axioms SevenCycle.FlatCover.by_cover
#print axioms SevenCycle.FlatCover.projection
#print axioms SevenCycle.FlatCover.combine
#print axioms SevenCycle.FlatCover.respect
#print axioms SevenCycle.FlatCover.test_witness
