import PairTheta

/-!
Average over all translates to recover the ordinary projection bound.
Every actual code gives a feasible matrix whenever the cylinder caps
are valid. The application to a smaller code uses the injectivity of
the projection outside the fixed positions.
-/
namespace SevenCycle.PairProjection
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairBox
  SevenCycle.PairRelaxation
noncomputable section

variable {I V : Type} [DecidableEq I] [Fintype I] [Fintype V]

theorem swap_edge (x v : Letter) : x ∈ edge v ↔ -v ∈ edge (-x) := by
  revert x v; decide

theorem swap_box (E : Finset I) (v x : Vec I) :
    x ∈ box univ E v ↔ -v ∈ box univ E (-x) := by
  simp only [mem_box,mem_univ,if_true,allowed,Pi.neg_apply]
  apply forall_congr'
  intro i
  split
  · exact swap_edge _ _
  · simp

theorem translations (E : Finset I) (x : Vec I) (c : ℝ) :
    (∑ v, if x ∈ box univ E v then c else 0) =
    (2:ℝ)^fixed univ E * (7:ℝ)^free univ E * c := by
  have e : (∑ v, if x ∈ box univ E v then c else 0) =
      ∑ v, if v ∈ box univ E (-x) then c else 0 := by
    rw [← Equiv.sum_comp (Equiv.neg (Vec I))
      (fun v => if v ∈ box univ E (-x) then c else 0)]
    apply sum_congr rfl
    intro v _
    exact if_congr (swap_box E v x) rfl rfl
  rw [e]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_box]
  norm_num

theorem projection {z : V → Vec I} {U : ℕ → ℝ} {X : V → V → ℝ} (h : Feasible z U X)
    (E : Finset I) (he : 1 ≤ fixed univ E) :
    score X ≤ (7/2:ℝ)^fixed univ E * U (free univ E) := by
  have aux (i : V) :
      (2:ℝ)^fixed univ E * 7^free univ E * (∑ j, X i j) ≤
      7^Fintype.card I * (U (free univ E) * X i i) := by
    have a := sum_le_sum (s:=(univ : Finset (Vec I))) fun v _ => h.rows i E v he
    simp only [sum_filter] at a
    rw [sum_comm] at a
    rw [mul_left_comm _ (U _) (X i i)]
    simpa only [translations,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Vec,
      Fintype.card_fun,Letter,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using a
  have b := sum_le_sum (s:=univ) fun i _ => aux i
  simp only [←mul_sum,h.trace,mul_one] at b
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^fixed univ E * 7^free univ E by positivity)
  apply b.trans
  have count : Fintype.card I = fixed univ E + free univ E := by rw [size,card_univ]
  rw [count,pow_add,div_pow]
  exact le_of_eq (by field_simp)

theorem any_size {z : V → Vec I} {U : ℕ → ℝ} {X : V → V → ℝ} (h : Feasible z U X)
    (s d : ℕ) (hs : 1 ≤ s) (hsize : s+d = Fintype.card I) :
    score X ≤ (7/2:ℝ)^s * U d := by
  obtain ⟨E,_,he⟩ := exists_subset_card_eq (s:=(univ : Finset I))
    (show s ≤ (univ : Finset I).card by rw [card_univ]; omega)
  have hf : fixed univ E = s := by simp [fixed,he]
  have hu : free univ E = d := by
    have h' := size univ E
    rw [card_univ] at h'
    omega
  simpa only [hf,hu] using projection h E (by omega)

def Independent (z : V → Vec I) : Prop :=
  ∀ i j, Near (z i - z j) → i=j

def Caps (U : ℕ → ℝ) : Prop :=
  ∀ (J : Type) [DecidableEq J] [Fintype J] (W : Type) [Fintype W] (v : W → Vec J),
    Independent v → (Fintype.card W : ℝ) ≤ U (Fintype.card J)

theorem common (x y v : Letter) (hx : x ∈ edge v) (hy : y ∈ edge v) :
    x-y=0 ∨ x-y=1 ∨ x-y= -1 := by
  revert x y v; decide

theorem project_code {z : V → Vec I} (hz : Independent z)
    {U : ℕ → ℝ} (hu : Caps U) (i : V) (E : Finset I) (v : Vec I) :
    ((univ.filter fun j => z i-z j ∈ box univ E v).card : ℝ) ≤ U (free univ E) := by
  let J := univ.filter (fun j => j ∉ E)
  let S := univ.filter fun j => z i-z j ∈ box univ E v
  let y : ↥S → Vec ↥J := fun j k => z j.val k.val
  have step : Independent y := by
    intro j k hjk
    apply Subtype.ext
    apply hz
    intro l
    by_cases he : l ∈ E
    · have h (j : ↥S) : z i l - z j.val l ∈ edge (v l) := by
        have h1 := (mem_box _ _ _ _).mp (mem_filter.mp j.property).2 l
        simpa [allowed,he] using h1
      have ho := common _ _ _ (h k) (h j)
      simpa only [Pi.sub_apply,sub_sub_sub_cancel_left] using ho
    · exact hjk ⟨l,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have r := hu ↥J ↥S y step
  rw [Fintype.card_coe,Fintype.card_coe] at r
  exact r

variable [Nonempty V]

theorem genuine {z : V → Vec I} (hz : Independent z) {U : ℕ → ℝ} (hu : Caps U) :
    ∃ X, Feasible z U X ∧ score X = Fintype.card V := by
  let N : ℝ := Fintype.card V
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  refine ⟨fun _ _ => 1/N,⟨fun _ _ => rfl,?_,fun _ _ => by positivity,?_,?_,?_⟩,?_⟩
  · intro f
    simp only [←mul_sum,←sum_mul,←sq]
    positivity
  · simp [N,show (Fintype.card V : ℝ) ≠ 0 from hn.ne']
  · intro i j he h
    exact (he (hz i j h)).elim
  · intro i E v _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (project_code hz hu i E v) (by positivity)
  · simp [score,N,show (Fintype.card V : ℝ) ≠ 0 from hn.ne']

end

end SevenCycle.PairProjection

#print axioms SevenCycle.PairProjection.swap_edge
#print axioms SevenCycle.PairProjection.swap_box
#print axioms SevenCycle.PairProjection.translations
#print axioms SevenCycle.PairProjection.projection
#print axioms SevenCycle.PairProjection.any_size
#print axioms SevenCycle.PairProjection.common
#print axioms SevenCycle.PairProjection.project_code
#print axioms SevenCycle.PairProjection.genuine
