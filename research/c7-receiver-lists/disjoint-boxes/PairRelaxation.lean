import PairMixture

/-!
A positive semidefinite pair matrix on any prescribed domain of distinct
words. All row inequalities use actual translates, with no requirement
that a candidate be translation invariant.
-/
namespace SevenCycle.PairRelaxation
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairBox
  SevenCycle.PairMixture
noncomputable section

variable {I V : Type} [DecidableEq I] [Fintype I] [Fintype V]

def Near (x : Vec I) : Prop := ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1
def PSD (X : V → V → ℝ) : Prop :=
  ∀ f : V → ℝ, 0 ≤ ∑ i, ∑ j, f i * f j * X i j

def score (X : V → V → ℝ) : ℝ := ∑ i, ∑ j, X i j

structure Feasible (z : V → Vec I) (U : ℕ → ℝ) (X : V → V → ℝ) : Prop where
  symm : ∀ i j, X i j = X j i
  pos : PSD X
  nn : ∀ i j, 0 ≤ X i j
  trace : ∑ i, X i i = 1
  zero : ∀ i j, i ≠ j → Near (z i-z j) → X i j = 0
  rows : ∀ i (E : Finset I) (v : Vec I), 1 ≤ fixed univ E →
    ∑ j with z i-z j ∈ box univ E v, X i j ≤ U (free univ E) * X i i

structure Budget (n : ℕ) (U : ℕ → ℝ) (Z : ℝ) : Prop where
  nn : 0 ≤ Z
  theta : Z ≤ τ^n
  lower : ∀ d < n, floorCode d ≤ U d
  projection : ∀ s d : ℕ, s+d = n → 1 ≤ s → Z ≤ (7/2:ℝ)^s*U d

def candidate (z : V → Vec I) (η : ℝ) (i j : V) :=
  mixed η (z i-z j) / Fintype.card V

theorem reverse (η : ℝ) (x : Vec I) : mixed η (-x) = mixed η x := by
  simp only [mixed,neg_eq_zero,symmetric]

theorem quadratic {z : V → Vec I} (hz : Function.Injective z) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) (f : V → ℝ) :
    (η * u^(Fintype.card I)) * (∑ i, f i)^2 / Fintype.card V ≤
    ∑ i, ∑ j, f i*f j*candidate z η i j := by
  classical
  simp only [candidate,mul_div_assoc',←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := centered _ univ card_univ V z f
  have hh : 0 ≤ ∑ i, f i * f i * (1-η) :=
    sum_nonneg (fun _ _ => mul_nonneg (mul_self_nonneg _) (by linarith))
  have e (i j : V) :
      f i*f j*mixed η (z i-z j) =
      (if i=j then f i*f i*(1-η) else 0) +
      η*(f i*f j*(K (Fintype.card I) univ (z i-z j) - u^(Fintype.card I))) +
      η * u^(Fintype.card I) * (f i*f j) := by
    simp only [mixed,sub_eq_zero,hz.eq_iff]
    split
    · rename_i h; subst j; ring
    · ring
  simp_rw [e]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,←mul_sum,←sum_mul,←sq]
  simp only [←sum_mul,←sq] at hh
  linarith only [hh,mul_nonneg hη g]

theorem rows_bound {z : V → Vec I} (hz : Function.Injective z) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) (i : V) (E : Finset I) (v : Vec I) :
    ∑ j with z i-z j ∈ box univ E v, mixed η (z i-z j) ≤
    ∑ x ∈ box univ E v, mixed η x := by
  let g := fun j => z i - z j
  have hi : Function.Injective g := fun _ _ h => hz (by dsimp [g] at h; exact sub_right_inj.mp h)
  rw [←sum_image (f:=mixed η) hi.injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2
  · exact fun x _ _ => mixed_nonneg hη hη' x

variable [Nonempty V]

theorem budget_weight {n : ℕ} {U : ℕ → ℝ} {Z : ℝ} (hb : Budget n U Z) :
    0 ≤ 3*Z/(4*τ^n) ∧ 3*Z/(4*τ^n) ≤ 3/4 := by
  have ht := τ_pos
  have hn := hb.nn
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [hb.theta])⟩

theorem build {z : V → Vec I} (hz : Function.Injective z)
    {U : ℕ → ℝ} {Z : ℝ} (hb : Budget (Fintype.card I) U Z) :
    Feasible z U (candidate z (3*Z/(4*τ^(Fintype.card I)))) := by
  obtain ⟨hη,hη'⟩ := budget_weight hb
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · intro i j
    rw [candidate,candidate,←neg_sub (z j) (z i),reverse]
  · intro f
    exact (div_nonneg (mul_nonneg (mul_nonneg hη (pow_nonneg u_pos.le _))
      (sq_nonneg _)) hv.le).trans (quadratic hz hη (by linarith) f)
  · exact fun i j => div_nonneg (mixed_nonneg hη (by linarith) _) hv.le
  · simp [candidate,mixed_zero,hv.ne']
  · intro i j h hn
    rw [candidate,mixed_near _ _ (sub_ne_zero.mpr (hz.ne h)) hn,zero_div]
  · intro i E v he
    simp only [candidate,←sum_div,sub_self,mixed_zero,←mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ hv.le
    apply le_trans (rows_bound hz hη (by linarith) i E v)
    have hs : fixed univ E + free univ E = Fintype.card I := by rw [size,card_univ]
    have hc := price (fixed univ E) (free univ E) (hb.projection _ _ hs he)
    rw [hs] at hc
    exact mixed_box hη hη' E v he (hb.lower _ (by omega)) hc

theorem main {z : V → Vec I} (hz : Function.Injective z)
    {U : ℕ → ℝ} {Z : ℝ} (hb : Budget (Fintype.card I) U Z) :
    ∃ X, Feasible z U X ∧
    (3:ℝ)/4 * Z * (Fintype.card V / (7:ℝ)^Fintype.card I) ≤ score X := by
  refine ⟨_,build hz hb,?_⟩
  obtain ⟨h,h'⟩ := budget_weight hb
  have g := quadratic hz h (by linarith) (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at g
  apply le_trans _ g
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ht := τ_pos
  unfold u
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem full {U : ℕ → ℝ} {Z : ℝ} (hb : Budget (Fintype.card I) U Z) :
    ∃ X, Feasible (id : Vec I → Vec I) U X ∧ 3/4*Z ≤ score X := by
  obtain ⟨X,hX,h⟩ := main (z:=(id : Vec I → Vec I)) Function.injective_id hb
  refine ⟨X,hX,?_⟩
  simpa [Vec,Letter,Fintype.card_fun,ZMod.card] using h

end

end SevenCycle.PairRelaxation

#print axioms SevenCycle.PairRelaxation.reverse
#print axioms SevenCycle.PairRelaxation.quadratic
#print axioms SevenCycle.PairRelaxation.rows_bound
#print axioms SevenCycle.PairRelaxation.budget_weight
#print axioms SevenCycle.PairRelaxation.build
#print axioms SevenCycle.PairRelaxation.main
#print axioms SevenCycle.PairRelaxation.full
