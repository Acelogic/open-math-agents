import PairProjection

/-!
The lower requirements on the projection caps follow from elementary
code constructions. Combine them with the upper and lower certificates.
-/
namespace SevenCycle.PairActual
open Finset SevenCycle.PairSeed SevenCycle.PairKernel SevenCycle.PairRelaxation
  SevenCycle.PairProjection SevenCycle.PairMixture
noncomputable section

def ExistsCode (n : ℕ) (M : ℝ) : Prop :=
  ∃ (I V : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : Fintype V) (z : V → Vec I),
    Fintype.card I = n ∧ (Fintype.card V:ℝ) = M ∧ Independent z

theorem join {m n : ℕ} {M N : ℝ} (h : ExistsCode m M) (g : ExistsCode n N) :
    ExistsCode (m+n) (M*N) := by
  obtain ⟨I,V,_,_,_,x,rfl,rfl,hx⟩ := h
  obtain ⟨J,W,_,_,_,y,rfl,rfl,hy⟩ := g
  refine ⟨I ⊕ J,V × W,inferInstance,inferInstance,inferInstance,
    fun p => Sum.elim (x p.1) (y p.2),by simp,by simp,?_⟩
  intro a b h
  exact Prod.ext (hx _ _ fun i => h (Sum.inl i)) (hy _ _ fun j => h (Sum.inr j))

theorem empty : ExistsCode 0 1 := by
  exact ⟨Fin 0,Unit,inferInstance,inferInstance,inferInstance,fun _ _ => 0,
    by simp,by simp,fun _ _ _ => Subsingleton.elim _ _⟩

theorem single : ExistsCode 1 3 := by
  refine ⟨Fin 1,Fin 3,inferInstance,inferInstance,inferInstance,
    fun i _ => ![(0:Letter),2,4] i,by simp,by simp,?_⟩
  unfold Independent Near
  decide

def ten : Fin 10 → Vec (Fin 2) :=
  ![![0,0],![0,2],![1,4],![2,0],![2,2],![3,4],![4,1],![4,6],![5,3],![6,5]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem double : ExistsCode 2 10 := by
  refine ⟨Fin 2,Fin 10,inferInstance,inferInstance,inferInstance,ten,
    by simp,by simp,?_⟩
  unfold Independent Near
  decide

theorem lower (d : ℕ) : ExistsCode d (floorCode d) := by
  induction d using Nat.twoStepInduction with
  | zero => exact empty
  | one => exact single
  | more d h _ => simpa only [floorCode, Nat.add_comm 2 d] using join double h

theorem necessary {U : ℕ → ℝ} (h : Caps U) {n : ℕ} {M : ℝ} (c : ExistsCode n M) :
    M ≤ U n := by
  obtain ⟨I,V,_,_,_,z,rfl,rfl,hz⟩ := c
  exact h I V z hz

def Limit (n : ℕ) (U : ℕ → ℝ) (Z : ℝ) :=
  0 ≤ Z ∧ Z ≤ τ^n ∧ ∀ s d : ℕ, s+d=n → 1 ≤ s → Z ≤ (7/2:ℝ)^s * U d

theorem allowed {n : ℕ} {U : ℕ → ℝ} {Z : ℝ} (h : Caps U) (hZ : Limit n U Z) :
    Budget n U Z :=
  ⟨hZ.1,hZ.2.1,fun d _ => necessary h (lower d),hZ.2.2⟩

theorem two_sided (n : ℕ) {U : ℕ → ℝ} (h : Caps U) :
    (∀ X, Feasible (id : Vec (Fin n) → Vec (Fin n)) U X → Limit n U (score X)) ∧
    (∀ Z, Limit n U Z → ∃ X, Feasible (id : Vec (Fin n) → Vec (Fin n)) U X ∧
      3/4*Z ≤ score X) := by
  constructor
  · intro X hx
    refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx.nn _ _, ?_,?_⟩
    · simpa using PairTheta.upper hx
    · intro s d he hs
      exact any_size hx s d hs (by simpa using he)
  · intro Z hZ
    exact full (allowed h (by simpa using hZ))

end

end SevenCycle.PairActual

#print axioms SevenCycle.PairActual.join
#print axioms SevenCycle.PairActual.empty
#print axioms SevenCycle.PairActual.single
#print axioms SevenCycle.PairActual.double
#print axioms SevenCycle.PairActual.lower
#print axioms SevenCycle.PairActual.necessary
#print axioms SevenCycle.PairActual.allowed
#print axioms SevenCycle.PairActual.two_sided
