import PhaseBudget
import PhaseOutputs

/-!
The common grid assertion at the systematic 53-to-33 parameters. There
is no restriction on the alphabet maps beyond separation of the messages.
-/
namespace SevenCycle.PhaseSystematic
open Finset Classical SevenCycle.PhaseCore SevenCycle.PhaseGrid SevenCycle.PhaseMatching
  SevenCycle.PhaseRegions SevenCycle.PhaseBudget SevenCycle.PhaseOutputs
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X]

def enough (P R T : Finset I) (k : ℕ) : Prop :=
  11*k < 3*P.card ∧ 7*k < 6*(P ∩ R).card ∧ k < 12*(P ∩ T).card

theorem three (S : Finset (Point I)) {k : ℕ} (R T : Finset I)
    (n : Fintype.card I = 86*k) (r : R.card = 53*k) (d : T.card = 33*k) :
    ∃ D ⊆ S, (S.card : ℚ) ≤ D.card + 3*base^k ∧
      ∀ x ∈ D, ∀ A : Grid I, fits A x →
        ∃ P, Complete D A P ∧ enough P R T k := by
  let Z : Fin 3 → Finset I := ![univ,R,T]
  let w : Fin 3 → ℕ := ![11*k/3,7*k/6,k/12]
  obtain ⟨D,m,g,p⟩ := simultaneous S Z w
  refine ⟨D,m,?_,?_⟩
  · have bc : ∀ i, ((region (Z i) (w i)).card : ℚ) ≤ base^k := by
      intro i
      fin_cases i
      · exact whole I n
      · exact data R n r
      · exact checks T n d
    have e := sum_le_sum (s:=univ) (fun i _ => bc i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
    refine le_trans ?_ (add_le_add_right e (D.card:ℚ))
    exact_mod_cast g
  · intro x hx A h
    obtain ⟨P,c,b⟩ := p x hx _ h
    have g₀ : 11*k/3 < P.card := by simpa [Z,w] using b 0
    have g₁ : 7*k/6 < (P ∩ R).card := b 1
    have g₂ : k/12 < (P ∩ T).card := b 2
    exact ⟨P,c,by unfold enough; omega⟩

theorem realize {S : Finset (Point I)} {P : Finset I} {c : X → Point I}
    {A : Choices I} (s : S ⊆ outputs c) (p : Complete S (cells A) P) (g : spaced A) :
    ∃ f : (P → Fin 3) → X, Function.Injective f ∧
      ∀ r, ∃ b, send c (f r,b) ∈ S ∧ fits (cells A) (send c (f r,b)) ∧
        ∀ i : P, send c (f r,b) i.val = A i.val (r i) := by
  let y (r : P → Fin 3) (i : I) := A i (if h : i ∈ P then r ⟨i,h⟩ else 0)
  have e (r : P → Fin 3) : ∃ z : X × Switch I, send c z ∈ S ∧ fits (cells A) (send c z) ∧
      ∀ i : P, send c z i.val = A i.val (r i) := by
    have j : fits (cells A) (y r) := fun i =>
      mem_image.mpr ⟨_,mem_univ _,rfl⟩
    obtain ⟨z,m,u,v⟩ := p (y r) j
    obtain ⟨l,_,rfl⟩ := mem_image.mp (s m)
    exact ⟨l,m,u,fun i => by simpa [y,i.property] using v i.val i.property⟩
  choose f hf using e
  refine ⟨fun r => (f r).1,?_,fun r => ⟨(f r).2,hf r⟩⟩
  intro r d eq
  funext i
  change (f r).1 = (f d).1 at eq
  refine g i.val _ _ (c (f r).1 i.val) ((f r).2 i.val) ((f d).2 i.val)
    ((hf r).2.2 i).symm ?_
  rw [eq]
  exact ((hf d).2.2 i).symm

theorem many_outputs {c : X → Point I} (h : Code c) {k : ℕ}
    (size : Fintype.card X = 7^(53*k)) (n : Fintype.card I = 86*k) :
    base^k = ((outputs c).card : ℚ) * (20/21)^k := by
  rw [volume h,size,n]
  simp only [base,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem common {c : X → Point I} (h : Code c) {k : ℕ}
    (size : Fintype.card X = 7^(53*k)) (R T : Finset I)
    (n : Fintype.card I = 86*k) (r : R.card = 53*k) (d : T.card = 33*k) :
    ∃ D ⊆ outputs c, (1-3*((20:ℚ)/21)^k)*(outputs c).card ≤ (D.card:ℚ) ∧
      ∀ x ∈ D, ∀ A : Choices I, spaced A → fits (cells A) x →
        ∃ P, enough P R T k ∧ ∃ f : (P → Fin 3) → X, Function.Injective f ∧
          ∀ a, ∃ b, send c (f a,b) ∈ D ∧ fits (cells A) (send c (f a,b)) ∧
            ∀ i : P, send c (f a,b) i.val = A i.val (a i) := by
  obtain ⟨D,s,w,b⟩ := three (outputs c) R T n r d
  refine ⟨D,s,?_,?_⟩
  · rw [many_outputs h size n] at w
    linarith only [w]
  · intro x hx A q ha
    obtain ⟨P,e,u⟩ := b x hx _ ha
    exact ⟨P,u,realize s e q⟩

end

end SevenCycle.PhaseSystematic

#print axioms SevenCycle.PhaseSystematic.three
#print axioms SevenCycle.PhaseSystematic.realize
#print axioms SevenCycle.PhaseSystematic.many_outputs
#print axioms SevenCycle.PhaseSystematic.common
