import ThreeOrbit
import ThreeTest

/-!
Pass from words of constant composition to the indexing permutation
group. The multiplicity cancels from the score. The next step will
compress duplicate vertices in the moment matrices as well.
-/
namespace SevenCycle.ThreeBalanced
open Finset SevenCycle.PairSeed SevenCycle.PairBalanced SevenCycle.FlatProduct
  SevenCycle.ThreeSpace SevenCycle.ThreeKernel SevenCycle.ThreeContract SevenCycle.ThreePull
  SevenCycle.ThreeOrbit SevenCycle.ThreeTest
noncomputable section
variable {m : ℕ}

theorem numerical (n : ℕ) (h : 140 ≤ n) :
    (1000:ℝ)*5^n*((n:ℝ)+1)^7 ≤ 7^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : (140:ℝ) ≤ n := by exact_mod_cast hn
    have d : ((n:ℝ)+1+1)^7 ≤ (101/100*((n:ℝ)+1))^7 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [Nat.cast_succ,pow_succ,pow_succ (7:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left d (by positivity))
    rw [mul_pow]
    linarith only [ih,show (0:ℝ) ≤ 7^n by positivity]

theorem populated (m : ℕ) : (balanced m).Nonempty := by
  apply card_pos.mp
  have x := density m
  by_contra h
  have g := Nat.eq_zero_of_not_pos h
  rw [g,mul_zero] at x
  exact (not_lt.mpr x) (by positivity)

theorem dense (m : ℕ) :
    (7:ℝ)^(7*m) ≤ ((7:ℝ)*m+1)^7*(balanced m).card := by
  exact_mod_cast density m

theorem enough {x : W (7*m)} (hx : x ∈ balanced m) (hm : 20 ≤ m) :
    (1000:ℝ) * times x * 5^(Fintype.card (Fin (7*m))) ≤ size (Rot (7*m)) := by
  have e := numerical (7*m) (by omega)
  push_cast at e
  have r : (1000:ℝ)*5^(7*m) ≤ (balanced m).card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((7:ℝ)*m+1)^7)
    rw [mul_comm ((balanced m).card:ℝ)]
    exact e.trans (dense m)
  rw [Fintype.card_fin,ThreeOrbit.split hx,mul_right_comm]
  exact mul_le_mul_of_nonneg_right r (by positivity)

theorem cancel {x : W (7*m)} (hx : x ∈ balanced m) :
    τ^(7*m) / (100*((7:ℝ)*m+1)^7) ≤
      size (Rot (7*m)) / (times x * rate (Fintype.card (Fin (7*m)))) / 100 := by
  have t : 0 < (times x:ℝ) := by exact_mod_cast (show 0 < times x from repeats x)
  have d := dense m
  have p := τ_pos
  rw [Fintype.card_fin,ThreeOrbit.split hx,rate,div_pow]
  field_simp
  linarith only [d]

theorem expanded (hm : 20 ≤ m) :
    ∃ (x : W (7*m)) (f : Rot (7*m) → ℝ) (A : Rot (7*m) → Rot (7*m) → ℝ), x ∈ balanced m ∧ Test (turn x) f A ∧
      τ^(7*m) / (100*((7:ℝ)*m+1)^7) ≤ ∑ y, f y := by
  obtain ⟨x,hx⟩ := populated m
  obtain ⟨f,A,h,d⟩ := possible (many x) (repeats x) (invariant x) (enough hx hm)
  exact ⟨x,f,A,hx,h,(cancel hx).trans d⟩

end

end SevenCycle.ThreeBalanced

#print axioms SevenCycle.ThreeBalanced.numerical
#print axioms SevenCycle.ThreeBalanced.populated
#print axioms SevenCycle.ThreeBalanced.dense
#print axioms SevenCycle.ThreeBalanced.enough
#print axioms SevenCycle.ThreeBalanced.cancel
#print axioms SevenCycle.ThreeBalanced.expanded
