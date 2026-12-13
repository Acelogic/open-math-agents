import ThreeTest
import FlatMaximum

/-!
At full length the same exponential rate as Lovász is attainable
in the three-point test, with all the fixed-cardinality equations.
-/
namespace SevenCycle.ThreeWhole
open Finset SevenCycle.PairSeed SevenCycle.FlatProduct SevenCycle.ThreeSpace
  SevenCycle.ThreePull SevenCycle.ThreeContract SevenCycle.ThreeTest SevenCycle.ThreeKernel
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cardinal : size (Words I) = 7^(Fintype.card I) := by
  simp [size,Words,Letter,ZMod.card]

theorem large {n : ℕ} (hn : 21 ≤ n) : (1000:ℝ)*5^n ≤ 7^n := by
  have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num) hn
  have w : (5/7:ℝ)^21 ≤ 1/1000 := by norm_num
  have z := e.trans w
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num)] at z
  linarith

theorem original : Fibers (id : Words I → Words I) 1 := by
  intro v
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm

theorem feasible (hn : 21 ≤ Fintype.card I) :
    ∃ f A, Test (id : Words I → Words I) f A ∧ τ^(Fintype.card I) / 100 ≤ ∑ x, f x := by
  have h : Invariant (id : Words I → Words I) := fun x y => by simp
  have n : (1000:ℝ)*(1:ℕ)*5^(Fintype.card I) ≤ size (Words I) := by
    rw [cardinal,Nat.cast_one,mul_one]
    exact large hn
  obtain ⟨f,A,b,c⟩ := possible original le_rfl h n
  refine ⟨f,A,b,?_⟩
  rw [cardinal,rate,div_pow,Nat.cast_one,one_mul,div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (by positivity)] at c
  exact c

theorem upper {f : Words I → ℝ} {A : Words I → Words I → ℝ}
    (h : Test id f A) : (∑ x, f x) ≤ τ^(Fintype.card I) := by
  apply FlatMaximum.upper (t:=0)
  refine ⟨h.root,h.even,pair h,h.nn,?_,?_⟩
  · intro x hx hn
    simpa using h.separated x 0 hn (by simpa)
  intro S v hs
  have e : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  simp [e]

end

end SevenCycle.ThreeWhole

#print axioms SevenCycle.ThreeWhole.cardinal
#print axioms SevenCycle.ThreeWhole.large
#print axioms SevenCycle.ThreeWhole.original
#print axioms SevenCycle.ThreeWhole.feasible
#print axioms SevenCycle.ThreeWhole.upper
