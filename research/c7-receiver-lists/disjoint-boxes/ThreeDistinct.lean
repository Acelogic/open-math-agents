import ThreeCompress
import ThreeBalanced

/-!
The full three-point conditions on distinct vertices. A block of k copies
has k² entries across a pair of distinct blocks, and k³ across three.
The stronger entry estimates before compression absorb the extra factors.
-/
namespace SevenCycle.ThreeDistinct
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace
  SevenCycle.ThreeForm SevenCycle.ThreeMoment
noncomputable section
variable {W V I : Type} [Fintype W] {r : W → Words I} {M : ℝ}
  {X : W → W → ℝ} {Y : W → W → W → ℝ} {k : ℕ}
open SevenCycle.ThreeBlock SevenCycle.ThreeFibers
variable [DecidableEq V] {p : W → V} {s : V → Words I}
open SevenCycle.ThreeCompress

theorem tiny (h : Sparse (s ∘ p) M X Y k) (hk : 1 ≤ k)
    (hc : ∀ i, (block p i).card = k) (i j : V) (e : i ≠ j) :
    shrink p k X i j ≤ 1/2 := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [shrink,div_le_iff₀ pos]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ _x ∈ block p i, ∑ _y ∈ block p j, (1:ℝ)/2 := by
      apply sum_le_sum
      intro x hx
      rw [mul_sum]
      exact sum_le_sum fun y hy => h.tiny x y (distinct hx hy e)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,hc]; ring

theorem third (h : Sparse (s ∘ p) M X Y k) (hk : 1 ≤ k)
    (hc : ∀ i, (block p i).card = k) (i j l : V)
    (e : i ≠ j) (f : i ≠ l) (g : j ≠ l) :
    slice p k Y i j l ≤ shrink p k X i j := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [expand,shrink]
  apply div_le_div_of_nonneg_right _ pos.le
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ _z ∈ block p l, X x y := sum_le_sum fun z hz =>
      h.next x y z (distinct hx hy e) (distinct hx hz f) (distinct hy hz g)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]

theorem law [Fintype V] (h : Sparse (s ∘ p) M X Y k) (hk : 1 ≤ k)
    (hc : ∀ i, (block p i).card = k) :
    Law s M (shrink p k X) (slice p k Y) := by
  have t := ThreeCompress.core h hk hc
  refine ⟨t,?_,?_⟩
  · intro i j l
    by_cases g : j = l
    · subst l
      exact (t.duplicate i j).le
    by_cases f : i = l
    · subst l
      rw [t.sy,repeat_first t]
    by_cases e : i = j
    · subst j
      rw [repeat_first t,t.diag]
      exact (tiny h hk hc i l f).trans (by norm_num)
    exact third h hk hc i j l e f g
  · intro i j l
    by_cases e : i = j
    · subst j
      rw [t.diag,repeat_first t]
      linarith
    by_cases f : i = l
    · subst l
      rw [t.diag,t.sy,repeat_first t]
      linarith
    exact le_trans (by linarith only [tiny h hk hc i j e,tiny h hk hc i l f] :
      shrink p k X i j + shrink p k X i l - 1 ≤ 0) (t.ny i j l)

open SevenCycle.PairSeed SevenCycle.PairBalanced SevenCycle.ThreeOrbit SevenCycle.ThreeBalanced

abbrev Class (m : ℕ) := ↥(balanced m)
def readWord (m : ℕ) (i : Class m) : Words (Fin (7*m)) := i.val

variable {m : ℕ}
def project {x : PairBalanced.W (7*m)} (hx : x ∈ balanced m) (w : Rot (7*m)) : Class m :=
  ⟨turn x w,in_class hx w⟩

theorem uniform {x : PairBalanced.W (7*m)} (hx : x ∈ balanced m) (i : Class m) :
    (block (project hx) i).card = times x := by
  have e : block (project hx) i = reps x i.val := by
    ext w
    rw [belongs,ThreeOrbit.mem]
    exact ⟨fun u => congrArg Subtype.val u,fun u => Subtype.ext u⟩
  rw [e]
  exact regular hx i.property

theorem feasible (hm : 20 ≤ m) :
    ∃ M X Y, Law (readWord m) M X Y ∧ τ^(7*m) / (100*((7:ℝ)*m+1)^7) ≤ M := by
  obtain ⟨x,hx⟩ := populated m
  obtain ⟨M,X,Y,h,d⟩ := ThreeSmall.existence (many x) (repeats x) (invariant x) (enough hx hm)
  exact ⟨M,_,_,law (s:=readWord m) (p:=project hx) h (repeats x) (uniform hx),
    (cancel hx).trans d⟩

end

end SevenCycle.ThreeDistinct

#print axioms SevenCycle.ThreeDistinct.tiny
#print axioms SevenCycle.ThreeDistinct.third
#print axioms SevenCycle.ThreeDistinct.law
#print axioms SevenCycle.ThreeDistinct.uniform
#print axioms SevenCycle.ThreeDistinct.feasible
