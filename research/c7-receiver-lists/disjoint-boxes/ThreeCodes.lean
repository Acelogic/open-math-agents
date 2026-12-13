import ThreeDistribution
import ThreeCofinal

/-!
Averaging a nonempty balanced code over all coordinate permutations
gives the moment conditions on precisely the same word domain.
-/
namespace SevenCycle.ThreeCodes
open Finset SevenCycle.FlatProduct SevenCycle.ThreeMoment SevenCycle.ThreeDistribution
  SevenCycle.ThreeDistinct SevenCycle.ThreeOrbit
noncomputable section

variable {m : ℕ}

def rotate (m : ℕ) (w : Rot (7*m)) : Equiv.Perm (Class m) where
  toFun x := project x.property w
  invFun x := project x.property (-w)
  left_inv x := by
    apply Subtype.ext
    change turn (turn x.val w) (-w) = x.val
    rw [←together,add_neg_cancel,base]
  right_inv x := by
    apply Subtype.ext
    change turn (turn x.val (-w)) w = x.val
    rw [←together,neg_add_cancel,base]

def hit (C : Finset (Class m)) (w : Rot (7*m)) (x : Class m) : ℝ :=
  if rotate m w x ∈ C then 1 else 0

theorem count (C : Finset (Class m)) (w : Rot (7*m)) :
    ∑ x, hit C w x = C.card := by
  have e := Equiv.sum_comp (rotate m w) (fun i => if i ∈ C then (1:ℝ) else 0)
  apply Eq.trans e
  rw [←sum_filter,show univ.filter (fun i => i ∈ C) = C by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩,
    sum_const,nsmul_eq_mul,mul_one]

theorem trans (x y : Class m) : ∃ w, rotate m w x = y := by
  obtain ⟨w,h⟩ := cover x.val y.val
    ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
  exact ⟨w,Subtype.ext h⟩

theorem regular (C : Finset (Class m)) (x y : Class m) :
    ∑ w, hit C w x = ∑ w, hit C w y := by
  obtain ⟨v,rfl⟩ := trans x y
  exact (Equiv.sum_comp (Equiv.addLeft v) (fun w => hit C w x)).symm

def Code (C : Finset (Class m)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Close (readWord m x - readWord m y)

theorem preserved (w : Rot (7*m)) (x y : Class m)
    (h : Close (readWord m x - readWord m y)) :
    Close (readWord m (rotate m w x) - readWord m (rotate m w y)) :=
  fun i => h (w.toMul i)

theorem feasible (C : Finset (Class m)) (hc : C.Nonempty) (h : Code C) :
    ∃ X Y, Law (readWord m) C.card X Y := by
  obtain ⟨a,ha⟩ := hc
  let d := ∑ w, hit C w a
  have t : Family (readWord m) (hit C) C.card d := by
    refine ⟨?_,?_,count C,fun x => regular C x a,?_⟩
    · intro w x
      unfold hit
      split <;> simp
    · intro w x y e c
      by_cases hx : rotate m w x ∈ C
      · have hy : rotate m w y ∉ C := fun hy => h _ hx _ hy
          ((rotate m w).injective.ne e) (preserved w x y c)
        simp [hit,hy]
      · simp [hit,hx]
    · have e : rotate m 0 a = a := Subtype.ext rfl
      exact sum_pos' (fun w _ => by unfold hit; split <;> norm_num)
        ⟨0,mem_univ _,by simp [hit,e,ha]⟩
  exact ⟨_,_,necessary t⟩

end

end SevenCycle.ThreeCodes

#print axioms SevenCycle.ThreeCodes.count
#print axioms SevenCycle.ThreeCodes.trans
#print axioms SevenCycle.ThreeCodes.regular
#print axioms SevenCycle.ThreeCodes.preserved
#print axioms SevenCycle.ThreeCodes.feasible
