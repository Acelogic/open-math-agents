import Mathlib

/-! Simultaneous suppression of local posterior discrepancies by translations.
All sums range over actual finite sets of keys, shifts, outputs and tests. -/
namespace SevenCycle.PosteriorMask
open Finset
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] [AddCommGroup V]

def error (q : U → ℝ) (f : V → ℝ) (g : U → V) : ℝ :=
  ∑ y : V, (∑ u, q u * f (y - g u))^2

variable [DecidableEq U]

/-- Off-diagonal terms vanish even though the same table is used for all tests. -/
theorem cross_zero (f : V → ℝ) (hf : ∑ v, f v = 0) (y : V)
    {u v : U} (hne : u ≠ v) :
    ∑ g : U → V, f (y-g u) * f (y-g v) = 0 := by
  classical
  let F (g : U → V) := f (y-g u)*f (y-g v)
  let S (t : V) (j : U) := if j=u then t else 0
  have perm (t : V) : (∑ g, F (g + S t)) = ∑ g, F g :=
    Equiv.sum_comp (Equiv.addRight (S t)) F
  have kills (g : U → V) : (∑ t : V, F (g+S t))=0 := by
    simp only [F,S,Pi.add_apply,if_neg hne.symm,add_zero,←sub_sub,←sum_mul]
    have h := Equiv.sum_comp (Equiv.subLeft (y-g u)) f
    change (∑ t, f (y-g u-t)) * _ = 0
    rw [show (∑ t, f (y-g u-t))=0 from h.trans hf,zero_mul]
  have t : ∑ _t : V, ∑ g, F g = 0 := by
    calc
      _ = ∑ z : V, ∑ g, F (g+S z) := sum_congr rfl fun z _ => (perm z).symm
      _ = 0 := by rw [sum_comm]; simp [kills]
  have hv : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const,card_univ,nsmul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left hv

theorem square_at (q : U → ℝ) (f : V → ℝ) (hf : ∑ v, f v = 0) (y : V) :
    ∑ g : U → V, (∑ u, q u*f (y-g u))^2 =
    ∑ u, (q u)^2 * ∑ g : U → V, f (y-g u)^2 := by
  classical
  let F (u v : U) (g : U → V) := q u * f (y-g u) * (q v * f (y-g v))
  have one (u : U) :
      (∑ v, ∑ g : U → V, F u v g) = q u^2 * ∑ g : U → V, f (y-g u)^2 := by
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · rw [mul_sum]
      apply sum_congr rfl
      intro g _
      unfold F
      ring
    · intro v _ ne
      simp only [F,mul_mul_mul_comm (q u) _ (q v) _,←mul_sum,cross_zero f hf y ne.symm,mul_zero]
  calc
    _ = ∑ g : U → V, ∑ u, ∑ v, F u v g := by
      apply sum_congr rfl
      intro g _
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
    _ = ∑ u, ∑ v, ∑ g : U → V, F u v g := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun u _ => one u

theorem total (q : U → ℝ) (f : V → ℝ) (hf : ∑ v, f v = 0) :
    ∑ g : U → V, error q f g =
    (Fintype.card (U → V):ℝ) * ((∑ u, q u^2) * ∑ y, f y^2) := by
  classical
  have one (u : U) :
      ∑ y, ∑ g : U → V, f (y-g u)^2 =
        (Fintype.card (U → V):ℝ) * ∑ y, f y^2 := by
    have h (g : U → V) : ∑ y, f (y-g u)^2 = ∑ y, f y^2 :=
      Equiv.sum_comp (Equiv.subRight (g u)) (fun y => f y ^ 2)
    rw [sum_comm]
    simp_rw [h,sum_const,card_univ,nsmul_eq_mul]
  unfold error
  rw [sum_comm]
  simp_rw [square_at q f hf]
  rw [sum_comm]
  simp_rw [←mul_sum, one]
  rw [←sum_mul]
  ring

/-- One deterministic table works for the entire weighted list, including all
key observations and all subsets of the allowed sizes. -/
theorem simultaneous {I : Type} [Fintype I] (p : I → ℝ)
    (q : I → U → ℝ) (f : I → V → ℝ) (hf : ∀ i, ∑ y, f i y = 0) :
    ∃ g : U → V, ∑ i, p i * error (q i) (f i) g ≤
      ∑ i, p i * ((∑ u, q i u ^ 2) * ∑ y, f i y ^ 2) := by
  classical
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α:=U → V)) (fun g _ => bad g)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at h
  have hh (i : I) : ∑ g : U → V, p i * error (q i) (f i) g =
      (Fintype.card (U → V):ℝ)*(p i*((∑ u, q i u^2)*∑ y, f i y^2)) := by
    rw [←mul_sum,total (q i) (f i) (hf i)]
    ring
  simp_rw [hh,←mul_sum] at h
  exact lt_irrefl _ h

#print axioms SevenCycle.PosteriorMask.cross_zero
#print axioms SevenCycle.PosteriorMask.square_at
#print axioms SevenCycle.PosteriorMask.total
#print axioms SevenCycle.PosteriorMask.simultaneous
end
end SevenCycle.PosteriorMask
