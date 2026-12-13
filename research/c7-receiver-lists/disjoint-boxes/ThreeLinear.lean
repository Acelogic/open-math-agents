import ThreeSpace

/-!
The triangle correction is a linear system on differences. Its
diagonal term dominates the negative part of a convolution, giving
invertibility even on the forbidden differences with zero weight.
-/
namespace SevenCycle.ThreeLinear
open Finset SevenCycle.ThreeSpace
noncomputable section

variable {W : Type} [AddGroup W] [Fintype W] {g : W → ℝ} {L : ℝ}

def err (g : W → ℝ) (x : W) := conv (deficit g) (deficit g) x
def rev (u : W → ℝ) (x : W) := u (-x)

theorem reverse_en (u : W → ℝ) : en (rev u) = en u :=
  Equiv.sum_comp (Equiv.neg W) (fun x => u x ^ 2)

omit [Fintype W] in
theorem neg_shift (x y : W) : -x-(y-x) = -y := by
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg,←add_assoc,neg_add_cancel,zero_add]

theorem other_side (h : Setup g L) (u : W → ℝ) (x : W) :
    ∑ y, g y * u (x-y) = conv g (rev u) (-x) := by
  have e : (∑ y, g (-x-(y-x))*rev u (y-x)) = conv g (rev u) (-x) :=
    Equiv.sum_comp (Equiv.subRight x) (fun y => g (-x-y) * rev u y)
  simp only [neg_shift,h.symm,rev,neg_sub] at e
  exact e

theorem reverse_g (h : Setup g L) : rev g = g := funext h.symm

theorem row_neg (h : Setup g L) (x : W) : conv g g (-x) = conv g g x := by
  have w := other_side h g x
  rw [reverse_g h] at w
  rw [←w,conv]
  apply sum_congr rfl
  intro _ _
  exact mul_comm _ _

def system (g : W → ℝ) : (W → ℝ) →ₗ[ℝ] W → ℝ where
  toFun v x := conv g g x * v x + conv g (wt g v) x + conv g (rev (wt g v)) (-x)
  map_add' v w := by
    funext x
    simp only [conv,rev,wt,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c v := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,conv,rev,wt]
    simp only [mul_left_comm (g _) c,←mul_sum]
    ring

theorem expand (h : Setup g L) (x : W) :
    conv g g x = size W - 2*bias g + err g x := by
  have e := conv_const g x
  have t := rows h
  simp only [err,conv,deficit,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,e,t,size]
  ring

theorem row_min (h : Setup g L) (x : W) : 3/4*size W ≤ conv g g x := by
  rw [expand h,err]
  linarith [(abs_le.mp (point (deficit g) x)).1,h.spread,h.small,h.large,h.total]

theorem energy_id (g v : W → ℝ) :
    ip (wt g v) (system g v) =
      (∑ x, conv g g x * (g x * v x^2)) + ip (wt g v) (conv g (wt g v)) +
        ip (rev (wt g v)) (conv g (rev (wt g v))) := by
  have e : (∑ x, wt g v x * conv g (rev (wt g v)) (-x)) =
      ip (rev (wt g v)) (conv g (rev (wt g v))) := by
    have u := Equiv.sum_comp (Equiv.neg W) (fun x =>
      rev (wt g v) x * conv g (rev (wt g v)) x)
    simpa only [rev,Equiv.neg_apply,neg_neg,ip] using u
  rw [←e,ip,ip,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [system,LinearMap.coe_mk,AddHom.coe_mk,wt]
  ring

theorem lower (h : Setup g L) (v : W → ℝ) :
    size W/2 * weight g v ≤ ip (wt g v) (system g v) := by
  rw [energy_id]
  have d : 3/4 * size W * weight g v ≤ ∑ x, conv g g x * (g x * v x^2) := by
    rw [weight,mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (row_min h x)
      (mul_nonneg (h.nn x) (sq_nonneg _))
  have q := mul_le_mul_of_nonneg_left (wt_bound h v) (by linarith [h.large] : 0 ≤ L)
  have w := mul_le_mul_of_nonneg_right h.small (wt_nn h v)
  have p := below h (rev (wt g v))
  rw [reverse_en] at p
  linarith only [d,q,w,p,below h (wt g v),mul_nonneg (by linarith [h.large] : 0 ≤ L) (wt_nn h v)]

theorem defined (h : Setup g L) : Function.Injective (system g) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have u := lower h v
  rw [hv,ip] at u
  simp only [Pi.zero_apply,mul_zero,sum_const_zero] at u
  have e : weight g v ≤ 0 :=
    nonpos_of_mul_nonpos_right u (by linarith [size_pos W])
  have f : en (wt g v) ≤ 0 := le_trans (wt_bound h v) (by linarith)
  have q (y : W) : wt g v y = 0 := by
    have r := le_trans (single_le_sum (f:=fun z => (wt g v z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ y)) f
    nlinarith
  funext x
  have p := congrFun hv x
  change conv g g x * v x + conv g (wt g v) x + conv g (rev (wt g v)) (-x) = 0 at p
  have j : conv g (wt g v) x = 0 := by simp only [conv,q,mul_zero,sum_const_zero]
  have k : conv g (rev (wt g v)) (-x) = 0 := by simp only [conv,rev,q,mul_zero,sum_const_zero]
  rw [j,k,add_zero,add_zero] at p
  exact (mul_eq_zero.mp p).resolve_left (by linarith [row_min h x,size_pos W])

theorem available (h : Setup g L) :
    ∃ v : W → ℝ, system g v = fun x => -err g x :=
  LinearMap.injective_iff_surjective.mp (defined h) (fun x => -err g x)

theorem reflection (h : Setup g L) {v : W → ℝ}
    (hv : system g v = fun x => -err g x) (x : W) : v (-x) = v x := by
  have a (y : W) : err g (-y) = err g y := by
    have u := row_neg h y
    rw [expand h,expand h] at u
    linarith
  have w : wt g (rev v) = rev (wt g v) := by
    funext y
    simp only [wt,rev,h.symm]
  have p : system g (rev v) = system g v := by
    funext y
    have q : rev (rev (wt g v)) = wt g v := by funext; simp [rev]
    have r : conv g g (-y) * v (-y) + conv g (wt g v) (-y) +
        conv g (rev (wt g v)) (- -y) = -err g (-y) := congrFun hv (-y)
    rw [neg_neg,a y,row_neg h] at r
    rw [hv]
    change conv g g y * v (-y) + conv g (wt g (rev v)) y +
      conv g (rev (wt g (rev v))) (-y) = -err g y
    rw [w,q]
    linarith only [r]
  exact congrFun (defined h p) x

end

end SevenCycle.ThreeLinear

#print axioms SevenCycle.ThreeLinear.reverse_en
#print axioms SevenCycle.ThreeLinear.neg_shift
#print axioms SevenCycle.ThreeLinear.other_side
#print axioms SevenCycle.ThreeLinear.reverse_g
#print axioms SevenCycle.ThreeLinear.row_neg
#print axioms SevenCycle.ThreeLinear.expand
#print axioms SevenCycle.ThreeLinear.row_min
#print axioms SevenCycle.ThreeLinear.energy_id
#print axioms SevenCycle.ThreeLinear.lower
#print axioms SevenCycle.ThreeLinear.defined
#print axioms SevenCycle.ThreeLinear.available
#print axioms SevenCycle.ThreeLinear.reflection
