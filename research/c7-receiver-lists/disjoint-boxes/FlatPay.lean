import FlatPin

/-!
Translations need not be positive definite. A reflected pair of
translations can be subtracted after reserving a copy at the origin.
-/
namespace SevenCycle.FlatPay
open Finset Matrix SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal SevenCycle.FlatWitness SevenCycle.FlatReserve SevenCycle.FlatPin
noncomputable section

variable {W : Type} [AddCommGroup W] [Fintype W]

def avg (f : W → ℝ) (z x : W) := (f (x-z) + f (x+z))/2

theorem shifted {f : W → ℝ} (h : Good f) (z : W) {s : ℝ} (hs : s*s = 1) :
    Good (fun x => f x + s*avg f z x) := by
  classical
  let B : Matrix W W ℝ := Matrix.of fun x y =>
    (if x=y then 1 else 0) + (if x+z=y then s else 0)
  let A : Matrix W W ℝ := Matrix.of fun x y => f (x-y)
  have a : A.PosSemidef := h
  have w := (a.mul_mul_conjTranspose_same B).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have left (x y : W) : (B*A) x y = f (x-y) + s*f (x+z-y) := by
    simp [Matrix.mul_apply,B,A,add_mul,ite_mul,sum_add_distrib]
  unfold Good
  convert w using 1
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Matrix.mul_apply]
  simp only [conjTranspose_apply,B,Matrix.of_apply,star_trivial,mul_add,mul_ite,mul_zero,
    mul_one,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [←mul_add]
  change _ = 1/2 * ((B*A) x y + (B*A) x (y+z)*s)
  rw [left,left,add_sub_add_right_eq_sub,show x+z-y = x-y+z by abel,
    show x-(y+z) = x-y-z by abel,avg]
  linear_combination -f (x-y) / 2 * hs

theorem reflected {f : W → ℝ} (h : Good f) (z : W) (c : ℝ) :
    Good (fun x => |c| * f x - c*avg f z x) := by
  rcases le_total c 0 with hs|hs
  · have u := scale (shifted h z (s:=1) (by norm_num)) (neg_nonneg.mpr hs)
    convert u using 1
    funext x
    rw [abs_of_nonpos hs]
    ring
  have u := scale (shifted h z (s:=-1) (by norm_num)) hs
  convert u using 1
  funext x
  rw [abs_of_nonneg hs]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def atom (t : ℕ) (i : I) (x : Words I) := pin t i x / 7^(Fintype.card I)

theorem controls {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I) (i : I) :
    Good (fun x => 14 * normalized t P x - atom t i x) := by
  have a := add (scale (saved hp hn) (by norm_num : (0:ℝ) ≤ 14)) (pin_saved t i)
  have b := scale a (by positivity : (0:ℝ) ≤ 1 / 7^(Fintype.card I))
  convert b using 1
  funext x
  unfold normalized atom
  ring

theorem atom_good (t : ℕ) (i : I) : Good (atom t i) := by
  have a := scale (pin_good t i) (by positivity : (0:ℝ) ≤ 1 / 7^(Fintype.card I))
  convert a using 1
  funext x
  unfold atom
  ring

theorem pay_atom {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I)
    (i : I) (z : Words I) (c : ℝ) :
    Good (fun x => 14*|c| * normalized t P x - c*avg (atom t i) z x) := by
  have p := add (scale (controls hp hn i) (abs_nonneg c)) (reflected (atom_good t i) z c)
  convert p using 1
  funext x
  ring

def changeAt {V : Type} [Fintype V] (t : ℕ) (i : V → I) (z : V → Words I)
    (c : V → ℝ) (f : Words I → ℝ) (x : Words I) :=
  f x - ∑ j, c j * avg (atom t (i j)) (z j) x

theorem corrected {V : Type} [Fintype V] {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I)
    (i : V → I) (z : V → Words I) (c : V → ℝ)
    (hc : ∑ j, 14*|c j| ≤ 1) :
    Good (changeAt t i z c (normalized t P)) := by
  have p := total univ
    (fun j x => 14*|c j| * normalized t P x - c j*avg (atom t (i j)) (z j) x)
    (fun j _ => pay_atom hp hn (i j) (z j) (c j))
  have q := add p (scale (psd hp hn) (sub_nonneg.mpr hc))
  convert q using 1
  funext x
  rw [changeAt,sum_sub_distrib,←sum_mul]
  ring

end

end SevenCycle.FlatPay

#print axioms SevenCycle.FlatPay.shifted
#print axioms SevenCycle.FlatPay.reflected
#print axioms SevenCycle.FlatPay.controls
#print axioms SevenCycle.FlatPay.atom_good
#print axioms SevenCycle.FlatPay.pay_atom
#print axioms SevenCycle.FlatPay.corrected
