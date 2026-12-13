import FlatProduct
import FlatPadding

/-!
For a small support A, move the term to a larger support p A
through the centered H factor.  At a near difference the value is
unchanged.  Injectivity within each layer keeps the total charge below one.
-/
namespace SevenCycle.FlatLift
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding
noncomputable section

variable {I : Type} [DecidableEq I]

def mass (k l : ℕ) := 7 / cone^(l-k)

def move (k l : ℕ) (p : Finset I → Finset I) (A : Finset I)
    (x : Words I) : ℝ := (diff A x * hh (p A \ A) x) / cone^(l-k)

theorem cone_pos : 0 < cone := by linarith [cone_big]

theorem mass_nn (k l : ℕ) : 0 ≤ mass k l := by
  unfold mass
  have := cone_pos
  positivity

theorem geometric (t : ℕ) :
    ∑ k ∈ range (t+1), mass k (t+5) ≤ 1 := by
  have h (k : ℕ) (hk : k ∈ range (t+1)) :
      mass k (t+5) ≤ 7 * (2:ℝ)^k / 2^(t+5) := by
    have e : k ≤ t+5 := by have := mem_range.mp hk; omega
    have w : (2:ℝ)^(t+5-k) ≤ cone^(t+5-k) :=
      pow_le_pow_left₀ (by norm_num) cone_big.le _
    calc
      _ ≤ 7 / (2:ℝ)^(t+5-k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) w
      _ = _ := by rw [pow_sub₀ _ (by norm_num) e,←div_eq_mul_inv,div_div_eq_mul_div]
  apply le_trans (sum_le_sum h)
  rw [←sum_div,←mul_sum,div_le_iff₀ (by positivity)]
  have he := geom_sum_mul (2:ℝ) (t+1)
  rw [pow_add] at he ⊢
  linarith [show 0 ≤ (2:ℝ)^t by positivity]

variable [Fintype I]
def chunk (k : ℕ) (x : Words I) := ∑ A ∈ layer I k, diff A x

def newChunk (k l : ℕ) (p : Finset I → Finset I) (x : Words I) :=
  ∑ A ∈ layer I k, move k l p A x

theorem same {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p)
    (x : Words I) (hx : Close x) : newChunk k l p x = chunk k x := by
  apply sum_congr rfl
  intro a ha
  rw [move,hh_near _ _ hx,extra h ha,mul_div_cancel_right₀ _ (pow_ne_zero _ cone_pos.ne')]

omit [DecidableEq I] in
theorem chunk_good (k : ℕ) : Good (chunk (I:=I) k) :=
  total _ diff (fun a _ => diff_good a)

theorem each_good {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p)
    {A : Finset I} (ha : A ∈ layer I k) :
    Good (fun x => mass k l * diff (p A) x + move k l p A x) := by
  have u := cone_pos
  have w := scale (pay (h.1 A ha).1) (by positivity : (0:ℝ) ≤ 1/cone^(l-k))
  convert w using 1
  funext x
  unfold mass move
  ring

theorem access {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p) :
    Good (fun x => chunk l x - ∑ a ∈ layer I k, diff (p a) x) := by
  have w := total (layer I l \ ((layer I k).image p)) diff (fun i _ => diff_good i)
  convert w using 1
  funext x
  rw [sum_sdiff_eq_sub (included h),sum_image h.2]
  rfl

theorem budget {k l : ℕ} {p : Finset I → Finset I} (h : Valid k l p) :
    Good (fun x => mass k l * chunk l x + newChunk k l p x) := by
  have w := add (scale (access h) (mass_nn k l))
    (total (layer I k) (fun a x => mass k l * diff (p a) x + move k l p a x)
      (fun _ ha => each_good h ha))
  convert w using 1
  funext x
  rw [newChunk,sum_add_distrib,←mul_sum]
  ring


def high (I : Type) [Fintype I] (t : ℕ) :=
  range (Fintype.card I + 1) \ range (t+1)

def lift (t : ℕ) (P : ℕ → Finset I → Finset I) (x : Words I) :=
  τ^(Fintype.card I) + (∑ k ∈ high I t, chunk k x)
    + ∑ k ∈ range (t+1), newChunk k (t+5) (P k) x

theorem promote {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) :
    Good (fun x => chunk (t+5) x + ∑ k ∈ range (t+1), newChunk k (t+5) (P k) x) := by
  have w := total (range (t+1))
    (fun k x => mass k (t+5) * chunk (t+5) x + newChunk k (t+5) (P k) x)
    (fun k hk => budget (hp k (Nat.le_of_lt_succ (mem_range.mp hk))))
  have a := add (scale (chunk_good (I:=I) (t+5)) (sub_nonneg.mpr (geometric t))) w
  convert a using 1
  funext x
  rw [sum_add_distrib,←sum_mul]
  ring

theorem lift_good {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I) :
    Good (fun x => lift t P x - τ^(Fintype.card I)) := by
  have hm : t+5 ∈ high I t := by simp [high]; omega
  have a := add (total ((high I t).erase (t+5)) (chunk (I:=I))
    (fun k _ => chunk_good k)) (promote hp)
  convert a using 1
  funext x
  rw [lift,←sum_erase_add _ (fun k => chunk k x) hm]
  ring

omit [DecidableEq I] in
theorem small_high {t : ℕ} (h : t ≤ Fintype.card I) (x : Words I) :
    basic x = τ^(Fintype.card I) + (∑ k ∈ high I t, chunk k x) +
      ∑ k ∈ range (t+1), chunk k x := by
  have u : range (t+1) ⊆ range (Fintype.card I+1) := range_mono (by omega)
  rw [add_assoc,high,sum_sdiff_eq_sub u,sub_add_cancel,basic,sum_powerset,card_univ]
  rfl

theorem lift_near {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I)
    (x : Words I) (hx : Close x) :
    lift t P x = if x = 0 then 7^(Fintype.card I) else 0 := by
  rw [←zero_at_near _ hx,small_high (t:=t) (by omega) x,lift]
  congr 1
  apply sum_congr rfl
  intro k hk
  exact same (hp k (Nat.le_of_lt_succ (mem_range.mp hk))) _ hx
end

end SevenCycle.FlatLift

#print axioms SevenCycle.FlatLift.cone_pos
#print axioms SevenCycle.FlatLift.mass_nn
#print axioms SevenCycle.FlatLift.geometric
#print axioms SevenCycle.FlatLift.same
#print axioms SevenCycle.FlatLift.chunk_good
#print axioms SevenCycle.FlatLift.each_good
#print axioms SevenCycle.FlatLift.access
#print axioms SevenCycle.FlatLift.budget
#print axioms SevenCycle.FlatLift.promote
#print axioms SevenCycle.FlatLift.lift_good
#print axioms SevenCycle.FlatLift.small_high
#print axioms SevenCycle.FlatLift.lift_near
