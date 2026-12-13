import FlatWitness

/-!
Reserve half the unmodified high-order terms. A channel with one
symbol pinned can be paid for from this reserve with a constant
independent of the length or number of uniform projections.
-/
namespace SevenCycle.FlatReserve
open Finset SevenCycle.PairSeed SevenCycle.FlatPair SevenCycle.FlatProduct
  SevenCycle.FlatPadding SevenCycle.FlatLift SevenCycle.FlatBounds
  SevenCycle.FlatMarginal SevenCycle.FlatWitness
noncomputable section

theorem half (t : ℕ) : ∑ k ∈ range (t+1), mass k (t+5) ≤ 1/2 := by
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

variable {I : Type} [Fintype I] [DecidableEq I]

def large (t : ℕ) (S : Finset I) := S.powerset.filter (fun A => t < A.card)
def reserve (t : ℕ) (x : Words I) := ∑ A ∈ large t univ, diff A x

omit [DecidableEq I] in
theorem expansion (t : ℕ) (x : Words I) :
    reserve t x = ∑ k ∈ high I t, chunk k x := by
  rw [reserve,large,sum_filter,sum_powerset,card_univ]
  have h : high I t = (range (Fintype.card I+1)).filter (fun k => t < k) := by
    ext k
    simp [high]
  rw [h,sum_filter]
  apply sum_congr rfl
  intro k _
  rw [chunk,ite_sum_zero]
  apply sum_congr rfl
  intro A ha
  rw [FlatPadding.mem.mp ha]

omit [DecidableEq I] in
theorem reserve_good (t : ℕ) : Good (reserve (I:=I) t) :=
  total _ diff (fun a _ => diff_good a)

theorem saved {t : ℕ} {P : ℕ → Finset I → Finset I}
    (hp : System t (t+5) P) (hn : t+5 ≤ Fintype.card I) :
    Good (fun x => lift t P x - 1/2 * reserve t x) := by
  have hm : t+5 ∈ high I t := by simp [high]; omega
  have w := total (range (t+1))
    (fun k x => mass k (t+5) * chunk (t+5) x + newChunk k (t+5) (P k) x)
    (fun k hk => budget (hp k (Nat.le_of_lt_succ (mem_range.mp hk))))
  have a := add (scale (chunk_good (I:=I) (t+5)) (sub_nonneg.mpr (half t))) w
  have u := scale (total ((high I t).erase (t+5)) (chunk (I:=I))
    (fun k _ => chunk_good k)) (by norm_num : (0:ℝ) ≤ 1/2)
  have b := add (const_good (W:=Words I) _ (pow_nonneg τ_pos.le (Fintype.card I))) (add u a)
  convert b using 1
  funext x
  rw [lift,expansion,←sum_erase_add _ (fun k => chunk k x) hm,sum_add_distrib,←sum_mul]
  ring

def others (t : ℕ) (i : I) := large t (univ.erase i)
def pin (t : ℕ) (i : I) (x : Words I) :=
  (T (x i)+1) * ∑ A ∈ others t i, diff A x

theorem away {A : Finset I} {i : I} {t : ℕ} (ha : A ∈ others t i) :
    i ∉ A ∧ t < A.card := by
  have g := mem_filter.mp ha
  exact ⟨fun h => (mem_erase.mp ((mem_powerset.mp g.1) h)).1 rfl,g.2⟩

theorem bound_insert {A : Finset I} {i : I} (hi : i ∉ A) :
    Good (fun x => 7 * diff (insert i A) x - T (x i) * diff A x) := by
  have a := bounds_prod A
  have b := letter i
  have u := scale (add (mul a.high b.low) (scale (mul a.low b.high)
    (by norm_num : (0:ℝ) ≤ 6/7))) (by norm_num : (0:ℝ) ≤ 49/13)
  convert u using 1
  funext x
  simp only [diff,tt,hh,prod_insert hi]
  ring

theorem pin_good (t : ℕ) (i : I) : Good (pin t i) :=
  mul (add (main_good (letter i)) (const_good _ (by norm_num)))
    (total _ diff (fun A _ => diff_good A))

theorem pin_saved (t : ℕ) (i : I) : Good (fun x => 7 * reserve t x - pin t i x) := by
  let a := others t i
  let b := a.image (insert i)
  have inj : Set.InjOn (insert i) (↑a : Set (Finset I)) := by
    intro A ha B hb eq
    have e := congrArg (fun s : Finset I => s.erase i) eq
    simpa only [erase_insert (away ha).1,erase_insert (away hb).1] using e
  have ds : Disjoint a b := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,_,rfl⟩ := mem_image.mp hb
    exact (away ha).1 (mem_insert_self _ _)
  have sub : a ∪ b ⊆ large t univ := by
    intro A ha
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    rcases mem_union.mp ha with h|h
    · exact (away h).2
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem (away hB).1]
    exact (away hB).2.trans (Nat.lt_succ_self _)
  have r := scale (total (large t univ \ (a ∪ b)) diff (fun A _ => diff_good A))
    (by norm_num : (0:ℝ) ≤ 7)
  have u := total a (fun A x => 7*diff (insert i A) x - T (x i)*diff A x)
    (fun A ha => bound_insert (away ha).1)
  have v := scale (total a diff (fun A _ => diff_good A))
    (by norm_num : (0:ℝ) ≤ 6)
  convert add r (add u v) using 1
  funext x
  rw [sum_sdiff_eq_sub sub,sum_union ds,sum_sub_distrib,←mul_sum,←mul_sum]
  change 7 * reserve t x - pin t i x = 7 * (reserve t x -
    ((∑ A ∈ a, diff A x) + ∑ A ∈ a.image (insert i), diff A x)) + _
  rw [sum_image inj]
  unfold pin
  dsimp only [a]
  ring

end

end SevenCycle.FlatReserve

#print axioms SevenCycle.FlatReserve.half
#print axioms SevenCycle.FlatReserve.expansion
#print axioms SevenCycle.FlatReserve.reserve_good
#print axioms SevenCycle.FlatReserve.saved
#print axioms SevenCycle.FlatReserve.away
#print axioms SevenCycle.FlatReserve.bound_insert
#print axioms SevenCycle.FlatReserve.pin_good
#print axioms SevenCycle.FlatReserve.pin_saved
