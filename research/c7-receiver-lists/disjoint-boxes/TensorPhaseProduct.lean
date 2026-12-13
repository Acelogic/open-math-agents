import TensorPhase

/-!
Tensor products of the binary six-symbol encodings. The decoder can
recover the contribution of a phase that cannot move for t steps.
-/

namespace SevenCycle.TensorPhaseProduct
open Finset SevenCycle.TensorPhase
open Classical
noncomputable section

abbrev Word (I : Type) := I → Letter
abbrev Mark (I : Type) := I → Phase
abbrev Wire (I : Type) := I → Port

variable {I X : Type}

def enabled (x y : Word I) (a : Mark I) := ∀ i, legal (y i - x i) (a i)
def step (x y : Word I) (a : Mark I) := fun i => advance (y i - x i) (a i)
def separate (a b : Mark I) := ∀ i, a i ≠ b i

def path (z : X → Word I) : ℕ → X → Mark I → Prop
  | 0, _, _ => True
  | t+1, x, a => ∃ y, y ≠ x ∧ enabled (z x) (z y) a ∧
      path z t y (step (z x) (z y) a)

theorem self_enabled (x : Word I) (a : Mark I) : enabled x x a := by
  intro i
  exact Or.inl (sub_self _)

theorem self_step (x : Word I) (a : Mark I) : step x x a = a := by
  funext i
  simp [step,advance]

variable [Fintype I]
def entry (x : Word I) (a : Mark I) (v : Wire I) : Bit := ∏ i, put (x i) (a i) (v i)
def row (y : Word I) (b : Mark I) (v : Wire I) : Bit := ∏ i, test (y i) (b i) (v i)
def move (y : Word I) (v w : Wire I) : Bit := ∏ i, reset (y i) (v i) (w i)
def dot (a b : Wire I → Bit) := ∑ w, a w * b w

theorem move_entry (x y : Word I) (a : Mark I) (v : Wire I) :
    dot (move y v) (entry x a) =
      if enabled x y a then entry y (step x y a) v else 0 := by
  have factor : dot (move y v) (entry x a) =
      ∏ i, ∑ w, reset (y i) (v i) w * put (x i) (a i) w := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib.symm
  rw [factor]
  simp only [local_reset]
  split
  next h =>
    exact prod_congr rfl fun i _ => if_pos (h i)
  next h =>
    unfold enabled at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem row_entry (x y : Word I) (a b : Mark I) :
    dot (row y b) (entry x a) =
      if enabled x y a ∧ separate (step x y a) b then 1 else 0 := by
  have factor : dot (row y b) (entry x a) =
      ∏ i, ∑ w, test (y i) (b i) w * put (x i) (a i) w := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib.symm
  rw [factor]
  simp only [local_test]
  split
  next h =>
    exact prod_eq_one fun i _ => (if_pos (h.1 i)).trans (if_neg (h.2 i))
  next h =>
    by_cases p : enabled x y a
    · have ne := fun e => h ⟨p,e⟩
      unfold separate at ne
      obtain ⟨i,hi⟩ := not_forall.mp ne
      exact prod_eq_zero (mem_univ i) ((if_pos (p i)).trans (if_pos (not_not.mp hi)))
    · unfold enabled at p
      obtain ⟨i,hi⟩ := not_forall.mp p
      exact prod_eq_zero (mem_univ i) (if_neg hi)

variable [Fintype X]

def readback (z : X → Word I) (y : X) (b : Mark I) : ℕ → Wire I → Bit
  | 0, _ => 0
  | t+1, w => row (z y) b w + readback z y b t w -
      ∑ k, ∑ v, readback z y b t v * move (z k) v w

theorem peel (z : X → Word I) (x : X) (a : Mark I) (f : Wire I → Bit) :
    (∑ w, (∑ k, ∑ v, f v * move (z k) v w) * entry (z x) a w) =
    ∑ k, if enabled (z x) (z k) a then
      dot f (entry (z k) (step (z x) (z k) a)) else 0 := by
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [←mul_sum]
  change (∑ v, f v * dot (move (z k) v) (entry (z x) a)) = _
  simp only [move_entry]
  split <;> simp_all only [mul_zero,sum_const_zero,dot]

theorem recover (z : X → Word I) (x : X) (a : Mark I) (y : X) (b : Mark I)
    (t : ℕ) (stop : ¬ path z t x a) :
    dot (readback z y b t) (entry (z x) a) =
      if y = x ∧ separate a b then 1 else 0 := by
  induction t generalizing x a with
  | zero => exact (stop trivial).elim
  | succ t ih =>
    let f := readback z y b t
    let g (k : X) := if enabled (z x) (z k) a then
      dot f (entry (z k) (step (z x) (z k) a)) else 0
    have r : (∑ k, g k) = dot f (entry (z x) a) +
        (if y ≠ x ∧ enabled (z x) (z y) a ∧ separate (step (z x) (z y) a) b
         then 1 else 0) := by
      rw [← add_sum_erase _ g (mem_univ x)]
      have gx : g x = dot f (entry (z x) a) := by
        simp only [g,self_enabled,self_step,if_true]
      rw [gx]
      congr 1
      have local_val (k : X) (hk : k ∈ univ.erase x) :
          g k = if k = y ∧ enabled (z x) (z y) a ∧ separate (step (z x) (z y) a) b
            then 1 else 0 := by
        have ne := (mem_erase.mp hk).1
        by_cases e : enabled (z x) (z k) a
        · have hn : ¬ path z t k (step (z x) (z k) a) :=
            fun p => stop ⟨k, ne, e, p⟩
          unfold g f
          rw [if_pos e,ih k _ hn]
          by_cases hky : k = y
          · subst k
            simp [e]
          · simp [hky,Ne.symm hky]
        · by_cases hky : k = y
          · subst k
            simp [g,e]
          · simp [g,e,hky]
      rw [sum_congr rfl local_val]
      by_cases he : y = x
      · subst y
        rw [sum_eq_zero (fun j hj => if_neg (fun e => (mem_erase.mp hj).1 e.1))]
        simp
      · simp [ite_and,he]
    unfold dot
    simp only [readback,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
    rw [peel]
    change dot (row (z y) b) (entry (z x) a) + dot f (entry (z x) a) - (∑ k, g k) = _
    rw [r,row_entry]
    by_cases hy : y = x
    · subst y
      simp [self_enabled,self_step]
    · simp [hy,add_comm]

end

end SevenCycle.TensorPhaseProduct

#print axioms SevenCycle.TensorPhaseProduct.self_enabled
#print axioms SevenCycle.TensorPhaseProduct.self_step
#print axioms SevenCycle.TensorPhaseProduct.move_entry
#print axioms SevenCycle.TensorPhaseProduct.row_entry
#print axioms SevenCycle.TensorPhaseProduct.peel
#print axioms SevenCycle.TensorPhaseProduct.recover
