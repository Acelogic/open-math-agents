import ThreeFibers

/-!
Pass from a regular list with repetitions to one vertex per word.
The matrix on the complement of a whole block uses ThreeBlock.remove.
-/
namespace SevenCycle.ThreeCompress
open Finset SevenCycle.FlatProduct SevenCycle.ThreeSpace
  SevenCycle.ThreeForm SevenCycle.ThreeMoment
noncomputable section
variable {W V I : Type} [Fintype W] {r : W → Words I} {M : ℝ}
  {X : W → W → ℝ} {Y : W → W → W → ℝ} {k : ℕ}
open SevenCycle.ThreeBlock SevenCycle.ThreeFibers
variable [DecidableEq V] {p : W → V} {s : V → Words I}

theorem exclusive (h : Core (s ∘ p) M X Y) (i : V)
    (x : W) (hx : x ∈ block p i) (y : W) (hy : y ∈ block p i) (e : x ≠ y) :
    X x y = 0 := by
  apply h.sep x y e
  simp only [Function.comp_apply,belongs.mp hx,belongs.mp hy,sub_self]
  exact fun _ => Or.inl rfl

theorem diagonal (h : Core (s ∘ p) M X Y) (hk : 1 ≤ k)
    (hc : ∀ i, (block p i).card = k) (i : V) :
    shrink p k X i i = 1 := by
  have e (x : W) (hx : x ∈ block p i) : ∑ y ∈ block p i, X x y = 1 := by
    rw [sum_eq_single_of_mem x hx,h.diag]
    exact fun y hy ne => exclusive h i x hx y hy (Ne.symm ne)
  have pos : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k from hk).ne'
  rw [shrink,sum_congr rfl e,sum_const,nsmul_eq_mul,hc,mul_one,div_self pos]

theorem duplicate (h : Core (s ∘ p) M X Y) (k : ℕ) (i j : V) :
    slice p k Y i j j = shrink p k X i j := by
  rw [expand,shrink]
  apply congrArg (· / (k:ℝ))
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y hy
  rw [sum_eq_single_of_mem y hy,h.duplicate]
  intro z hz ne
  rw [h.perm,h.sy]
  exact h.off _ _ _ (exclusive h _ _ hy _ hz (Ne.symm ne))

theorem separate (h : Core (s ∘ p) M X Y) (k : ℕ) (i j : V) (e : i ≠ j)
    (c : Close (s i - s j)) : shrink p k X i j = 0 := by
  rw [shrink]
  suffices v : ∑ x ∈ block p i, ∑ y ∈ block p j, X x y = 0 by rw [v,zero_div]
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  apply h.sep x y (distinct hx hy e)
  simpa only [Function.comp_apply,belongs.mp hx,belongs.mp hy] using c

theorem off (h : Core (s ∘ p) M X Y) (hk : 1 ≤ k)
    (i j l : V) (e : shrink p k X i j = 0) : slice p k Y i j l = 0 := by
  have pos : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k from hk).ne'
  rw [shrink,div_eq_zero_iff] at e
  have t := (sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ block p i) => sum_nonneg
      (fun y (_ : y ∈ block p j) => h.nx x y))).mp (e.resolve_right pos)
  have d (x : W) (hx : x ∈ block p i) (y : W) (hy : y ∈ block p j) :
      X x y = 0 := (sum_eq_zero_iff_of_nonneg (fun z _ => h.nx x z)).mp (t x hx) y hy
  rw [expand]
  suffices v : ∑ x ∈ block p i, ∑ y ∈ block p j, ∑ z ∈ block p l, Y x y z = 0 by
    rw [v,zero_div]
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
    sum_eq_zero fun z _ => h.off x y z (d x hx y hy)

theorem core [Fintype V] (h : Sparse (s ∘ p) M X Y k) (hk : 1 ≤ k)
    (hc : ∀ i, (block p i).card = k) :
    Core s M (shrink p k X) (slice p k Y) := by
  have pos : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k from hk).ne'
  refine ⟨?_,?_,?_,diagonal h.toCore hk hc,duplicate h.toCore k,separate h.toCore k,
    off h.toCore hk,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [shrink,shrink,sum_comm]
    exact congrArg (· / (k:ℝ)) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.sx y x)
  · intro i j l
    rw [expand,expand]
    apply congrArg (· / (k:ℝ))
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => h.sy x z y
  · intro i j l
    rw [expand,expand,sum_comm]
    apply congrArg (· / (k:ℝ))
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => h.perm x y z
  · intro i j
    exact div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => h.nx x y) (by positivity)
  · intro i j l
    rw [expand]
    exact div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
      sum_nonneg fun z _ => h.ny x y z) (by positivity)
  · intro i
    simp only [sum_shrink,h.row,sum_const,nsmul_eq_mul,hc,mul_div_cancel_left₀ M pos]
  · intro i j
    simp only [sum_slice,h.triple,←mul_sum,shrink,mul_div_assoc]
  · intro i
    exact ThreeFibers.positive p k (positive_sum h.toCore _)
  · intro i
    simp only [ThreeFibers.slice,ThreeFibers.sub]
    exact ThreeFibers.positive p k (ThreeBlock.remove h hk _ (hc i) (exclusive h.toCore i))

end

end SevenCycle.ThreeCompress

#print axioms SevenCycle.ThreeCompress.exclusive
#print axioms SevenCycle.ThreeCompress.diagonal
#print axioms SevenCycle.ThreeCompress.duplicate
#print axioms SevenCycle.ThreeCompress.separate
#print axioms SevenCycle.ThreeCompress.off
#print axioms SevenCycle.ThreeCompress.core
