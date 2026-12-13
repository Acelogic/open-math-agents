import TensorFusion
namespace SevenCycle.TensorBias
open Finset Module SevenCycle.TensorFusion
noncomputable section
open Classical
variable {I V K : Type}

/-!
We average over finite fields and their finite vector spaces. In particular
the bias is the probability that a random contraction down to one leg is zero.
-/
variable {X Y : Type}

def avg [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

def test (p : Prop) : ℝ := if p then 1 else 0

theorem test_nonneg (p : Prop) : 0 ≤ test p := by unfold test; split <;> norm_num

theorem avg_mono [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

theorem avg_const [Fintype X] [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  have p : (Fintype.card X:ℝ) ≠ 0 := by positivity
  simp [avg,p]

theorem avg_add [Fintype X] (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub [Fintype X] (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul [Fintype X] (f : X → ℝ) (a : ℝ) :
    avg (fun x => a*f x) = a * avg f := by rw [avg,avg,←mul_sum,mul_div_assoc]

theorem avg_sum [Fintype X] (s : Finset Y) (f : Y → X → ℝ) :
    avg (fun x => ∑ y ∈ s, f y x) = ∑ y ∈ s, avg (f y) := by
  simp only [avg,←sum_div]
  rw [sum_comm]

theorem test_le {p q : Prop} (h : p → q) : test p ≤ test q := by
  unfold test
  split_ifs <;> norm_num
  tauto

theorem avg_update [Fintype I] [Fintype X] [Nonempty X] (i : I) (f : (I → X) → ℝ) :
    avg f = avg (fun x => avg (fun u => f (Function.update x i u))) := by
  let swap (z : (I → X) × X) := (Function.update z.1 i z.2,z.1 i)
  have twice : Function.Involutive swap := by
    rintro ⟨x,u⟩
    simp [swap]
  have q := Equiv.sum_comp (twice.toPerm swap) (fun z => f z.1)
  change (∑ z : (I → X) × X, f (Function.update z.1 i z.2)) = _ at q
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at q
  simp only [avg,←sum_div,q]
  rw [mul_div_cancel_left₀ _ (show (Fintype.card X:ℝ) ≠ 0 by positivity)]

variable [Field K] [Fintype K]

def q (K : Type) [Fintype K] : ℝ := Fintype.card K

theorem q_big : 1 < q K := by
  unfold q
  exact_mod_cast Fintype.one_lt_card

theorem q_pos : 0 < q K := zero_lt_one.trans q_big

theorem avg_kernel [AddCommGroup X] [Module K X] [Fintype X] [AddCommGroup Y] [Module K Y]
    (f : X →ₗ[K] Y) :
    avg (fun x => test (f x = 0)) = 1 / (q K)^(finrank K f.range) := by
  have e : ∑ x, test (f x = 0) = (Fintype.card (↥f.ker):ℝ) := by
    rw [Fintype.card_subtype]
    simp [test,LinearMap.mem_ker]
  have hp : 0 < q K := q_pos
  rw [avg,e,Module.card_eq_pow_finrank (K:=K) (V:=↥f.ker),
    Module.card_eq_pow_finrank (K:=K) (V:=X),←f.finrank_range_add_finrank_ker,pow_add]
  push_cast
  unfold q at hp ⊢
  field_simp

variable [Fintype I] [Fintype V]

def dot (c : Vec V K) : Vec V K →ₗ[K] K where
  toFun u := ∑ i, c i * u i
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' a b := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem prob_zero (c : Vec V K) :
    avg (fun u : Vec V K => test (∑ i, c i * u i = 0)) =
      1 / q K + (1 - 1 / q K) * test (c = 0) := by
  change avg (fun u => test (dot c u = 0)) = _
  rw [avg_kernel]
  by_cases h : c = 0
  · subst c
    have h0 : dot (0 : Vec V K) = 0 := by ext; simp [dot]
    rw [h0,LinearMap.range_zero,finrank_bot]
    simp [test]
  · have r : (dot c).range = ⊤ := by
      rw [LinearMap.range_eq_top]
      obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by simpa [funext_iff] using h
      intro y
      refine ⟨fun j => if i = j then y / c i else 0,?_⟩
      simp [dot,mul_ite,mul_div_cancel₀ _ hi]
    rw [r,finrank_top,Module.finrank_self]
    simp [test,h]

def bias (A : Finset I) (T : (I → V) → K) (i : I) : ℝ :=
  avg fun x => test (row A T i x = 0)

theorem bias_formula (A : Finset I) (T : (I → V) → K) {i : I} (hi : i ∈ A) :
    avg (fun x => test (eval A T x = 0)) =
      1/q K + (1-1/q K) * bias A T i := by
  rw [avg_update i]
  simp only [eval_update _ _ hi,prob_zero,avg_add,avg_const,avg_mul,bias]

theorem bias_eq (A : Finset I) (T : (I → V) → K) {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    bias A T i = bias A T j := by
  have h : 0 < 1 - 1/q K := sub_pos.mpr ((div_lt_one q_pos).mpr q_big)
  exact mul_left_cancel₀ h.ne' (add_left_cancel
    ((bias_formula _ T hi).symm.trans (bias_formula _ T hj)))

theorem bias_pair (A : Finset I) (T : (I → V) → K) {i j : I} (hne : i ≠ j) (hj : j ∈ A) :
    bias A T i = avg (fun x => 1 / q K ^ (block A T i j x).rank) := by
  rw [bias,avg_update j]
  simp only [row_update A T hne hj,avg_kernel,Matrix.rank]

end

end SevenCycle.TensorBias

#print axioms SevenCycle.TensorBias.test_nonneg
#print axioms SevenCycle.TensorBias.avg_mono
#print axioms SevenCycle.TensorBias.avg_const
#print axioms SevenCycle.TensorBias.avg_add
#print axioms SevenCycle.TensorBias.avg_sub
#print axioms SevenCycle.TensorBias.avg_mul
#print axioms SevenCycle.TensorBias.avg_sum
#print axioms SevenCycle.TensorBias.test_le
#print axioms SevenCycle.TensorBias.avg_update
#print axioms SevenCycle.TensorBias.q_big
#print axioms SevenCycle.TensorBias.q_pos
#print axioms SevenCycle.TensorBias.avg_kernel
#print axioms SevenCycle.TensorBias.prob_zero
#print axioms SevenCycle.TensorBias.bias_formula
#print axioms SevenCycle.TensorBias.bias_eq
#print axioms SevenCycle.TensorBias.bias_pair
