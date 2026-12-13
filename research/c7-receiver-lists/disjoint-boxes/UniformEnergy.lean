import Mathlib

/-!
The algebra used to turn a signed certificate into a good pair of bands.
No restriction on repeated entries of an ordered triple. The exact
coefficient table and the finite geometric search are separate checks.
-/
namespace SevenCycle.UniformEnergy
open Finset
noncomputable section

variable {α β : Type}

def total (C : Finset α) (f : α → α → α → ℚ) : ℚ :=
  ∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, f a b c

def squares (W : Finset β) (B : α → α → β → ℚ) (a b c : α) : ℚ :=
  ∑ w ∈ W, B a b w * B a c w

def six (f : α → α → α → ℚ) (a b c : α) : ℚ :=
  f a b c + f a c b + f b a c + f b c a + f c a b + f c b a

theorem square_identity (C : Finset α) (W : Finset β) (B : α → α → β → ℚ) :
    total C (squares W B) = ∑ a ∈ C, ∑ w ∈ W, (∑ b ∈ C, B a b w)^2 := by
  unfold total squares
  refine sum_congr rfl (fun a _ => ?_)
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm (s := W)]
  refine sum_congr rfl (fun b _ => ?_)
  rw [sum_comm]

theorem positive_squares (C : Finset α) (W : Finset β) (B : α → α → β → ℚ) :
    0 ≤ total C (squares W B) := by
  rw [square_identity]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem swap12 (C : Finset α) (f : α → α → α → ℚ) :
    total C (fun a b c => f b a c) = total C f := by
  unfold total
  rw [sum_comm]

theorem swap23 (C : Finset α) (f : α → α → α → ℚ) :
    total C (fun a b c => f a c b) = total C f := by
  unfold total
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem add (C : Finset α) (f g : α → α → α → ℚ) :
    total C (fun a b c => f a b c + g a b c) = total C f + total C g := by
  simp only [total,sum_add_distrib]

theorem six_identity (C : Finset α) (f : α → α → α → ℚ) :
    total C (six f) = 6 * total C f := by
  have q : total C (fun a b c => f b c a) = total C f :=
    (swap12 C (fun a b c => f a c b)).trans (swap23 C f)
  have r : total C (fun a b c => f c a b) = total C f :=
    (swap23 C (fun a b c => f b a c)).trans (swap12 C f)
  have t : total C (fun a b c => f c b a) = total C f :=
    (swap23 C (fun a b c => f b c a)).trans q
  unfold six
  rw [add,add,add,add,add,swap23 C f,swap12 C f,q,r,t]
  ring

theorem six_implies (C : Finset α) (f : α → α → α → ℚ)
    (h : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, six f a b c ≤ 0) : total C f ≤ 0 := by
  have z : total C (six f) ≤ 0 := sum_nonpos (fun a ha => sum_nonpos
    (fun b hb => sum_nonpos (fun c hc => h a ha b hb c hc)))
  rw [six_identity] at z
  linarith

theorem charge_bound (C : Finset α) (W : Finset β)
    (B : α → α → β → ℚ) (price charge : α → α → α → ℚ) (K : ℚ)
    (hc : total C charge = -K)
    (h : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, six
      (fun i j k => price i j k + charge i j k + squares W B i j k) a b c ≤ 0) :
    total C price ≤ K := by
  have s := six_implies C _ h
  rw [add,add,hc] at s
  linarith [positive_squares C W B]

def limit : ℚ := 93750000005511 / 62500000000000

theorem margin : limit < 33/20 := by norm_num [limit]

theorem adjacent_pair {ι : Type} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (q e : ι → ℚ)
    (h : (∑ i, (q i + 17/10 * e i)) ≤ (Fintype.card ι : ℚ) * limit) :
    ∃ i, q i + q (next i) + 17/5 * e i < 33/10 := by
  by_contra! hn
  have s := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hn i)
  rw [sum_const,card_univ,nsmul_eq_mul] at s
  simp only [sum_add_distrib,← mul_sum] at h s
  rw [Equiv.sum_comp next q] at s
  have pos : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  linarith [mul_lt_mul_of_pos_left margin pos]

end

end SevenCycle.UniformEnergy

#print axioms SevenCycle.UniformEnergy.square_identity
#print axioms SevenCycle.UniformEnergy.positive_squares
#print axioms SevenCycle.UniformEnergy.swap12
#print axioms SevenCycle.UniformEnergy.swap23
#print axioms SevenCycle.UniformEnergy.add
#print axioms SevenCycle.UniformEnergy.six_identity
#print axioms SevenCycle.UniformEnergy.six_implies
#print axioms SevenCycle.UniformEnergy.charge_bound
#print axioms SevenCycle.UniformEnergy.margin
#print axioms SevenCycle.UniformEnergy.adjacent_pair
