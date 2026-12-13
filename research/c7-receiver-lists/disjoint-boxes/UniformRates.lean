import UniformMasks

/-!
A rate upper bound on all sufficiently long codes of strength two
implies the same upper bound on every code, at every length. The
arguments use no assumption about uniformity across different rows.
-/
namespace SevenCycle.UniformRates
open Finset SevenCycle.UniformFive SevenCycle.UniformTags SevenCycle.UniformMasks
noncomputable section

variable {A : Type} [Fintype A]

def combine (C : Finset (A → L)) (m : ℕ) (f : Fin m → C) (i : Fin m × A) : L :=
  (f i.1).val i.2

def power (C : Finset (A → L)) (m : ℕ) : Finset (Fin m × A → L) :=
  univ.image (combine C m)

omit [Fintype A] in
theorem combine_inj (C : Finset (A → L)) (m : ℕ) : Function.Injective (combine C m) := by
  intro x y h
  ext i a
  exact congrFun h (i,a)

theorem power_valid {C : Finset (A → L)} (h : Valid C) (m : ℕ) :
    Valid (power C m) := by
  intro x hx y hy g
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  have e : u = v := funext (fun i => Subtype.ext
    (h _ (u i).property _ (v i).property (fun j => g (i,j))))
  rw [e]

theorem power_card (C : Finset (A → L)) (m : ℕ) :
    (power C m).card = C.card^m := by
  rw [power,card_image_of_injective _ (combine_inj _ _),card_univ]
  simp

def Ceiling (b : ℝ) (N : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
    ∀ D : Finset (J → L), Valid D → Strength D 2 → (D.card : ℝ) ≤ b^(Fintype.card J)

theorem room (t d : ℕ) : t^2*d ≤ 7^(d+t) := by
  have s (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self (n:=n)).le
  calc
    _ ≤ (2^t)^2 * 2^d := by gcongr <;> apply s
    _ = 2^d * 4^t := by rw [← pow_mul, Nat.mul_comm t 2,pow_mul,mul_comm,show (2:ℕ)^2=4 by decide]
    _ ≤ 7^d * 7^t := by gcongr <;> decide
    _ = _ := (pow_add _ _ _).symm


theorem apply_ceiling {b : ℝ} {N : ℕ} (hc : Ceiling b N)
    {C : Finset (A → L)} (h : Valid C) (t : ℕ) (ht : N ≤ t) :
    (C.card : ℝ)^(t^2) ≤ b^(t^2*Fintype.card A + 5*(Fintype.card A+t+2)) := by
  let d := Fintype.card A
  have len : Fintype.card (Fin (t^2) × A) ≤ 7^(d+t) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact room t d
  obtain ⟨D,hD,h2,sz⟩ := log_lift _ (power_valid h (t^2)) (d+t) len
  have s := length_lift (A:=Fin (t^2) × A) (d+t)
  rw [Fintype.card_prod,Fintype.card_fin] at s
  have big : N ≤ Fintype.card (Fin (t^2) × A ⊕ Tag (Fin (d+t))) := by
    rw [s]
    omega
  have bound := hc _ big D hD h2
  rw [s,sz,power_card] at bound
  have le : C.card^(t^2) ≤ C.card^(t^2) * 343^(d+t+2) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact le_trans (by exact_mod_cast le) bound

theorem remove_tag {b x : ℝ} {N d : ℕ} (hb : 1 ≤ b)
    (h : ∀ t : ℕ, N ≤ t → x^(t^2) ≤ b^(t^2*d+5*(d+t+2))) : x ≤ b^d := by
  by_contra! bad
  have b0 : 0 < b := by linarith
  have q : 1 < x / b^d := (one_lt_div (by positivity)).mpr bad
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (b^10) q
  let t := r+N+d+2
  have hi : b^10 < (x/b^d)^t :=
    lt_of_lt_of_le hr (pow_le_pow_right₀ q.le (show r ≤ t by omega))
  have gt := pow_lt_pow_left₀ hi (by positivity) (show t ≠ 0 by omega)
  rw [← pow_mul,← pow_mul,← sq,div_pow,← pow_mul] at gt
  have g := (lt_div_iff₀ (by positivity)).mp gt
  rw [← pow_add] at g
  have l : b^(t^2*d+5*(d+t+2)) ≤ b^(10*t+d*t^2) := by
    apply pow_le_pow_right₀ hb
    rw [mul_comm (t^2) d]
    omega
  exact (not_lt.mpr ((h t (by omega)).trans l)) g

theorem all_lengths {b : ℝ} {N : ℕ} (hb : 1 ≤ b) (hc : Ceiling b N)
    {C : Finset (A → L)} (h : Valid C) : (C.card : ℝ) ≤ b^(Fintype.card A) :=
  remove_tag hb (fun t => apply_ceiling hc h t)

end

end SevenCycle.UniformRates

#print axioms SevenCycle.UniformRates.combine_inj
#print axioms SevenCycle.UniformRates.power_valid
#print axioms SevenCycle.UniformRates.power_card
#print axioms SevenCycle.UniformRates.room
#print axioms SevenCycle.UniformRates.apply_ceiling
#print axioms SevenCycle.UniformRates.remove_tag
#print axioms SevenCycle.UniformRates.all_lengths
