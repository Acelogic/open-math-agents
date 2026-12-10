import Mathlib

namespace SevenCycle.PairAgreement

abbrev Cube (m : ℕ) := Fin m → Fin 2
abbrev Checks (r : ℕ) := Fin r → ZMod 7

/-- The differences within the chosen ordered pairs of output checks. -/
def signature {m r q : ℕ} (F : Cube m → Checks r) (left right : Fin q → Fin r)
    (x : Cube m) : Fin q → ZMod 7 :=
  fun j => F x (right j) - F x (left j)

private theorem large_fiber {m r q k : ℕ} (F : Cube m → Checks r)
    (left right : Fin q → Fin r) (count : 7 ^ q * k < 2 ^ m) :
    ∃ s, k < (Finset.univ.filter fun x => signature F left right x = s).card := by
  classical
  apply Fintype.exists_lt_card_fiber_of_mul_lt_card (signature F left right)
  simpa [Cube, Fintype.card_pi, ZMod.card] using count

private theorem signature_count {t q : ℕ} (ht : 0 < t) (pairs : 2 * q ≤ 33 * t) :
    7 ^ q * 100 ^ t < 2 ^ (53 * t) := by
  have base : (7 ^ 33 * 100 ^ 2 : ℕ) < 2 ^ 106 := by decide
  have squares : (7 ^ q * 100 ^ t) ^ 2 < ((2 : ℕ) ^ (53 * t)) ^ 2 := calc
    (7 ^ q * 100 ^ t) ^ 2 = 7 ^ (q * 2) * 100 ^ (t * 2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 7 ^ (33 * t) * 100 ^ (t * 2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (7 ^ 33 * 100 ^ 2) ^ t := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t 2]
    _ < (2 ^ 106) ^ t := Nat.pow_lt_pow_left base ht.ne'
    _ = (2 ^ (53 * t)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
  exact lt_of_not_ge fun h => (Nat.pow_le_pow_left h 2).not_gt squares

/-- Every binary input cube has a common signature on more than 100^t inputs. -/
theorem agreement_all_scales {t q : ℕ} (ht : 0 < t) (pairs : 2 * q ≤ 33 * t)
    (F : Cube (53 * t) → Checks (33 * t)) (left right : Fin q → Fin (33 * t)) :
    ∃ s, 100 ^ t < (Finset.univ.filter fun x => signature F left right x = s).card :=
  large_fiber F left right (signature_count ht pairs)

/-- At the first submitted scale at least 272 messages agree on all sixteen differences. -/
theorem agreement_scale_one (F : Cube 53 → Checks 33) (left right : Fin 16 → Fin 33) :
    ∃ s, 272 ≤ (Finset.univ.filter fun x => signature F left right x = s).card :=
  large_fiber F left right (by decide : 7 ^ 16 * 271 < 2 ^ 53)

/-- Within a signature fiber both checks of each pair have exactly the same displacement. -/
theorem equal_displacements {m r q : ℕ} (F : Cube m → Checks r)
    (left right : Fin q → Fin r) {x y : Cube m}
    (agree : signature F left right x = signature F left right y) (j : Fin q) :
    F y (right j) - F x (right j) = F y (left j) - F x (left j) := by
  have point := congrFun agree j
  dsimp [signature] at point
  linear_combination -point

/-- Keeping one member of each pair and all unpaired checks preserves every separating
difference on a signature fiber. The predicate may be any condition on a displacement. -/
theorem keep_separating_check {m r q : ℕ} (F : Cube m → Checks r)
    (left right : Fin q → Fin r) (keep : Finset (Fin r))
    (keepsLeft : ∀ j, left j ∈ keep)
    (covers : ∀ k, k ∈ keep ∨ ∃ j, right j = k)
    (separates : ZMod 7 → Prop) {x y : Cube m}
    (agree : signature F left right x = signature F left right y)
    (witness : ∃ k, separates (F y k - F x k)) :
    ∃ k ∈ keep, separates (F y k - F x k) := by
  obtain ⟨k, hk⟩ := witness
  rcases covers k with retained | ⟨j, rfl⟩
  · exact ⟨k, retained, hk⟩
  · exact ⟨left j, keepsLeft j, equal_displacements F left right agree j ▸ hk⟩

end SevenCycle.PairAgreement

#print axioms SevenCycle.PairAgreement.agreement_all_scales
#print axioms SevenCycle.PairAgreement.agreement_scale_one
#print axioms SevenCycle.PairAgreement.equal_displacements
#print axioms SevenCycle.PairAgreement.keep_separating_check
