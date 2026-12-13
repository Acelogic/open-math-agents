import TensorInformation

/-!
Noisy fitting matrices over the integers. The column lattice of the
numerator supplies the broadcast. A row can be decoded whenever its
centered signed error is strictly smaller than the diagonal separation.
-/
namespace SevenCycle.TensorDecoder
open Finset Module SevenCycle.TensorInformation SevenCycle.TensorCuts
noncomputable section
open Classical

variable {I : Type} [Fintype I]

theorem transmit (M : Matrix I I ℤ) (b : ℕ) :
    ∃ Y : (I → ℤ) → Fin M.rank → ZMod (2^(b+1)),
    ∀ x y, Y x = Y y → ∀ i, (2:ℤ)^(b+1) ∣ ∑ j, M i j * (x j - y j) := by
  let B : Basis (Fin M.rank) ℤ (LinearMap.range M.mulVecLin) := finBasis ℤ _
  let v (x : I → ℤ) : LinearMap.range M.mulVecLin := ⟨M.mulVecLin x,x,rfl⟩
  let w (x : I → ℤ) := B.equivFun (v x)
  refine ⟨fun x k => ↑(w x k),?_⟩
  intro x y h i
  have he (u : I → ℤ) : ∑ k, w u k * (B k).val i = ∑ j, M i j * u j := by
    have eq := congrArg (fun t : LinearMap.range M.mulVecLin => t.val i) (B.sum_equivFun (v u))
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul] at eq
    exact eq
  simp only [mul_sub,sum_sub_distrib,← he]
  rw [←sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  rw [←sub_mul]
  have q := (ZMod.intCast_eq_intCast_iff_dvd_sub (w y k) (w x k) (2^(b+1))).mp
    (congrFun h.symm k)
  push_cast at q
  exact dvd_mul_of_dvd_left q _

def bit (x : Bits I) (i : I) : ℤ := if x i then 1 else 0

def spin (x : Bits I) (i : I) : ℝ := 2 * (bit x i:ℝ) - 1

def flip (i : I) (x : Bits I) : Bits I := Function.update x i (!(x i))

omit [Fintype I] in
theorem flip_twice (i : I) : Function.Involutive (flip i) := by
  intro x
  ext j
  by_cases e : j = i <;> simp [flip,e]

theorem ortho (i j : I) :
    ∑ x : Bits I, spin x i * spin x j =
      if i = j then (Fintype.card (Bits I):ℝ) else 0 := by
  by_cases e : i = j
  · have one (x : Bits I) : spin x i * spin x i = 1 := by
      unfold spin bit
      cases x i <;> norm_num
    subst j
    simp [one]
  rw [if_neg e]
  have opposite (x : Bits I) : spin (flip i x) i * spin (flip i x) j =
      -(spin x i * spin x j) := by
    have a : spin (flip i x) i = - spin x i := by
      simp [spin,bit,flip]
      cases x i <;> norm_num
    have b : spin (flip i x) j = spin x j := by simp [spin,bit,flip,Ne.symm e]
    rw [a,b,neg_mul]
  have h := Equiv.sum_comp ((flip_twice i).toPerm (flip i)) (fun x => spin x i * spin x j)
  change ∑ x, spin (flip i x) i * spin (flip i x) j = _ at h
  simp only [opposite,sum_neg_distrib] at h
  linarith

def noise (f : I → ℝ) (x : Bits I) : ℝ := ∑ j, f j * spin x j

theorem energy (f : I → ℝ) :
    ∑ x : Bits I, noise f x ^ 2 = (Fintype.card (Bits I):ℝ) * ∑ j, f j ^ 2 := by
  simp only [noise,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, (f i*f j) * ∑ x : Bits I, spin x i * spin x j := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [ortho,mul_ite,mul_comm]


theorem gap {a : ℝ} (ha : |a| ≤ 1) (k : ℤ) : |a| ≤ |a - 2 * k| := by
  by_cases hk : k = 0
  · simp [hk]
  have hr : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by simpa using Int.add_one_le_of_lt (abs_pos.mpr hk))
  have h := abs_add_le (2*(k:ℝ)-a) a
  rw [sub_add_cancel,abs_mul,abs_sub_comm] at h
  norm_num at h
  linarith

theorem distinguish {a u v : ℝ} (ha : |a| ≤ 1) (hu : u^2 < a^2) (hv : v^2 < a^2)
    (k : ℤ) {s t : ℤ} (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1)
    (eq : a * ((s:ℝ)-t) - (u-v)/2 = 2*k) : s = t := by
  have hu' := sq_lt_sq.mp hu
  have hv' := sq_lt_sq.mp hv
  have aux : |(u-v)/2| < |a| := by
    rw [abs_div]
    norm_num
    linarith [abs_sub u v]
  by_contra h
  have e : |a*((s:ℝ)-t)| = |a| := by
    rw [abs_mul]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> first | contradiction | norm_num
  have q := gap (a:=a*((s:ℝ)-t)) (e.trans_le ha) k
  rw [e,show a * ((s:ℝ)-t) - 2*k = (u-v)/2 by linarith] at q
  exact aux.not_ge q

variable {m : ℕ}

def Fits (lab : I → Word m) (M : Matrix I I ℤ) (b : ℕ) (a : I → ℝ)
    (G : I → I → ℤ) (E : I → I → ℝ) : Prop :=
  ∀ i j, hidden lab i j →
    (M i j:ℝ) + 2^(b+1) * G i j = 2^b * ((if i = j then a i else 0) - E i j)

theorem signed_difference (f : I → ℝ) (x y : Bits I) :
    (noise f x - noise f y)/2 = ∑ j, f j * ((bit x j:ℝ) - bit y j) := by
  rw [noise,noise,←sum_sub_distrib,sum_div]
  exact sum_congr rfl fun j _ => by unfold spin; ring

theorem row_equation {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E)
    (i : I) (x y : Bits I)
    (h : (2:ℤ)^(b+1) ∣ ∑ j, M i j * (bit x j - bit y j))
    (near : ∀ j, ¬ hidden lab i j → x j = y j) :
    ∃ k : ℤ, a i * ((bit x i:ℝ)-bit y i) - (noise (E i) x - noise (E i) y)/2 = 2*k := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k + ∑ j, G i j * (bit x j - bit y j),?_⟩
  have eq (j : I) :
      (((if i = j then a i else 0) - E i j) * ((bit x j:ℝ) - bit y j)) * 2^b =
      (M i j:ℝ) * ((bit x j:ℝ) - bit y j) +
        2^(b+1) * ((G i j:ℝ) * ((bit x j:ℝ) - bit y j)) := by
    by_cases hm : hidden lab i j
    · rw [←mul_assoc,←add_mul,fit _ _ hm]
      ring
    · simp [bit,near _ hm]
  have total := sum_congr (s₁:=univ) rfl fun j _ => eq j
  have hk' := congrArg (fun z : ℤ => (z:ℝ)) hk
  push_cast at hk' ⊢
  rw [←sum_mul,sum_add_distrib,←mul_sum] at total
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at total
  rw [signed_difference]
  apply mul_right_cancel₀ (show (2:ℝ)^b ≠ 0 by positivity)
  rw [pow_succ] at total hk'
  linarith only [total,hk']


theorem bits_bound {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ} {a : I → ℝ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b a G E) (ha : ∀ i, |a i| ≤ 1) :
    ∑ i, (a i ^ 2 / 2 - 2 * ∑ j, E i j ^ 2) ≤
      (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  obtain ⟨Y,hY⟩ := transmit M b
  have z (x : Bits I) (i : I) : bit x i = 0 ∨ bit x i = 1 := by
    unfold bit
    split <;> simp
  have q := broadcast (fun x => Y (bit x)) lab (fun i => a i ^ 2) (fun i => ∑ j, E i j ^ 2)
    (fun _ => sq_nonneg _) (by
      intro i
      simpa using sq_le_sq.mpr (show |a i| ≤ |(1:ℝ)| by simpa using ha i))
    (fun i x => noise (E i) x ^ 2) (fun _ _ => sq_nonneg _) (fun i => (energy (E i)).le)
    (by
      intro i x y hy hn hx hy'
      obtain ⟨k,hk⟩ := row_equation fit i x y (hY _ _ hy i) hn
      have t := distinguish (ha i) hx hy' k (z x i) (z y i) hk
      unfold bit at t
      cases ex : x i <;> cases ey : y i <;> simp [ex,ey] at t ⊢)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul] at q
  push_cast at q
  rw [Real.log_pow] at q
  push_cast at q
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [q]

def total (E : I → I → ℝ) : ℝ := ∑ i, ∑ j, E i j ^ 2

theorem noisy_rank {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b (fun _ => 1) G E) :
    (Fintype.card I:ℝ) / 2 - 2 * total E ≤ (2:ℝ)^m * ((b:ℝ)+1) * M.rank := by
  have h := bits_bound fit (by simp)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  unfold total
  linarith

theorem small_noise {lab : I → Word m} {M : Matrix I I ℤ} {b : ℕ}
    {G : I → I → ℤ} {E : I → I → ℝ} (fit : Fits lab M b (fun _ => 1) G E)
    {d : ℕ} (hc : Fintype.card I = 7^m*d) (he : 16 * total E ≤ Fintype.card I) :
    (7/2:ℝ)^m * (3*d/8:ℝ) ≤ ((b:ℝ)+1) * M.rank := by
  have q := noisy_rank fit
  rw [hc] at q he
  push_cast at q he
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [q,he]

end

end SevenCycle.TensorDecoder

#print axioms SevenCycle.TensorDecoder.transmit
#print axioms SevenCycle.TensorDecoder.flip_twice
#print axioms SevenCycle.TensorDecoder.ortho
#print axioms SevenCycle.TensorDecoder.energy
#print axioms SevenCycle.TensorDecoder.gap
#print axioms SevenCycle.TensorDecoder.distinguish
#print axioms SevenCycle.TensorDecoder.signed_difference
#print axioms SevenCycle.TensorDecoder.row_equation
#print axioms SevenCycle.TensorDecoder.bits_bound
#print axioms SevenCycle.TensorDecoder.noisy_rank
#print axioms SevenCycle.TensorDecoder.small_noise
