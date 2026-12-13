import PairRelaxation

/-!
The largest type at length 7b is exactly the balanced one. Replacing
a marked high-frequency symbol by a low-frequency one gives an
injection of marked words and forces strict growth unless balanced.
-/
namespace SevenCycle.PairBalanced
open Finset Function SevenCycle.PairSeed SevenCycle.PairKernel
  SevenCycle.PairRelaxation
noncomputable section

variable {n : ℕ}
abbrev W (n : ℕ) := Vec (Fin n)
def freq (x : W n) (a : Letter) := (univ.filter fun i => x i = a).card
def cls (n : ℕ) (g : Letter → ℕ) := univ.filter fun x : W n => freq x = g
def balanced (m : ℕ) := cls (7*m) (fun _ => m)

theorem total (x : W n) : ∑ t, freq x t = n := by
  have h := card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin n))) (t:=univ)
    (f:=x) (by simp)
  simpa [freq] using h.symm

theorem swap_freq (x : W n) (i : Fin n) (b t : Letter) :
    freq (update x i b) t + (if x i=t then 1 else 0) =
    freq x t + (if b=t then 1 else 0) := by
  unfold freq
  rw [card_filter,card_filter,←add_sum_erase _ _ (mem_univ i),
    ←add_sum_erase univ (fun j => if x j=t then 1 else 0) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, if update x i b j=t then 1 else 0) =
      ∑ j ∈ univ.erase i, if x j=t then 1 else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [e,update_self]
  omega

def marks (n : ℕ) (g : Letter → ℕ) (a : Letter) :=
  ((cls n g) ×ˢ (univ : Finset (Fin n))).filter fun p => p.1 p.2 = a

theorem marked (n : ℕ) (g : Letter → ℕ) (a : Letter) :
    (marks n g a).card = (cls n g).card*g a := by
  rw [marks,card_filter,sum_product]
  calc
    _ = ∑ _x ∈ cls n g, g a := by
      apply sum_congr rfl
      intro x hx
      have h := congrFun (mem_filter.mp hx).2 a
      simpa only [freq,card_filter] using h
    _ = _ := by simp

def shift (g : Letter → ℕ) (a b t : Letter) :=
  g t + (if b=t then 1 else 0) - (if a=t then 1 else 0)

theorem growth (n : ℕ) (g : Letter → ℕ) (a b : Letter) :
    (cls n g).card*g a ≤ (cls n (shift g a b)).card*shift g a b b := by
  rw [←marked,←marked]
  let f : (W n × Fin n) → W n × Fin n := fun p => (update p.1 p.2 b, p.2)
  apply card_le_card_of_injOn f
  · rintro ⟨x,i⟩ hx
    simp only [coe_filter,Set.mem_ofPred_eq,mem_product,cls,mem_filter,
      mem_univ,true_and,and_true,marks] at hx
    change freq x = g ∧ x i = a at hx
    simp only [f,marks,mem_coe,mem_filter,mem_product,cls,mem_univ,true_and,and_true,
      update_self]
    funext t
    have h := swap_freq x i b t
    rw [hx.1,hx.2] at h
    unfold shift
    omega
  · have left : ∀ p ∈ marks n g a, (update (f p).1 (f p).2 a, (f p).2) = p := by
      rintro ⟨x,i⟩ hp
      have h : x i = a := (mem_filter.mp hp).2
      simp [f,←h]
    intro p hp q hq e
    rw [←left p hp,←left q hq,e]

theorem largest (n : ℕ) :
    ∃ g, (∃ x : W n, freq x = g) ∧ 7^n ≤ (n+1)^7 * (cls n g).card ∧
      ∀ h, (cls n h).card ≤ (cls n g).card := by
  obtain ⟨w,_,hw⟩ := exists_max_image univ
    (fun x : W n => (cls n (freq x)).card) univ_nonempty
  have maxc (g : Letter → ℕ) : (cls n g).card ≤ (cls n (freq w)).card := by
    rcases (cls n g).eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    · rw [←(mem_filter.mp hx).2]
      exact hw x (mem_univ _)
  refine ⟨freq w,⟨w,rfl⟩,?_,maxc⟩
  let tag (x : W n) (a : Letter) : Fin (n+1) :=
    ⟨freq x a,Nat.lt_succ_of_le (by simpa [freq] using
      (card_filter_le (s:=(univ : Finset (Fin n))) (p:=fun i => x i = a)))⟩
  have h := card_eq_sum_card_fiberwise (s:=(univ : Finset (W n)))
    (t:=univ) (f:=tag) (by simp)
  have step (v : Letter → Fin (n+1)) (_ : v ∈ univ) :
      (univ.filter fun x => tag x = v).card ≤ (cls n (freq w)).card := by
    apply le_trans _ (maxc (fun a => (v a).val))
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,funext fun a =>
      congrArg Fin.val (congrFun (mem_filter.mp hx).2 a)⟩
  have q := sum_le_sum step
  rw [sum_const,smul_eq_mul] at q
  simpa [W,Vec,Letter,ZMod.card] using h.trans_le q

theorem density (m : ℕ) : 7^(7*m) ≤ (7*m+1)^7*(balanced m).card := by
  obtain ⟨g,⟨x,hx⟩,hc,hg⟩ := largest (7*m)
  have hpos : 0 < (cls (7*m) g).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have eq : (∑ t, g t) = ∑ _t : Letter, m := by
    rw [←hx,total]; simp [Letter,ZMod.card]
  have same : g = fun _ => m := by
    by_contra h
    have lo : ∃ t, g t < m := by
      by_contra! ht
      exact h (funext fun t =>
        ((sum_eq_sum_iff_of_le (fun i _ => ht i)).mp eq.symm t (mem_univ _)).symm)
    have hi : ∃ t, m < g t := by
      by_contra! ht
      exact h (funext fun t =>
        (sum_eq_sum_iff_of_le (fun i _ => ht i)).mp eq t (mem_univ _))
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := lo
    have le := (growth (7*m) g a b).trans (Nat.mul_le_mul_right _ (hg _))
    have hlt : shift g a b b < g a := by simp only [shift,if_true]; omega
    exact (Nat.mul_lt_mul_of_pos_left hlt hpos).not_ge le
  rw [same] at hc
  exact hc

theorem balanced_score (m : ℕ) {U : ℕ → ℝ} {Z : ℝ} (h : Budget (7*m) U Z) :
    ∃ X, Feasible (fun x : ↥(balanced m) => x.val) U X ∧
      (3:ℝ)/4*Z/((7*(m:ℝ)+1)^7) ≤ score X := by
  have hd := density m
  have hn : Nonempty ↥(balanced m) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe]
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q,mul_zero] at hd
    exact (by positivity : 0 < (7:ℕ)^(7*m)).not_ge hd
  have h' : Budget (Fintype.card (Fin (7*m))) U Z := by simpa using h
  obtain ⟨X,hX,hc⟩ := main (z:=fun x : ↥(balanced m) => x.val) Subtype.val_injective h'
  refine ⟨X,hX,le_trans ?_ hc⟩
  rw [Fintype.card_coe,Fintype.card_fin,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) h.nn)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ ((7*(m:ℝ)+1)^7)]
  exact_mod_cast hd

end

end SevenCycle.PairBalanced

#print axioms SevenCycle.PairBalanced.total
#print axioms SevenCycle.PairBalanced.swap_freq
#print axioms SevenCycle.PairBalanced.marked
#print axioms SevenCycle.PairBalanced.growth
#print axioms SevenCycle.PairBalanced.largest
#print axioms SevenCycle.PairBalanced.density
#print axioms SevenCycle.PairBalanced.balanced_score
