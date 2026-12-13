import PhaseElimination

/-!
All three phase choices are counted by averaging the two-symbol bases.
At every length n, the number of word/phase starts with boundedly many
returns is at most 9^n, independent of the number of words.
-/
namespace SevenCycle.PhaseDensity
open SevenCycle.TensorPhase SevenCycle.TensorPhaseProduct SevenCycle.PhaseOrbit
  SevenCycle.PhaseElimination
open Finset Classical
noncomputable section
variable {I X : Type}

def other (a s : Phase) : Phase := -(a+s)

theorem third : ∀ a s c : Phase, a ≠ s → c ≠ s → (c ≠ other a s ↔ c = a) := by
  decide

def dual (a s : Mark I) : Mark I := fun i => other (a i) (s i)

theorem isolate {a s c : Mark I} (h : separate a s) (g : separate c s) :
    separate c (dual a s) ↔ c = a := by
  exact (show (∀ i, c i ≠ other (a i) (s i)) ↔ ∀ i, c i = a i from
    forall_congr' fun i => third _ _ _ (h i) (g i)).trans funext_iff.symm

variable [Fintype I]

def observer (x : Word I) (a : Mark I) : Packet I →ₗ[Bit] Bit where
  toFun u := dot (row x a) u
  map_add' u v := by simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c v := by simp only [dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_left_comm _ c,mul_sum]

theorem see (x : Word I) {a s c : Mark I} (h : separate a s) (g : separate c s) :
    observer x (dual a s) (entry x c) = if c = a then 1 else 0 := by
  change dot (row x (dual a s)) (entry x c) = _
  rw [row_entry]
  simp only [self_enabled,self_step,true_and,isolate h g]

theorem basis_bound (x : Word I) (s : Mark I) (S : Finset (Mark I)) (V : Space I)
    (h : ∀ a ∈ S, entry x a ∈ V) :
    (S.filter fun a => separate a s).card ≤ Module.finrank Bit V := by
  let W := S.filter fun a => separate a s
  let f (a : W) : V := ⟨entry x a, h a (mem_filter.mp a.property).1⟩
  have sep (a : W) : separate a.val s := (mem_filter.mp a.property).2
  have lin : LinearIndependent Bit f := by
    rw [Fintype.linearIndependent_iff]
    intro u hu i
    let g := (observer x (dual i.val s)).comp V.subtype
    have br (j : W) : g (f j) = if j = i then 1 else 0 := by
      change observer _ _ (entry x j.val) = _
      rw [see x (sep i) (sep j)]
      simp only [Subtype.val_inj]
    have e := congrArg g hu
    simp only [map_sum,map_smul,br,map_zero,smul_eq_mul] at e
    simpa using e
  have r := lin.fintype_card_le_finrank
  simpa only [Fintype.card_coe] using r

theorem number_bases (a : Mark I) :
    ∑ s : Mark I, (if separate a s then 1 else 0 : ℕ) = 2^Fintype.card I := by
  have h : ∀ q : Phase, ∑ r : Phase, (if q ≠ r then 1 else 0 : ℕ) = 2 := by decide
  have e : (∏ i, ∑ r : Phase, (if a i ≠ r then 1 else 0 : ℕ)) =
      ∑ s : Mark I, (if separate a s then 1 else 0 : ℕ) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl ?_
    intro s _
    split
    next hs => exact prod_eq_one (fun i _ => if_pos (hs i))
    next hs =>
      unfold separate at hs
      obtain ⟨i,hi⟩ := not_forall.mp hs
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [← e]
  simp only [h,prod_const,card_univ]

theorem all_bases (x : Word I) (S : Finset (Mark I)) (V : Space I)
    (h : ∀ a ∈ S, entry x a ∈ V) :
    S.card * 2^Fintype.card I ≤ 3^Fintype.card I * Module.finrank Bit V := by
  have q := sum_le_sum (s:=univ) (fun (s : Mark I) _ => basis_bound x s S V h)
  simp only [card_filter] at q
  rw [sum_comm] at q
  simpa only [number_bases,sum_const,smul_eq_mul,card_univ,Mark,Fintype.card_fun,
    show Fintype.card Phase = 3 by decide] using q

def blocked (z : X → Word I) (k : ℕ) (x : X) : Finset (Mark I) :=
  univ.filter fun a => ¬ returns z x k a

theorem blocked_bound [Fintype X] (z : X → Word I) (k : ℕ) :
    ∑ x, (blocked z k x).card ≤ 9^Fintype.card I := by
  have one (x : X) := all_bases (z x) (blocked z k x) (stopped z x k)
    (fun a ha => in_stopped (mem_filter.mp ha).2)
  have t := sum_le_sum (s:=univ) (fun x _ => one x)
  rw [←sum_mul,←mul_sum] at t
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^Fintype.card I by positivity)
  refine t.trans ?_
  have s := Nat.mul_le_mul_left (3^Fintype.card I) (stopped_dimension z k)
  rw [←mul_pow] at s
  rw [←mul_pow]
  exact s

theorem many_returns [Fintype X] (z : X → Word I)
    (big : 3^Fintype.card I < Fintype.card X) (k : ℕ) :
    ∃ x a, returns z x k a := by
  by_contra! h
  have eq (x : X) : blocked z k x = univ := by
    ext a
    simp [blocked,h]
  have q := blocked_bound z k
  simp only [eq,card_univ,Mark,Fintype.card_fun,sum_const,smul_eq_mul,
    show Fintype.card Phase = 3 by decide] at q
  have s := Nat.mul_lt_mul_of_pos_right big (show 0 < (3:ℕ)^Fintype.card I by positivity)
  rw [←mul_pow] at s
  exact (not_lt.mpr q) s


omit [Fintype I] in
theorem fewer {z : X → Word I} {x : X} {k t : ℕ} {a : Mark I}
    (h : k ≤ t) (p : returns z x t a) : returns z x k a := by
  induction k generalizing t a with
  | zero => trivial
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨y,b,r,m,n,p⟩ := p
      exact ⟨y,b,r,m,n,ih (Nat.le_of_succ_le_succ h) p⟩

def transient (z : X → Word I) (x : X) : Finset (Mark I) :=
  univ.filter fun a => ¬ ∀ k, returns z x k a

theorem common_cut [Fintype X] (z : X → Word I) :
    ∃ K, ∀ x, transient z x = blocked z K x := by
  have ex (p : X × Mark I) : ∃ k, (¬ ∀ t, returns z p.1 t p.2) →
      ¬ returns z p.1 k p.2 := by
    by_cases h : ∀ t, returns z p.1 t p.2
    · exact ⟨0,fun f => (f h).elim⟩
    obtain ⟨k,hk⟩ := not_forall.mp h
    exact ⟨k,fun _ => hk⟩
  choose f hf using ex
  let K := univ.sup f
  refine ⟨K,fun x => ?_⟩
  ext a
  simp only [transient,blocked,mem_filter,mem_univ,true_and]
  constructor
  · intro bad r
    exact hf (x,a) bad (fewer (le_sup (f:=f) (mem_univ (x,a))) r)
  · exact fun h r => h (r K)

theorem transient_bound [Fintype X] (z : X → Word I) :
    ∑ x, (transient z x).card ≤ 9^Fintype.card I := by
  obtain ⟨K,h⟩ := common_cut z
  simp only [h]
  exact blocked_bound z K

theorem recurrent [Fintype X] (z : X → Word I)
    (big : 3^Fintype.card I < Fintype.card X) :
    ∃ x a, ∀ k, returns z x k a := by
  obtain ⟨K,h⟩ := common_cut z
  obtain ⟨x,a,r⟩ := many_returns z big K
  refine ⟨x,a,?_⟩
  by_contra f
  have w : a ∈ transient z x := mem_filter.mpr ⟨mem_univ _,f⟩
  rw [h] at w
  exact (mem_filter.mp w).2 r
end

end SevenCycle.PhaseDensity

#print axioms SevenCycle.PhaseDensity.third
#print axioms SevenCycle.PhaseDensity.isolate
#print axioms SevenCycle.PhaseDensity.see
#print axioms SevenCycle.PhaseDensity.basis_bound
#print axioms SevenCycle.PhaseDensity.number_bases
#print axioms SevenCycle.PhaseDensity.all_bases
#print axioms SevenCycle.PhaseDensity.blocked_bound
#print axioms SevenCycle.PhaseDensity.many_returns
#print axioms SevenCycle.PhaseDensity.fewer
#print axioms SevenCycle.PhaseDensity.common_cut
#print axioms SevenCycle.PhaseDensity.transient_bound
#print axioms SevenCycle.PhaseDensity.recurrent
