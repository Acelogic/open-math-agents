import PhaseOrbit

/-!
Eliminate a word using a finite geometric series. The correction
lowers the number of possible returns to the word just processed.
-/
namespace SevenCycle.PhaseElimination
open SevenCycle.TensorPhase SevenCycle.TensorPhaseProduct SevenCycle.PhaseOrbit
open Finset Submodule Classical
noncomputable section
variable {I X : Type}

def wipe (L P : Op I) : ℕ → Op I
  | 0 => L
  | k+1 => wipe L P k - L.comp (P.comp (wipe L P k))

theorem wipe_step (L P : Op I) (k : ℕ) (v : Packet I) :
    wipe L P (k+1) v = wipe L P k (v - P (L v)) := by
  induction k with
  | zero => simp [wipe]
  | succ k ih =>
    change wipe L P (k+1) v - L (P (wipe L P (k+1) v)) = _
    rw [ih]
    rfl

theorem wipe_preserve (L P : Op I) (k : ℕ) (v : Packet I) (h : L v = 0) :
    wipe L P k v = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [wipe_step,h,map_zero,sub_zero,ih]

variable [Fintype I]

theorem empty_stop (z : X → Word I) (x : X) {v : Packet I}
    (h : v ∈ stopped z x 0) : v = 0 := by
  have q : stopped z x 0 ≤ ⊥ := by
    apply span_le.mpr
    rintro _ ⟨_,ha,_⟩
    exact (ha trivial).elim
  exact (Submodule.mem_bot _).mp (q h)

theorem wipe_stop (z : X → Word I) {S : Finset X} {x : X} {L : Op I}
    (h : Uses z S L) (hx : x ∉ S) (k : ℕ) (v : Packet I)
    (hv : v ∈ stopped z x k) : wipe L (proj z x) k v = 0 := by
  induction k generalizing v with
  | zero => rw [empty_stop _ _ hv,map_zero]
  | succ k ih =>
    rw [wipe_step]
    exact ih _ (SevenCycle.PhaseOrbit.drop z h hx k hv)

theorem detect (z : X → Word I) {S : Finset X} {x : X} {L : Op I}
    (h : Uses z S L) (hx : x ∉ S) (k : ℕ) (v : Packet I)
    (hv : v ∈ stopped z x k) (hv' : L v = 0) : v = 0 := by
  induction k with
  | zero => exact empty_stop _ _ hv
  | succ k ih =>
    apply ih
    simpa only [hv',map_zero,sub_zero] using SevenCycle.PhaseOrbit.drop z h hx k hv

theorem wipe_uses (z : X → Word I) {S : Finset X} (x : X) {L : Op I}
    (h : Uses z S L) (k : ℕ) : Uses z (insert x S) (wipe L (proj z x) k) := by
  have hl := uses_mono h (subset_insert x S)
  induction k with
  | zero => exact hl
  | succ k ih =>
    intro y a
    let V := orbit z (insert x S) y a
    let u := entry (z y) a
    let A := wipe L (proj z x) k
    have g : A u - u ∈ V := ih y a
    have b : proj z x (A u) ∈ V := by
      have e := proj_keeps z (mem_insert_self x S) y a g
      have f := one_move z (mem_insert_self x S) y a
      simpa only [u,map_sub,sub_add_cancel] using V.add_mem e f
    change A u - L (proj z x (A u)) - u ∈ V
    rw [sub_right_comm]
    exact V.sub_mem g (uses_keeps hl y a b)

theorem eliminate (z : X → Word I) (S : Finset X) (k : ℕ) :
    ∃ L : Op I, Uses z S L ∧ ∀ x ∈ S, ∀ v ∈ stopped z x k, L v = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id,?_,by simp⟩
    intro x a
    simp
  | @insert x S hx ih =>
    obtain ⟨L,h,hL⟩ := ih
    refine ⟨wipe L (proj z x) k, wipe_uses z x h k,?_⟩
    intro y hy v hv
    rcases mem_insert.mp hy with rfl|m
    · exact wipe_stop z h hx k v hv
    · exact wipe_preserve _ _ _ _ (hL y m v hv)

variable [Fintype X]

theorem independent_packets (z : X → Word I) (k : ℕ) (u : X → Packet I)
    (h : ∀ x, u x ∈ stopped z x k) (zero : ∑ x, u x = 0) (y : X) :
    u y = 0 := by
  obtain ⟨L,hl,kill⟩ := eliminate z (univ.erase y) k
  apply detect z hl (notMem_erase _ _) k _ (h y)
  have q := congrArg L zero
  rw [map_sum,map_zero,← add_sum_erase _ _ (mem_univ y),
    sum_eq_zero (fun t ht => kill t ht _ (h t)),add_zero] at q
  exact q

theorem stopped_dimension (z : X → Word I) (k : ℕ) :
    ∑ x, Module.finrank Bit (stopped z x k) ≤ 6^Fintype.card I := by
  let f : (∀ x, stopped z x k) →ₗ[Bit] Packet I :=
    { toFun := fun u => ∑ i, (u i : Packet I)
      map_add' := by intro u v; simp [sum_add_distrib]
      map_smul' := by intro c u; simp [smul_sum] }
  have inj : Function.Injective f := by
    intro u v e
    have eq : ∑ x, ((u x : Packet I) - (v x : Packet I)) = 0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr e
    funext x
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact independent_packets z k _ (fun j => (stopped z j k).sub_mem (u j).property (v j).property) eq x
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at le
  simpa [Packet,Wire,Port] using le

end

end SevenCycle.PhaseElimination

#print axioms SevenCycle.PhaseElimination.wipe_step
#print axioms SevenCycle.PhaseElimination.wipe_preserve
#print axioms SevenCycle.PhaseElimination.empty_stop
#print axioms SevenCycle.PhaseElimination.wipe_stop
#print axioms SevenCycle.PhaseElimination.detect
#print axioms SevenCycle.PhaseElimination.wipe_uses
#print axioms SevenCycle.PhaseElimination.eliminate
#print axioms SevenCycle.PhaseElimination.independent_packets
#print axioms SevenCycle.PhaseElimination.stopped_dimension
