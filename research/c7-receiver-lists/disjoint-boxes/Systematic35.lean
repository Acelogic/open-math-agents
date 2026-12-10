import Mathlib

namespace SevenCycle.Systematic35

set_option maxRecDepth 12000

abbrev Letter := ZMod 7
abbrev Word (n : ℕ) := Fin n → Letter
abbrev Small (d : Letter) := d = 0 ∨ d = 1 ∨ d = 6
abbrev Close (a b : Letter) := Small (a - b)
abbrev Near {n : ℕ} (x y : Word n) := ∀ i, Close (x i) (y i)

private theorem close_symm : ∀ a b : Letter, Close a b → Close b a := by decide +kernel

private theorem near_cycle : ∀ a b : Fin 7,
    Close (a : Letter) (b : Letter) ↔ a = b ∨ (SimpleGraph.cycleGraph 7).Adj a b := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def digit (a : ℕ) : Letter := ⟨a % 7, Nat.mod_lt _ (by decide)⟩

private def unpack : (n : ℕ) → ℕ → Word n
  | 0, _ => Fin.elim0
  | n+1, a => Fin.cons (digit a) (unpack n (a / 7))

private def digitTest (a b : ℕ) : Bool :=
  let d := (a + 7 - b) % 7
  d == 0 || d == 1 || d == 6

private theorem digit_valid : ∀ a b : Fin 7, Close (a : Letter) (b : Letter) →
    digitTest a.val b.val = true := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def packedNear : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, a, b => digitTest (a % 7) (b % 7) && packedNear n (a / 7) (b / 7)

private theorem packed_of_near (n a b : ℕ) (h : Near (unpack n a) (unpack n b)) :
    packedNear n a b = true := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨digit_valid (digit a) (digit b) (h 0), ih _ _ (fun i => h i.succ)⟩

private def checkList (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => rest.all (fun b => decide (packedNear n a b = false)) && checkList n rest

private theorem checkList_sound (n : ℕ) (L : List ℕ) (h : checkList n L = true) :
    L.Pairwise fun a b => packedNear n a b = false := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have parts := Bool.and_eq_true_iff.mp h
    apply List.pairwise_cons.mpr
    exact ⟨fun b hb => of_decide_eq_true (List.all_eq_true.mp parts.1 b hb), ih parts.2⟩

private theorem separated_of_pairwise {n : ℕ} {L : List ℕ}
    (cert : L.Pairwise fun a b => packedNear n a b = false)
    (i j : Fin L.length) (h : Near (unpack n (L.get i)) (unpack n (L.get j))) : i = j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have zero := (List.pairwise_iff_get.mp cert) i j lt
    have one := packed_of_near _ _ _ h
    simp_all
  · have zero := (List.pairwise_iff_get.mp cert) j i gt
    have one := packed_of_near _ _ _ (fun k => close_symm _ _ (h k))
    simp_all

-- Little-endian base-seven coordinates from the public 367-word code.
private def seed : List ℕ :=
  [700, 5208, 9716, 14567, 4669, 9177, 13692, 1393, 5852, 10360, 15211, 2912, 7420, 11054, 3557, 8065,
    12573, 617, 5132, 11698, 16549, 4250, 8758, 1261, 5769, 10284, 14792, 2493, 9402, 13910, 1954, 6462,
    15730, 3088, 7596, 12104, 148, 7057, 11565, 16423, 3781, 8240, 12748, 792, 5300, 9808, 14659, 4768,
    8933, 13441, 1485, 5944, 10452, 15303, 3004, 7519, 14085, 2129, 6637, 11145, 15996, 3648, 373, 4881,
    11790, 16641, 4342, 8850, 1360, 5525, 10033, 14884, 2585, 9494, 14002, 2053, 6218, 10677, 15528, 3229,
    7737, 12245, 289, 7156, 11321, 16172, 3873, 8332, 12840, 884, 5392, 9907, 14415, 4517, 9025, 13533,
    1577, 6036, 15402, 2760, 7268, 14177, 2221, 6729, 11237, 3747, 7912, 12420, 464, 4972, 11881, 16732,
    1109, 5617, 10125, 14976, 2677, 9593, 13758, 1802, 6310, 10769, 15620, 3321, 7829, 12344, 45, 6954,
    11462, 16313, 4014, 8473, 983, 5148, 9656, 14507, 4609, 9117, 13625, 6135, 10300, 15151, 2852, 7360,
    14269, 2313, 6828, 10993, 3496, 8004, 12512, 556, 5064, 11980, 16488, 4189, 8697, 13156, 1200, 5708,
    15075, 2433, 9342, 13850, 1894, 6402, 10861, 15712, 3420, 7585, 12093, 137, 7046, 11554, 16405, 8572,
    12737, 781, 5289, 9797, 14648, 4750, 9216, 13381, 5884, 10392, 15243, 2944, 7452, 14368, 2069, 6577,
    11085, 3588, 8096, 12604, 655, 4820, 11729, 16580, 4281, 8789, 13248, 5807, 9972, 14823, 2524, 9433,
    13941, 1985, 10960, 15468, 3169, 7677, 12185, 229, 7138, 11653, 16161, 3862, 8321, 12829, 873, 5381,
    9889, 14747, 4506, 9014, 13522, 6025, 10533, 15384, 3043, 7208, 14117, 2161, 6669, 11177, 8195, 12360,
    404, 4912, 11821, 4373, 8888, 13347, 1048, 5556, 10064, 14040, 10708, 6012, 10520, 15371, 3079, 7244,
    2197, 6705, 11213, 16064, 8231, 440, 4948, 11857, 16708, 4409, 8875, 13677, 1035, 5543, 10051, 14902,
    2603, 9512, 1728, 6236, 10695, 15546, 3247, 7755, 314, 6880, 11388, 16239, 3940, 8399, 951, 5466,
    9631, 14482, 4584, 9092, 13600, 1644, 6110, 15120, 2821, 7329, 2282, 6790, 11305, 3465, 7973, 525,
    5033, 11942, 16800, 4158, 8666, 1169, 5677, 10185, 15036, 2695, 9261, 13769, 1813, 6321, 10780, 15631,
    7847, 56, 6965, 11473, 16324, 4025, 12999, 3332, 12012, 8491, 14329, 6545, 14238, 10612, 2380, 15813,
    12824, 10879, 15905, 13266, 10551, 12672, 4440, 15795, 13065, 8606, 12981, 1376, 15887, 1292, 10217, 4106,
    3680, 16329, 215, 9525, 1741, 6249, 859, 5367, 1566, 12263, 12907, 11402, 1553, 12095, 12739]

-- The last three letters of words with both first letters in {0,1}.
private def tailSeed : List ℕ :=
  [321, 63, 155, 247, 3, 144, 236, 335, 77, 168, 260, 16, 108, 200, 299, 55,
    189, 281, 37, 129, 220, 319, 160, 1, 142, 234, 333, 82, 68, 245, 222]

private def checkWord (i : Fin 367) : Word 5 := unpack 5 (seed.get i)
private def tailWord (i : Fin 31) : Word 3 := unpack 3 (tailSeed.get i)

set_option maxHeartbeats 2000000 in
private theorem seed_pairwise : seed.Pairwise fun a b => packedNear 5 a b = false := by
  exact checkList_sound _ _ (by decide +kernel)

private theorem tail_pairwise : tailSeed.Pairwise fun a b => packedNear 3 a b = false := by
  exact checkList_sound _ _ (by decide +kernel)

theorem check_separates (i j : Fin 367) (h : Near (checkWord i) (checkWord j)) : i = j :=
  separated_of_pairwise seed_pairwise i j h

theorem tail_separates (i j : Fin 31) (h : Near (tailWord i) (tailWord j)) : i = j :=
  separated_of_pairwise tail_pairwise i j h

/-- The two-letter linear syndrome of a raw five-letter block. -/
def syndrome (x : Word 5) : Letter × Letter :=
  (x 0 + x 2 + x 3 + 3 * x 4, x 1 + 2 * x 2 + 4 * x 3 + x 4)

private theorem syndrome_sub (x y : Word 5) : syndrome (x-y) = syndrome x - syndrome y := by
  apply Prod.ext <;> simp [syndrome] <;> ring

private def step (i : Fin 3) : Letter := if i=2 then 6 else digit i.val

private theorem lift_small : ∀ x : Letter, Small x → ∃ i : Fin 3, step i=x := by decide +kernel

private theorem tiny_kernel : ∀ a b c d e : Fin 3,
    let w : Word 5 := ![step a, step b, step c, step d, step e]
    syndrome w = 0 → w = 0 := by decide +kernel

private theorem difference_onto : ∀ u v : Letter, ∃ a b c d e : Fin 3,
    syndrome ![step a, step b, step c, step d, step e] = (u,v) := by decide +kernel

/-- Every pair of syndrome values has representatives near in all five coordinates. -/
theorem syndrome_cross (u v : Letter × Letter) :
    ∃ x y : Word 5, syndrome x=u ∧ syndrome y=v ∧ Near x y := by
  let x : Word 5 := ![u.1, u.2, 0, 0, 0]
  have hx : syndrome x=u := by simp [syndrome,x]
  obtain ⟨a,b,c,d,e,hδ⟩ := difference_onto (u.1-v.1) (u.2-v.2)
  let w : Word 5 := ![step a, step b, step c, step d, step e]
  have hw : syndrome w = u-v := hδ
  refine ⟨x,x-w,hx,?_,?_⟩
  · rw [syndrome_sub,hx,hw,sub_sub_cancel]
  · have s : ∀ z : Fin 3, Small (step z) := by decide +kernel
    intro i
    change Small (x i-(x i-w i))
    rw [sub_sub_cancel]
    fin_cases i <;> exact s _

theorem syndrome_separates (x y : Word 5) (h : Near x y) (same : syndrome x = syndrome y) :
    x=y := by
  obtain ⟨a,ha⟩ := lift_small _ (h 0)
  obtain ⟨b,hb⟩ := lift_small _ (h 1)
  obtain ⟨c,hc⟩ := lift_small _ (h 2)
  obtain ⟨d,hd⟩ := lift_small _ (h 3)
  obtain ⟨e,he⟩ := lift_small _ (h 4)
  have delta : x-y = ![step a, step b, step c, step d, step e] := by
    funext i
    fin_cases i <;> first | exact ha.symm | exact hb.symm | exact hc.symm | exact hd.symm | exact he.symm
  have hz : syndrome (x-y) = 0 := by rw [syndrome_sub,same,sub_self]
  rw [delta] at hz
  exact sub_eq_zero.mp (delta.trans (tiny_kernel _ _ _ _ _ hz))

private abbrev Buckets := Fin ((49^10+30)/31)
private abbrev PrefixLabels := Fin 10 → Letter × Letter
private abbrev Colors := Buckets × Word 3

private noncomputable def groupLabels : PrefixLabels ↪ Buckets × Fin 31 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [PrefixLabels, Buckets, Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    decide))

private noncomputable def outputLabels : Colors ↪ (Fin 7 → Fin 367) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Colors, Buckets, Word, Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    decide))

private def rawBlock (x : Word 53) (b : Fin 10) (i : Fin 5) : Letter :=
  x (Fin.castAdd 3 (finProdFinEquiv (b,i)))

private def rawTail (x : Word 53) (i : Fin 3) : Letter := x (Fin.natAdd 50 i)

private noncomputable def position (x : Word 53) : Buckets × Fin 31 :=
  groupLabels (fun b => syndrome (rawBlock x b))

private noncomputable def color (x : Word 53) : Colors :=
  ((position x).1, rawTail x - tailWord (position x).2)

private theorem color_separates (x y : Word 53) (h : Near x y) (eq : color x = color y) : x=y := by
  have group : (position x).1 = (position y).1 := congrArg (fun c : Colors => c.1) eq
  have centers : rawTail x - tailWord (position x).2 = rawTail y - tailWord (position y).2 :=
    congrArg (fun c : Colors => c.2) eq
  have idx : (position x).2 = (position y).2 := by
    apply tail_separates
    intro i
    have diff := congrFun centers i
    change rawTail x i - tailWord (position x).2 i = rawTail y i - tailWord (position y).2 i at diff
    have move : tailWord (position x).2 i - tailWord (position y).2 i =
        rawTail x i - rawTail y i := by linear_combination -diff
    change Small (tailWord (position x).2 i - tailWord (position y).2 i)
    rw [move]
    exact h _
  have labels := groupLabels.injective (show position x = position y from Prod.ext group idx)
  have tails : rawTail x = rawTail y := by simpa only [idx,sub_left_inj] using centers
  funext k
  refine Fin.addCases (motive:=fun k : Fin 53 => x k=y k)
    (fun j : Fin 50 => ?_) (fun j : Fin 3 => ?_) k
  · obtain ⟨⟨b,i⟩,rfl⟩ := (finProdFinEquiv : Fin 10 × Fin 5 ≃ Fin 50).surjective j
    exact congrFun (syndrome_separates _ _ (fun z => h _) (congrFun labels b)) i
  · exact congrFun tails j

private noncomputable def oneBlock (x : Word 53) (k : Fin 35) : Letter :=
  let p := (finProdFinEquiv : Fin 7 × Fin 5 ≃ Fin 35).symm k
  checkWord (outputLabels (color x) p.1) p.2

theorem one_block_separates (x y : Word 53) (raw : Near x y)
    (checks : Near (oneBlock x) (oneBlock y)) : x=y := by
  apply color_separates x y raw
  apply outputLabels.injective
  funext i
  apply check_separates
  intro j
  simpa [oneBlock] using checks (finProdFinEquiv (i,j))

private noncomputable def encode {t : ℕ} (x : Word (53*t)) (k : Fin (35*t)) : Letter :=
  let p := (finProdFinEquiv : Fin 35 × Fin t ≃ Fin (35*t)).symm k
  oneBlock (fun i => x (finProdFinEquiv (i,p.2))) p.1

/-- The unrestricted encoder at 35t checks, using the upstream cycle adjacency relation. -/
theorem systematic_53_35 (t : ℕ) :
    ∃ F : Word (53*t) → Word (35*t), ∀ x y,
      (∀ i, x i=y i ∨ (SimpleGraph.cycleGraph 7).Adj (x i) (y i)) →
      (∀ j, F x j=F y j ∨ (SimpleGraph.cycleGraph 7).Adj (F x j) (F y j)) → x=y := by
  refine ⟨encode, ?_⟩
  intro x y raw checks
  funext k
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin 53 × Fin t ≃ Fin (53*t)).surjective k
  apply congrFun (f:=fun j : Fin 53 => x (finProdFinEquiv (j,b)))
    (g:=fun j : Fin 53 => y (finProdFinEquiv (j,b))) _ i
  apply one_block_separates
  · exact fun j => (near_cycle _ _).mpr (raw _)
  · intro j
    simpa [encode] using (near_cycle _ _).mpr (checks (finProdFinEquiv (j,b)))

end SevenCycle.Systematic35
#print axioms SevenCycle.Systematic35.check_separates
#print axioms SevenCycle.Systematic35.tail_separates
#print axioms SevenCycle.Systematic35.syndrome_separates
#print axioms SevenCycle.Systematic35.syndrome_cross
#print axioms SevenCycle.Systematic35.one_block_separates
#print axioms SevenCycle.Systematic35.systematic_53_35
