module

public import Thm9_Block

/-!
# Theorem 9: the attainment construction with feedback

The words are cut into `Nb = J k` blocks, grouped into `J` classes of `k` blocks each.
The encoder spends its first `r - 1` bits on an `n`-subset of the classes containing
the classes of all its residual addresses; the decoder answers with the `n k ≤ q`
majority signs of the blocks in those classes; the encoder returns, in one bit, the
product of the majorities at its own addresses. Each majority the encoder uses is the
majority of the block of that address, so the correlation is `E_g Q(β, g)^n`, which
`Thm9_Block` bounds below by `(3 √h)^{-n}` with `h` the largest block.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Ranks inside a finite set of naturals -/

/-- The rank of `c` among the elements of `T`. -/
def rankOf (T : Finset ℕ) (c : ℕ) : ℕ := (T.filter fun d => d < c).card

theorem rankOf_lt {T : Finset ℕ} {c : ℕ} (hc : c ∈ T) : rankOf T c < T.card := by
  refine card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨c, hc, ?_⟩)
  simp

theorem rankOf_inj {T : Finset ℕ} {c d : ℕ} (hc : c ∈ T) (hd : d ∈ T)
    (h : rankOf T c = rankOf T d) : c = d := by
  by_contra hne
  have key : ∀ u v : ℕ, u ∈ T → v ∈ T → u < v → rankOf T u < rankOf T v := by
    intro u v hu _ huv
    have hsub : T.filter (fun e => e < u) ⊆ T.filter (fun e => e < v) := by
      intro e he
      simp only [mem_filter] at he ⊢
      exact ⟨he.1, lt_trans he.2 huv⟩
    refine card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨u, ?_, ?_⟩)
    · simp [hu, huv]
    · simp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (Nat.ne_of_lt (key _ _ hc hd hlt))
  · exact absurd h.symm (Nat.ne_of_lt (key _ _ hd hc hlt))

/-- The block index that the feedback slot `idx` refers to, for the class set `T`. -/
def wOf (T : Finset ℕ) (k idx : ℕ) : ℕ :=
  (∑ c ∈ T.filter fun c => rankOf T c = idx / k, c) * k + idx % k

theorem wOf_eq {T : Finset ℕ} {k c m : ℕ} (hc : c ∈ T) (hm : m < k) :
    wOf T k (rankOf T c * k + m) = c * k + m := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hm
  have hdiv : (rankOf T c * k + m) / k = rankOf T c := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hm, Nat.add_zero]
  have hmod : (rankOf T c * k + m) % k = m := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hfil : (T.filter fun d => rankOf T d = (rankOf T c * k + m) / k) = {c} := by
    rw [hdiv]
    ext d
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, hrd⟩
      exact rankOf_inj hd hc hrd
    · rintro rfl
      exact ⟨hc, rfl⟩
  rw [wOf, hfil, hmod, sum_singleton]

/-! ### Rows -/

theorem highRows_card_eq (B k : ℕ) : (highRows B k).card = B - k := by
  have himg : (highRows B k).image (Fin.val) = Ico k B := by
    ext j
    simp only [mem_image, mem_Ico, highRows, mem_filter, mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j, h2⟩, by simpa using h1, rfl⟩
  calc (highRows B k).card = ((highRows B k).image Fin.val).card :=
        (card_image_of_injective _ Fin.val_injective).symm
    _ = (Ico k B).card := by rw [himg]
    _ = B - k := Nat.card_Ico k B

theorem abs_prod_tableSign' {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    |∏ i ∈ s, tableSign (f i)| = 1 := by
  rw [abs_prod]
  simp [abs_tableSign]

/-! ### The design -/

/-- Blocks per class. -/
def kblk (b B t q : ℕ) : ℕ := q / n0 b B t

/-- The refinement factor bought by the forward bits. -/
def Acl (b B t r : ℕ) : ℕ := 2 ^ ((r - 1) / n0 b B t)

/-- The number of classes. -/
def Jcl (b B t r : ℕ) : ℕ :=
  max 1 (max (n0 b B t) (min (2 ^ b) (n0 b B t * Acl b B t r / 3)))

/-- The number of blocks. -/
def Nblk (b B t q r : ℕ) : ℕ := Jcl b B t r * kblk b B t q

/-- An enumeration of the words. -/
def wordIdx (b : ℕ) (z : Word b) : ℕ := ((Fintype.equivFin (Word b)) z : ℕ)

theorem wordIdx_injective (b : ℕ) : Function.Injective (wordIdx b) := by
  intro z z' h
  have : (Fintype.equivFin (Word b)) z = (Fintype.equivFin (Word b)) z' := Fin.val_injective h
  exact (Fintype.equivFin (Word b)).injective this

theorem wordIdx_lt (b : ℕ) (z : Word b) : wordIdx b z < 2 ^ b := by
  have h := ((Fintype.equivFin (Word b)) z).2
  have hc : Fintype.card (Word b) = 2 ^ b := card_word b
  show ((Fintype.equivFin (Word b)) z : ℕ) < 2 ^ b
  omega

/-- The block of a word. -/
def betaM (b B t q r : ℕ) (z : Word b) : ℕ := wordIdx b z % Nblk b B t q r

/-- The class of a word. -/
def clsM (b B t q r : ℕ) (z : Word b) : ℕ := betaM b B t q r z / kblk b B t q

theorem one_le_Jcl (b B t r : ℕ) : 1 ≤ Jcl b B t r := le_max_left _ _

theorem n0_le_Jcl (b B t r : ℕ) : n0 b B t ≤ Jcl b B t r :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem clsM_lt (b B t q r : ℕ) (z : Word b) : clsM b B t q r z < Jcl b B t r := by
  rcases Nat.eq_zero_or_pos (kblk b B t q) with hk | hk
  · rw [clsM, hk]
    simp only [Nat.div_zero]
    exact one_le_Jcl b B t r
  · have hN : 0 < Nblk b B t q r := by
      rw [Nblk]
      exact Nat.mul_pos (one_le_Jcl b B t r) hk
    have hb : betaM b B t q r z < Nblk b B t q r := Nat.mod_lt _ hN
    rw [clsM]
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm]
    exact hb

/-- The blocks are small. -/
theorem blkFiber_card_le (b B t q r : ℕ) (v : ℕ) :
    (blkFiber (betaM b B t q r) v).card ≤ 2 ^ b / Nblk b B t q r + 1 := by
  set N := Nblk b B t q r with hN
  set F := blkFiber (betaM b B t q r) v with hF
  have hinj : Set.InjOn (fun z : Word b => wordIdx b z / N) F := by
    intro z hz z' hz' hzz
    have h1 : wordIdx b z % N = v := by
      have : z ∈ F := hz
      rw [hF, blkFiber, mem_filter] at this
      exact this.2
    have h2 : wordIdx b z' % N = v := by
      have : z' ∈ F := hz'
      rw [hF, blkFiber, mem_filter] at this
      exact this.2
    have hzz' : wordIdx b z / N = wordIdx b z' / N := hzz
    refine wordIdx_injective b ?_
    calc wordIdx b z = N * (wordIdx b z / N) + wordIdx b z % N := (Nat.div_add_mod _ _).symm
      _ = N * (wordIdx b z' / N) + wordIdx b z' % N := by rw [hzz', h1, h2]
      _ = wordIdx b z' := Nat.div_add_mod _ _
  have hmaps : F.image (fun z : Word b => wordIdx b z / N) ⊆ range (2 ^ b / N + 1) := by
    intro j hj
    rw [mem_image] at hj
    obtain ⟨z, _, rfl⟩ := hj
    rw [mem_range]
    have : wordIdx b z / N ≤ 2 ^ b / N := Nat.div_le_div_right (le_of_lt (wordIdx_lt b z))
    omega
  calc F.card = (F.image (fun z : Word b => wordIdx b z / N)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (2 ^ b / N + 1)).card := card_le_card hmaps
    _ = 2 ^ b / N + 1 := card_range _

/-- The largest block. -/
def hblk (b B t q r : ℕ) : ℕ := 2 ^ b / Nblk b B t q r + 1

/-! ### The message -/

/-- The classes occupied by the residual addresses. -/
def occS (b B t q r : ℕ) (x : Tuple b B) : Finset ℕ :=
  (highRows B (k0 b t)).image fun i => clsM b B t q r (x i)

theorem occS_card (b B t q r : ℕ) (x : Tuple b B) : (occS b B t q r x).card ≤ n0 b B t := by
  calc (occS b B t q r x).card ≤ (highRows B (k0 b t)).card := card_image_le
    _ = n0 b B t := by rw [highRows_card_eq, k0, n0]

theorem occS_subset (b B t q r : ℕ) (x : Tuple b B) :
    occS b B t q r x ⊆ range (Jcl b B t r) := by
  intro c hc
  rw [occS, mem_image] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact mem_range.mpr (clsM_lt b B t q r (x i))

theorem padS_exists (b B t q r : ℕ) (x : Tuple b B) :
    ∃ T : Finset ℕ, occS b B t q r x ⊆ T ∧ T ⊆ range (Jcl b B t r) ∧ T.card = n0 b B t :=
  Finset.exists_subsuperset_card_eq (occS_subset b B t q r x) (occS_card b B t q r x)
    (by rw [card_range]; exact n0_le_Jcl b B t r)

/-- The class set the encoder sends. -/
def padS (b B t q r : ℕ) (x : Tuple b B) : Finset ℕ :=
  Classical.choose (padS_exists b B t q r x)

theorem padS_spec (b B t q r : ℕ) (x : Tuple b B) :
    occS b B t q r x ⊆ padS b B t q r x ∧ padS b B t q r x ⊆ range (Jcl b B t r) ∧
      (padS b B t q r x).card = n0 b B t :=
  Classical.choose_spec (padS_exists b B t q r x)

/-- The messages: the `n`-subsets of the classes. -/
def MsgS (b B t r : ℕ) : Finset (Finset ℕ) :=
  powersetCard (n0 b B t) (range (Jcl b B t r))

theorem padS_mem (b B t q r : ℕ) (x : Tuple b B) : padS b B t q r x ∈ MsgS b B t r := by
  rw [MsgS, mem_powersetCard]
  exact ⟨(padS_spec b B t q r x).2.1, (padS_spec b B t q r x).2.2⟩

instance msgSNonempty (b B t r : ℕ) : Nonempty {T : Finset ℕ // T ∈ MsgS b B t r} :=
  ⟨⟨padS b B t 0 r (fun _ _ => false), padS_mem b B t 0 r _⟩⟩

theorem MsgS_card (b B t r : ℕ) : (MsgS b B t r).card = (Jcl b B t r).choose (n0 b B t) := by
  rw [MsgS, card_powersetCard, card_range]

/-- An injection of the messages into the forward bits. -/
def msgEmb (b B t r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1)) :
    {T : Finset ℕ // T ∈ MsgS b B t r} ↪ (Fin (r - 1) → Bool) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, MsgS_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hch)).some

/-- The class set the decoder reads off the forward bits. -/
def decS (b B t r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (u : ℕ → Bool) : Finset ℕ :=
  (Function.invFun (msgEmb b B t r hch) (restrF (r - 1) u) : {T // T ∈ MsgS b B t r}).1

theorem decS_padS (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (x : Tuple b B) :
    decS b B t r hch (padf (msgEmb b B t r hch ⟨padS b B t q r x, padS_mem b B t q r x⟩))
      = padS b B t q r x := by
  have hr : restrF (r - 1) (padf (msgEmb b B t r hch ⟨padS b B t q r x, padS_mem b B t q r x⟩))
      = msgEmb b B t r hch ⟨padS b B t q r x, padS_mem b B t q r x⟩ := by
    funext i
    simp [restrF, padf, i.2]
  rw [decS, hr, Function.leftInverse_invFun (msgEmb b B t r hch).injective]

/-! ### The protocol -/

/-- The feedback slot of a word. -/
def posOf (b B t q r : ℕ) (T : Finset ℕ) (z : Word b) : ℕ :=
  rankOf T (clsM b B t q r z) * kblk b B t q + betaM b B t q r z % kblk b B t q

/-- The decoder's answer: the majorities of the blocks in the selected classes. -/
def respB (b B t q r : ℕ) (g : Table b) (T : Finset ℕ) : ℕ → Bool :=
  fun idx => majB (betaM b B t q r) g (wOf T (kblk b B t q) idx)

/-- The encoder's final bit. -/
def finalB (b B t q r : ℕ) (T : Finset ℕ) (x : Tuple b B) (v : ℕ → Bool) : Bool :=
  decide ((∏ i ∈ highRows B (k0 b t), tableSign (v (posOf b B t q r T (x i)))) < 0)

/-- The decoder's probe phase. -/
def lowTree (b B t : ℕ) (g : Table b) (c : Bool) : ProbeTree (Pos b B) :=
  listTree (fun w => xor c
      (decide ((∏ i ∈ lowRows B (k0 b t), tableSign (g (fun j => w (i, j)))) < 0)))
    (lowList b B (k0 b t)) (fun _ => false)

theorem lowTree_depth (b B t : ℕ) (g : Table b) (c : Bool) :
    (lowTree b B t g c).depth ≤ t := by
  rw [lowTree, listTree_depth, lowList_length]
  calc (lowRows B (k0 b t)).card * b ≤ k0 b t * b :=
        Nat.mul_le_mul_right _ (lowRows_card_le _ _)
    _ ≤ t := by rw [k0]; exact Nat.div_mul_le_self t b

theorem lowTree_eval (b B t : ℕ) (g : Table b) (c : Bool) (x : Tuple b B) :
    tableSign ((lowTree b B t g c).eval (bits x))
      = tableSign c * ∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)) := by
  have hw : ∀ p ∈ lowList b B (k0 b t),
      (fun q => if q ∈ lowList b B (k0 b t) then bits x q else false) p = bits x p := by
    intro p hp
    simp [hp]
  rw [lowTree, listTree_eval, tableSign_xor, prod_lowRows_eq g x _ hw,
    tableSign_decide_eq (abs_prod_tableSign _ g x)]

/-- The protocol skeleton. -/
def skel9 (b B t q r : ℕ) : PubTree :=
  fwdK (r - 1) (bwdK (n0 b B t * kblk b B t q) (fwdK 1 PubTree.halt))

/-- The encoder. -/
def enc9 (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (x : Tuple b B) : EncProc :=
  encSend (r - 1) (padf (msgEmb b B t r hch ⟨padS b B t q r x, padS_mem b B t q r x⟩))
    (encRecv (n0 b B t * kblk b B t q) fun v =>
      encSend 1 (fun _ => finalB b B t q r (padS b B t q r x) x v) EncProc.halt)

/-- The decoder. -/
def dec9 (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (g : Table b) : DecProc (Pos b B) :=
  decRecv (r - 1) fun u =>
    decSend (n0 b B t * kblk b B t q) (respB b B t q r g (decS b B t r hch u))
      (decRecv 1 fun c => ofProbeTree (lowTree b B t g (c 0)))

theorem enc9_follows (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (x : Tuple b B) : EncFollows (skel9 b B t q r) (enc9 b B t q r hch x) := by
  rw [skel9, enc9]
  refine encSend_follows ?_ _ _
  refine encRecv_follows _ _ fun v => ?_
  exact encSend_follows EncFollows.halt _ _

theorem dec9_follows (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (g : Table b) : DecFollows (skel9 b B t q r) (dec9 b B t q r hch g) := by
  rw [skel9, dec9]
  refine decRecv_follows _ _ fun u => ?_
  refine decSend_follows ?_ _ _
  exact decRecv_follows _ _ fun c => ofProbeTree_follows _

theorem dec9_depth (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (g : Table b) : (dec9 b B t q r hch g).probeDepth ≤ t := by
  rw [dec9]
  refine decRecv_depth _ _ fun u => ?_
  rw [decSend_depth]
  refine decRecv_depth _ _ fun c => ?_
  rw [ofProbeTree_depth]
  exact lowTree_depth b B t g (c 0)

theorem run9 (b B t q r : ℕ) (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1))
    (g : Table b) (x : Tuple b B) :
    runProto (bits x) (dec9 b B t q r hch g) (enc9 b B t q r hch x)
      = (lowTree b B t g (finalB b B t q r (padS b B t q r x) x
          (truncTo (n0 b B t * kblk b B t q)
            (respB b B t q r g (padS b B t q r x))))).eval (bits x) := by
  rw [dec9, enc9, run_decRecv_encSend, truncTo_padf, decS_padS, run_decSend_encRecv,
    run_decRecv_encSend, ofProbeTree_run]
  congr 2

/-! ### The correlation -/

theorem truncTo_apply {n : ℕ} {u : ℕ → Bool} {j : ℕ} (h : j < n) : truncTo n u j = u j := by
  simp [truncTo, h]

/-- The per-word factor of the correlation. -/
def Fblk (b B t q r : ℕ) (g : Table b) (z : Word b) : ℝ :=
  tableSign (majB (betaM b B t q r) g (betaM b B t q r z)) * tableSign (g z)

theorem Qval_eq_Fblk (b B t q r : ℕ) (g : Table b) :
    Qval (betaM b B t q r) g = 𝔼 z : Word b, Fblk b B t q r g z := rfl

theorem posOf_lt {b B t q r : ℕ} (hk : 1 ≤ kblk b B t q) {T : Finset ℕ}
    (hcard : T.card = n0 b B t) {z : Word b} (hz : clsM b B t q r z ∈ T) :
    posOf b B t q r T z < n0 b B t * kblk b B t q := by
  have h1 : rankOf T (clsM b B t q r z) + 1 ≤ n0 b B t := by
    have := rankOf_lt hz
    omega
  have h2 : betaM b B t q r z % kblk b B t q < kblk b B t q := Nat.mod_lt _ hk
  calc posOf b B t q r T z
      < rankOf T (clsM b B t q r z) * kblk b B t q + kblk b B t q := by
        rw [posOf]; omega
    _ = (rankOf T (clsM b B t q r z) + 1) * kblk b B t q := by ring
    _ ≤ n0 b B t * kblk b B t q := Nat.mul_le_mul_right _ h1

theorem respB_at {b B t q r : ℕ} (hk : 1 ≤ kblk b B t q) (g : Table b) {T : Finset ℕ}
    {z : Word b} (hz : clsM b B t q r z ∈ T) :
    respB b B t q r g T (posOf b B t q r T z)
      = majB (betaM b B t q r) g (betaM b B t q r z) := by
  have h2 : betaM b B t q r z % kblk b B t q < kblk b B t q := Nat.mod_lt _ hk
  have hw := wOf_eq (T := T) (k := kblk b B t q) (c := clsM b B t q r z)
    (m := betaM b B t q r z % kblk b B t q) hz h2
  rw [respB, posOf, hw, clsM, Nat.div_add_mod']

theorem corr9_pointwise (b B t q r : ℕ)
    (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1)) (hk : 1 ≤ kblk b B t q)
    (g : Table b) (x : Tuple b B) :
    tableSign (runProto (bits x) (dec9 b B t q r hch g) (enc9 b B t q r hch x))
        * lookupSign g x
      = ∏ i ∈ highRows B (k0 b t), Fblk b B t q r g (x i) := by
  have hbit : ∀ i ∈ highRows B (k0 b t),
      tableSign (truncTo (n0 b B t * kblk b B t q) (respB b B t q r g (padS b B t q r x))
          (posOf b B t q r (padS b B t q r x) (x i)))
        = tableSign (majB (betaM b B t q r) g (betaM b B t q r (x i))) := by
    intro i hi
    have hmem : clsM b B t q r (x i) ∈ padS b B t q r x :=
      (padS_spec b B t q r x).1 (mem_image_of_mem _ hi)
    have hlt := posOf_lt hk (padS_spec b B t q r x).2.2 hmem
    rw [truncTo_apply hlt, respB_at hk g hmem]
  have hfin : tableSign (finalB b B t q r (padS b B t q r x) x
        (truncTo (n0 b B t * kblk b B t q) (respB b B t q r g (padS b B t q r x))))
      = ∏ i ∈ highRows B (k0 b t), tableSign (truncTo (n0 b B t * kblk b B t q)
          (respB b B t q r g (padS b B t q r x)) (posOf b B t q r (padS b B t q r x) (x i))) := by
    rw [finalB]
    exact tableSign_decide_eq (abs_prod_tableSign' _ _)
  have hsplit : lookupSign g x
      = (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
        * ∏ i ∈ highRows B (k0 b t), tableSign (g (x i)) := by
    rw [lookupSign, lowRows, highRows]
    exact (prod_filter_mul_prod_filter_not univ _ _).symm
  have habs := abs_prod_tableSign (lowRows B (k0 b t)) g x
  have hsq : (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i))) ^ 2 = 1 := by
    have h := sq_abs (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
    rw [habs] at h
    rw [← h]
    norm_num
  have hprod : (∏ i ∈ highRows B (k0 b t), Fblk b B t q r g (x i))
      = (∏ i ∈ highRows B (k0 b t),
            tableSign (majB (betaM b B t q r) g (betaM b B t q r (x i))))
        * ∏ i ∈ highRows B (k0 b t), tableSign (g (x i)) := by
    rw [← prod_mul_distrib]
    rfl
  have key : ∀ A C L : ℝ, L ^ 2 = 1 → A * L * (L * C) = A * C := by
    intro A C L h
    calc A * L * (L * C) = A * C * L ^ 2 := by ring
      _ = A * C := by rw [h]; ring
  rw [run9, lowTree_eval, hfin, hsplit, prod_congr rfl hbit, hprod]
  exact key _ _ _ hsq

theorem corr9_enc9_dec9 (b B t q r : ℕ)
    (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1)) (hk : 1 ≤ kblk b B t q) :
    corr9 (enc9 b B t q r hch) (dec9 b B t q r hch)
      = 𝔼 g : Table b, Qval (betaM b B t q r) g ^ n0 b B t := by
  have hx : ∀ g : Table b,
      (𝔼 x : Tuple b B, tableSign (runProto (bits x) (dec9 b B t q r hch g)
          (enc9 b B t q r hch x)) * lookupSign g x)
        = Qval (betaM b B t q r) g ^ n0 b B t := by
    intro g
    rw [expect_congr rfl fun x _ => corr9_pointwise b B t q r hch hk g x,
      expect_prod_rows (highRows B (k0 b t)) (Fblk b B t q r g), highRows_card_eq,
      Qval_eq_Fblk, k0, n0]
  rw [corr9, expect_congr rfl fun g _ => hx g]
  exact abs_of_nonneg (expect_nonneg fun g _ => pow_nonneg (Qval_nonneg _ g) _)

/-- The attainment bound with feedback. -/
theorem Cstar9_lower (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hk : 1 ≤ kblk b B t q)
    (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1)) :
    (1 / (3 * Real.sqrt (hblk b B t q r))) ^ n0 b B t ≤ Cstar9 b B t r q := by
  have hq1 : n0 b B t * kblk b B t q ≤ q := by
    rw [kblk, Nat.mul_comm]
    exact Nat.div_mul_le_self q (n0 b B t)
  have hh0 : (PubTree.halt).fwdCost = 0 := rfl
  have hh0' : (PubTree.halt).bwdCost = 0 := rfl
  have hfwd : (skel9 b B t q r).fwdCost ≤ r := by
    rw [skel9, fwdK_fwdCost, bwdK_fwdCost, fwdK_fwdCost, hh0]
    omega
  have hbwd : (skel9 b B t q r).bwdCost ≤ q := by
    rw [skel9, fwdK_bwdCost, bwdK_bwdCost, fwdK_bwdCost, hh0']
    omega
  have hmem : corr9 (enc9 b B t q r hch) (dec9 b B t q r hch) ∈ achievable9 b B t r q :=
    ⟨skel9 b B t q r, enc9 b B t q r hch, dec9 b B t q r hch,
      ⟨hfwd, hbwd, fun x => enc9_follows b B t q r hch x, fun g => dec9_follows b B t q r hch g,
        fun g => dec9_depth b B t q r hch g⟩, rfl⟩
  refine le_trans ?_ (le_Cstar9 hmem)
  rw [corr9_enc9_dec9 b B t q r hch hk]
  have hh1 : 1 ≤ hblk b B t q r := by
    rw [hblk]
    exact Nat.le_add_left 1 _
  have hQ : 1 / (3 * Real.sqrt (hblk b B t q r)) ≤ 𝔼 g : Table b, Qval (betaM b B t q r) g :=
    expect_Qval_ge hh1 (fun v => blkFiber_card_le b B t q r v)
  have hbase : (0 : ℝ) ≤ 1 / (3 * Real.sqrt (hblk b B t q r)) := by positivity
  have hJ : (𝔼 g : Table b, Qval (betaM b B t q r) g) ^ n0 b B t
      ≤ 𝔼 g : Table b, Qval (betaM b B t q r) g ^ n0 b B t := by
    obtain ⟨m, hm⟩ : ∃ m, n0 b B t = m + 1 := ⟨n0 b B t - 1, by omega⟩
    rw [hm]
    exact expect_pow_le (fun g => Qval (betaM b B t q r) g) (fun g => Qval_nonneg _ g) m
  exact le_trans (pow_le_pow_left₀ hbase hQ _) hJ

end

end ReadPrice

end SelectiveLookup
