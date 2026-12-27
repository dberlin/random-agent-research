module

public import Thm9_Sharp

/-! Theorem 9 with an arbitrary number of classes. Deal the words cyclically
into classes, then cyclically into blocks within each class. Unused feedback
slots are padding, not extra blocks. -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice.Rounding

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B t q r J k : ℕ}

def block (J k : ℕ) (z : Word b) : ℕ :=
  wordIdx b z % J * k + (wordIdx b z / J) % k

theorem block_quot (J : ℕ) (hk : 1 ≤ k) (z : Word b) :
    block J k z / k = wordIdx b z % J := by
  rw [block, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), Nat.add_zero]

theorem block_inj {z w : Word b} (hk : 1 ≤ k) (h : block J k z = block J k w)
    (he : wordIdx b z / (J * k) = wordIdx b w / (J * k)) : z = w := by
  have hc := congrArg (· / k) h
  simp only [block_quot J hk] at hc
  rw [block, block, hc] at h
  have hm := Nat.add_left_cancel h
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
  have hd : wordIdx b z / J = wordIdx b w / J := by
    calc _ = k * (wordIdx b z / J / k) + wordIdx b z / J % k := (Nat.div_add_mod _ _).symm
      _ = k * (wordIdx b w / J / k) + wordIdx b w / J % k := by rw [he, hm]
      _ = _ := Nat.div_add_mod _ _
  apply wordIdx_injective b
  calc _ = J * (wordIdx b z / J) + wordIdx b z % J := (Nat.div_add_mod _ _).symm
    _ = J * (wordIdx b w / J) + wordIdx b w % J := by rw [hd, hc]
    _ = _ := Nat.div_add_mod _ _

/-- At each fixed block label, the complete rounds of dealing distinguish words. -/
theorem height_le (b : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) :
    occupiedHeight (block (b := b) J k) ≤ ⌈(2 : ℝ) ^ b / ((J : ℝ) * k)⌉₊ := by
  let H := ⌈(2 : ℝ) ^ b / ((J : ℝ) * k)⌉₊
  have hcap : 2 ^ b ≤ H * (J * k) := by
    have h : (2 : ℝ) ^ b ≤ (H : ℝ) * ((J : ℝ) * k) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    exact_mod_cast h
  refine Finset.sup_le fun v _ => ?_
  let F := blkFiber (block (b := b) J k) v
  let f := fun z : Word b => wordIdx b z / (J * k)
  have hi : Set.InjOn f F := by
    intro z hz w hw he
    exact block_inj hk ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
  have hm : F.image f ⊆ range H := by
    intro i hi'
    obtain ⟨z, _, rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact (wordIdx_lt b z).trans_le hcap))
  exact (card_image_of_injOn hi).symm.le.trans ((card_le_card hm).trans (card_range _).le)

/-- The design inputs contain only arithmetic conditions. -/
structure Design (b B t q r J : ℕ) : Prop where
  hr : 1 ≤ r
  hn : 1 ≤ n0 b B t
  hq : n0 b B t ≤ q
  hJ : n0 b B t ≤ J
  hbits : J.choose (n0 b B t) ≤ 2 ^ (r - 1)

namespace Design

variable (D : Design b B t q r J)

include D in
theorem kpos : 1 ≤ kblk b B t q := Nat.div_pos D.hq D.hn

def used (t J : ℕ) (x : Tuple b B) : Finset ℕ :=
  (highRows B (k0 b t)).image fun i => wordIdx b (x i) % J

abbrev Message (b B t J : ℕ) := {T : Finset ℕ // T ∈ powersetCard (n0 b B t) (range J)}

include D in
theorem covering (x : Tuple b B) : ∃ T : Message b B t J, used t J x ⊆ T.val := by
  have hs : used t J x ⊆ range J := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact mem_range.mpr (Nat.mod_lt _ (D.hn.trans D.hJ))
  have hc : (used t J x).card ≤ n0 b B t := by
    refine card_image_le.trans ?_
    rw [highRows_card_eq, n0, k0]
  obtain ⟨T, hu, ht, he⟩ := exists_subsuperset_card_eq hs hc (by rw [card_range]; exact D.hJ)
  exact ⟨⟨T, mem_powersetCard.mpr ⟨ht, he⟩⟩, hu⟩

def sendSet (x : Tuple b B) : Message b B t J := (D.covering x).choose

def coding : Message b B t J ↪ (Fin (r - 1) → Bool) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, card_powersetCard, card_range, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    exact D.hbits)).some

def readSet (u : ℕ → Bool) : Message b B t J :=
  letI : Nonempty (Message b B t J) := ⟨D.sendSet (fun _ _ => false)⟩
  Function.invFun D.coding (restrF (r - 1) u)

theorem read_code (T : Message b B t J) : D.readSet (padf (D.coding T)) = T := by
  have hu : restrF (r - 1) (padf (D.coding T)) = D.coding T := by
    funext i
    simp [restrF, padf, i.2]
  let _ : Nonempty (Message b B t J) := ⟨T⟩
  unfold readSet
  rw [hu]
  exact Function.leftInverse_invFun D.coding.injective T

def slot (J k : ℕ) (T : Finset ℕ) (z : Word b) : ℕ :=
  rankOf T (wordIdx b z % J) * k + (wordIdx b z / J) % k

def feedback (J k : ℕ) (g : Table b) (T : Finset ℕ) (i : ℕ) : Bool :=
  majB (block J k) g (wOf T k i)

def lastBit (x : Tuple b B) (v : ℕ → Bool) : Bool :=
  decide ((∏ i ∈ highRows B (k0 b t), tableSign (v (slot J (kblk b B t q) (D.sendSet x) (x i)))) < 0)

def encoder (x : Tuple b B) : EncProc :=
  encSend (r - 1) (padf (D.coding (D.sendSet x)))
    (encRecv (n0 b B t * kblk b B t q) fun v => encSend 1 (fun _ => D.lastBit x v) EncProc.halt)

def decoder (g : Table b) : DecProc (Pos b B) :=
  decRecv (r - 1) fun u =>
    decSend (n0 b B t * kblk b B t q) (feedback J (kblk b B t q) g (D.readSet u))
      (decRecv 1 fun c => ofProbeTree (lowTree b B t g (c 0)))

theorem legal : Legal9 b B t r q (skel9 b B t q r) D.encoder D.decoder := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [skel9, fwdK_fwdCost, bwdK_fwdCost, fwdK_fwdCost, show PubTree.halt.fwdCost = 0 by rfl]
    have := D.hr
    omega
  · rw [skel9, fwdK_bwdCost, bwdK_bwdCost, fwdK_bwdCost, show PubTree.halt.bwdCost = 0 by rfl]
    have hcost : n0 b B t * kblk b B t q ≤ q := by
      rw [kblk, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    omega
  · intro x
    rw [skel9, encoder]
    refine encSend_follows ?_ _ _
    exact encRecv_follows _ _ fun _ => encSend_follows EncFollows.halt _ _
  · intro g
    rw [skel9, decoder]
    refine decRecv_follows _ _ fun _ => ?_
    refine decSend_follows ?_ _ _
    exact decRecv_follows _ _ fun _ => ofProbeTree_follows _
  · intro g
    rw [decoder]
    refine decRecv_depth _ _ fun _ => ?_
    rw [decSend_depth]
    refine decRecv_depth _ _ fun c => ?_
    rw [ofProbeTree_depth]
    exact lowTree_depth b B t g (c 0)

theorem feedback_at (x : Tuple b B) (g : Table b) (i : Fin B) (hi : i ∈ highRows B (k0 b t)) :
    truncTo (n0 b B t * kblk b B t q) (feedback J (kblk b B t q) g (D.sendSet x))
      (slot J (kblk b B t q) (D.sendSet x) (x i)) =
      majB (block J (kblk b B t q)) g (block J (kblk b B t q) (x i)) := by
  have hmem : wordIdx b (x i) % J ∈ (D.sendSet x).val :=
    (D.covering x).choose_spec (mem_image_of_mem _ hi)
  have hrank := rankOf_lt hmem
  rw [(mem_powersetCard.mp (D.sendSet x).property).2] at hrank
  have hm := Nat.mod_lt (wordIdx b (x i) / J) D.kpos
  have hslot : slot J (kblk b B t q) (D.sendSet x) (x i) < n0 b B t * kblk b B t q := by
    have he := Nat.mul_le_mul_right (kblk b B t q) hrank
    rw [Nat.succ_mul] at he
    unfold slot
    omega
  rw [truncTo_apply hslot, feedback, slot, wOf_eq hmem hm, block]

theorem pointwise (g : Table b) (x : Tuple b B) :
    tableSign (runProto (bits x) (D.decoder g) (D.encoder x)) * lookupSign g x =
      ∏ i ∈ highRows B (k0 b t),
        (tableSign (majB (block J (kblk b B t q)) g (block J (kblk b B t q) (x i))) *
        tableSign (g (x i))) := by
  have hsplit : lookupSign g x = (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i))) *
      ∏ i ∈ highRows B (k0 b t), tableSign (g (x i)) := by
    rw [lookupSign, lowRows, highRows]
    exact (prod_filter_mul_prod_filter_not univ _ _).symm
  have hsq := sq_abs (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
  rw [abs_prod_tableSign, one_pow] at hsq
  rw [decoder, encoder, run_decRecv_encSend, truncTo_padf, read_code, run_decSend_encRecv,
    run_decRecv_encSend, ofProbeTree_run]
  have htr (c : Bool) : truncTo 1 (fun _ => c) 0 = c := truncTo_apply (by decide)
  rw [htr, lowTree_eval, lastBit, tableSign_decide_eq (abs_prod_tableSign' _ _), hsplit,
    prod_congr rfl (fun i hi => congrArg tableSign (D.feedback_at x g i hi)), prod_mul_distrib,
    mul_assoc, ← mul_assoc (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i))), ← sq, ← hsq, one_mul]

theorem correlation :
    (3 * (occupiedHeight (block (b := b) J (kblk b B t q)) : ℝ)) ^ (-(n0 b B t : ℝ) / 2) ≤
      corr9 D.encoder D.decoder := by
  let β := block (b := b) J (kblk b B t q)
  have hx (g : Table b) : (𝔼 x : Tuple b B,
      tableSign (runProto (bits x) (D.decoder g) (D.encoder x)) * lookupSign g x) =
      Qval β g ^ n0 b B t := by
    rw [expect_congr rfl fun x _ => D.pointwise g x,
      expect_prod_rows (highRows B (k0 b t)) (fun z => tableSign (majB β g (β z)) * tableSign (g z)),
      highRows_card_eq, k0, n0, Qval]
  rw [corr9, expect_congr rfl fun g _ => hx g]
  exact (expect_Qval_pow_sharp β _).trans (le_abs_self _)

theorem exact_of_fine (hN : 2 ^ b ≤ J * kblk b B t q) : Exact9 D.encoder D.decoder := by
  let β := block (b := b) J (kblk b B t q)
  have hinj : Function.Injective β := by
    intro z w h
    exact block_inj D.kpos h (by rw [Nat.div_eq_of_lt ((wordIdx_lt b z).trans_le hN),
      Nat.div_eq_of_lt ((wordIdx_lt b w).trans_le hN)])
  intro g x
  have hf (z : Word b) : tableSign (majB β g (β z)) * tableSign (g z) = 1 := by
    have hs : blkFiber β (β z) = {z} := by ext w; simp [blkFiber, hinj.eq_iff]
    rw [majB, blockSum, hs, sum_singleton, tableSign_decide_mul, abs_tableSign]
  have hh := D.pointwise g x
  rw [prod_congr rfl (fun i _ => hf (x i)), prod_const_one] at hh
  have hs := sq_abs (lookupSign g x)
  rw [abs_lookupSign, one_pow, sq] at hs
  exact mul_right_cancel₀ (show lookupSign g x ≠ 0 from
    abs_pos.mp (by rw [abs_lookupSign]; norm_num)) (hh.trans hs)

end Design

end

end SelectiveLookup.ReadPrice.Rounding
