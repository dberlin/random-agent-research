module

public import Thm9_Regime
public import Thm9_Exact

/-!
# Theorem 9: the exact forward cost

Two constructions bracket `exactFwd` from above:

* when `n ≤ q` the protocol of `Thm9_Lower` with singleton blocks is *exact*, because the
  reported majority of a one-word block is the table value itself;
* otherwise the encoder spells out the residual odd set, which costs
  `log₂ ∑_{j ≤ n} binom(M, j)` forward bits.

The matching lower bound is `Theorem9Bounds` applied at `r = exactFwd`, since an exact
protocol has correlation one.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Singleton blocks make the protocol exact -/

theorem tableSign_mul_self (s : Bool) : tableSign s * tableSign s = 1 := by
  cases s <;> norm_num [tableSign]

theorem betaM_injective {b B t q r : ℕ} (hN : 2 ^ b ≤ Nblk b B t q r) :
    Function.Injective (betaM b B t q r) := by
  intro z z' h
  rw [betaM, betaM, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordIdx_lt b z) hN),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (wordIdx_lt b z') hN)] at h
  exact wordIdx_injective b h

theorem Fblk_eq_one {b B t q r : ℕ} (hN : 2 ^ b ≤ Nblk b B t q r) (g : Table b)
    (z : Word b) : Fblk b B t q r g z = 1 := by
  have hinj := betaM_injective hN
  have hfib : blkFiber (betaM b B t q r) (betaM b B t q r z) = {z} := by
    ext w
    simp only [blkFiber, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩
  have hsum : blockSum (betaM b B t q r) g (betaM b B t q r z) = tableSign (g z) := by
    rw [blockSum, hfib, sum_singleton]
  have hmaj : majB (betaM b B t q r) g (betaM b B t q r z) = g z := by
    rw [majB, hsum]
    by_cases hgz : g z = true
    · rw [hgz]; norm_num [tableSign]
    · simp only [Bool.not_eq_true] at hgz
      rw [hgz]; norm_num [tableSign]
  rw [Fblk, hmaj]
  exact tableSign_mul_self _

theorem exact9_enc9_dec9 (b B t q r : ℕ)
    (hch : (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1)) (hk : 1 ≤ kblk b B t q)
    (hN : 2 ^ b ≤ Nblk b B t q r) :
    Exact9 (enc9 b B t q r hch) (dec9 b B t q r hch) := by
  intro g x
  have h := corr9_pointwise b B t q r hch hk g x
  rw [prod_congr rfl (fun i _ => Fblk_eq_one hN g (x i)), prod_const_one] at h
  have hsq : lookupSign g x ^ 2 = 1 := by
    have h1 : |lookupSign g x| = 1 := abs_lookupSign g x
    have h2 := sq_abs (lookupSign g x)
    rw [h1] at h2
    rw [← h2]
    norm_num
  calc tableSign (runProto (bits x) (dec9 b B t q r hch g) (enc9 b B t q r hch x))
      = tableSign (runProto (bits x) (dec9 b B t q r hch g) (enc9 b B t q r hch x))
        * lookupSign g x ^ 2 := by rw [hsq]; ring
    _ = (tableSign (runProto (bits x) (dec9 b B t q r hch g) (enc9 b B t q r hch x))
        * lookupSign g x) * lookupSign g x := by ring
    _ = lookupSign g x := by rw [h]; ring

/-- The exact forward cost when the fine blocks are single words. -/
theorem exactFwd_le_of_fine (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hk : 1 ≤ kblk b B t q) (hN : 2 ^ b ≤ Nblk b B t q r) : exactFwd b B t q ≤ r := by
  have hch := choose_Jcl_le (b := b) (B := B) (t := t) (r := r) hn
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
  refine Nat.sInf_le ⟨skel9 b B t q r, enc9 b B t q r hch, dec9 b B t q r hch,
    ⟨hfwd, hbwd, fun x => enc9_follows b B t q r hch x,
      fun g => dec9_follows b B t q r hch g, fun g => dec9_depth b B t q r hch g⟩, ?_⟩
  exact exact9_enc9_dec9 b B t q r hch hk hN


/-! ### The odd-set protocol, used when the feedback is shorter than the residue -/

theorem abs_fiberCharacter {A : Type*} [Fintype A] (T : Finset A) (g : A → Bool) :
    |fiberCharacter T g| = 1 := by
  rw [fiberCharacter]
  exact abs_prod_tableSign' T g

/-- The number of messages of the odd-set protocol. -/
def oddMsgCard (b B t : ℕ) : ℕ := Fintype.card {T : Finset (Word b) // T.card ≤ n0 b B t}

theorem oddMsgCard_le (b B t : ℕ) :
    oddMsgCard b B t ≤ ∑ j ∈ range (n0 b B t + 1), (2 ^ b).choose j := by
  rw [oddMsgCard, Fintype.card_subtype]
  have hsub : (univ.filter fun T : Finset (Word b) => T.card ≤ n0 b B t)
      ⊆ (range (n0 b B t + 1)).biUnion fun j => powersetCard j (univ : Finset (Word b)) := by
    intro T hT
    rw [mem_filter] at hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have heq : ∑ j ∈ range (n0 b B t + 1), (powersetCard j (univ : Finset (Word b))).card
      = ∑ j ∈ range (n0 b B t + 1), (2 ^ b).choose j := by
    refine sum_congr rfl fun j _ => ?_
    rw [card_powersetCard, card_univ, card_word]
  exact le_trans (card_le_card hsub) (le_trans card_biUnion_le (le_of_eq heq))

theorem one_le_oddMsgCard (b B t : ℕ) : 1 ≤ oddMsgCard b B t := by
  rw [oddMsgCard]
  exact Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩

/-- The exact forward cost of spelling out the residual odd set. -/
theorem exactFwd_le_of_oddMsg (b B t q r : ℕ) (hcard : oddMsgCard b B t ≤ 2 ^ r) :
    exactFwd b B t q ≤ r := by
  have hne : Nonempty {T : Finset (Word b) // T.card ≤ n0 b B t} := ⟨⟨∅, by simp⟩⟩
  have hcard2 : Fintype.card {T : Finset (Word b) // T.card ≤ n0 b B t}
      ≤ Fintype.card (Fin r → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard2
  set inv : (Fin r → Bool) → {T : Finset (Word b) // T.card ≤ n0 b B t} :=
    Function.invFun e with hinvdef
  have hinv : ∀ T, inv (e T) = T := Function.leftInverse_invFun e.injective
  have hcd : ∀ x : Tuple b B, (fiberOdd (highRows B (k0 b t)) x).card ≤ n0 b B t := by
    intro x
    refine le_trans (fiberOdd_card_le _ x) ?_
    rw [highRows_card_eq, n0, k0]
  refine Nat.sInf_le ⟨fwdSkel r,
    fun x => sendBits r (padf (e ⟨fiberOdd (highRows B (k0 b t)) x, hcd x⟩)),
    fun g => recvBits r (fun u => ofProbeTree (lowTree b B t g
      (decide (fiberCharacter ((inv (restrF r u)) : Finset (Word b)) g < 0)))),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [fwdSkel_fwdCost]
  · rw [fwdSkel_bwdCost]; exact Nat.zero_le _
  · intro x; exact sendBits_follows _ _
  · intro g; exact recvBits_follows _ _ fun u => ofProbeTree_follows _
  · intro g
    refine recvBits_depth _ _ fun u => ?_
    rw [ofProbeTree_depth]
    exact lowTree_depth b B t g _
  · intro g x
    rw [recvBits_run, truncTo_padf, ofProbeTree_run]
    have hrest : restrF r (padf (e ⟨fiberOdd (highRows B (k0 b t)) x, hcd x⟩))
        = e ⟨fiberOdd (highRows B (k0 b t)) x, hcd x⟩ := by
      funext i
      simp [restrF, padf, i.2]
    have hcoe : ((⟨fiberOdd (highRows B (k0 b t)) x, hcd x⟩ :
          {T : Finset (Word b) // T.card ≤ n0 b B t}) : Finset (Word b))
        = fiberOdd (highRows B (k0 b t)) x := rfl
    rw [hrest, hinv, hcoe, lowTree_eval,
      tableSign_decide_eq (abs_fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g),
      fiberCharacter_odd]
    have hsplit : lookupSign g x
        = (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
          * ∏ i ∈ highRows B (k0 b t), tableSign (g (x i)) := by
      rw [lookupSign, lowRows, highRows]
      exact (prod_filter_mul_prod_filter_not univ _ _).symm
    rw [hsplit]
    ring


/-! ### Numerical helpers -/

theorem clog_le_logb {x : ℕ} (hx : 1 ≤ x) :
    ((Nat.clog 2 x : ℕ) : ℝ) ≤ 1 + Real.logb 2 x := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hpow : (2 : ℕ) ^ Nat.clog 2 x ≤ 2 * x := by
    rcases Nat.eq_or_lt_of_le hx with h1 | h2
    · rw [← h1]
      simp
    · rcases Nat.eq_zero_or_pos (Nat.clog 2 x) with hc | hc
      · rw [hc]
        simpa using (by omega : 1 ≤ 2 * x)
      · obtain ⟨c, hc'⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨Nat.clog 2 x - 1, by omega⟩
        have h := Nat.pow_pred_clog_lt_self 2 h2
        rw [hc'] at h ⊢
        change 2 ^ c < x at h
        rw [pow_succ]
        omega
  have h2 : ((2 : ℝ)) ^ (Nat.clog 2 x) ≤ 2 * (x : ℝ) := by exact_mod_cast hpow
  have h3 : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 x)) ≤ Real.logb 2 (2 * (x : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  rw [logb2_pow, Real.logb_mul (by norm_num) (by linarith), logb2_self] at h3
  linarith

theorem n_logb_ratio_le {n B : ℕ} (hn : 1 ≤ n) (hnB : n ≤ B) :
    ((n : ℕ) : ℝ) * Real.logb 2 ((B : ℝ) / n) ≤ 2 * (B : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hn.trans hnB
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log ((B : ℝ) / n) ≤ (B : ℝ) / n - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : (n : ℝ) * Real.log ((B : ℝ) / n) ≤ (B : ℝ) - n := by
    have h3 := mul_le_mul_of_nonneg_left h1 hnR.le
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hnR)] at h3
    linarith
  have key : (n : ℝ) * Real.logb 2 ((B : ℝ) / n)
      = ((n : ℝ) * Real.log ((B : ℝ) / n)) / Real.log 2 := by
    rw [Real.logb]; ring
  rw [key, div_le_iff₀ hl2pos]
  linarith [mul_le_mul_of_nonneg_left hl2 hBR.le]

/-- `n X ≤ a Λ + Λ` whenever `X ≤ Λ`: the residue count exceeds `a` by at most one. -/
theorem n0_mul_le {b B t q : ℕ} (hb1 : 1 ≤ b) (ht : t ≤ B * b) {X : ℝ}
    (hX : X ≤ Lam b B q) :
    ((n0 b B t : ℕ) : ℝ) * X ≤ aval b B t * Lam b B q + Lam b B q := by
  have havn : 0 ≤ aval b B t := aval_nonneg hb1 ht
  have hLamnn := Lam_nonneg b B q
  have hnn : (0 : ℝ) ≤ ((n0 b B t : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt 0 X with h | h
  · have h1 : ((n0 b B t : ℕ) : ℝ) * X ≤ (aval b B t + 1) * X :=
      mul_le_mul_of_nonneg_right (n0_le_aval hb1 ht) h
    have h2 : (aval b B t + 1) * X ≤ (aval b B t + 1) * Lam b B q :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    nlinarith [h1, h2]
  · have h1 : ((n0 b B t : ℕ) : ℝ) * X ≤ 0 := by nlinarith
    nlinarith [mul_nonneg havn hLamnn]

/-! ### The odd-set bound -/

theorem exactFwd_le_odd (b B t q : ℕ) (hn : 1 ≤ n0 b B t) (hnM : n0 b B t ≤ 2 ^ b) :
    ((exactFwd b B t q : ℕ) : ℝ)
      ≤ 1 + ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((2 : ℝ) ^ b / n0 b B t)
        + 2 * ((n0 b B t : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < ((n0 b B t : ℕ) : ℝ) := by exact_mod_cast hn
  have hC1 : 1 ≤ oddMsgCard b B t := one_le_oddMsgCard b B t
  have hC1R : (1 : ℝ) ≤ ((oddMsgCard b B t : ℕ) : ℝ) := by exact_mod_cast hC1
  have hle : exactFwd b B t q ≤ Nat.clog 2 (oddMsgCard b B t) :=
    exactFwd_le_of_oddMsg b B t q _ (Nat.le_pow_clog (by norm_num) _)
  have h1 : ((exactFwd b B t q : ℕ) : ℝ) ≤ ((Nat.clog 2 (oddMsgCard b B t) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have h2 := clog_le_logb hC1
  have hsum := sum_choose_le hn hnM
  have h3 : ((oddMsgCard b B t : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ b / ((n0 b B t : ℕ) : ℝ)) ^ (n0 b B t) * Real.exp (n0 b B t) := by
    have hcount := (Nat.cast_le (α := ℝ)).mpr (oddMsgCard_le b B t)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcount.trans hsum
  have h4 : Real.logb 2 ((oddMsgCard b B t : ℕ) : ℝ)
      ≤ ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((2 : ℝ) ^ b / n0 b B t)
        + ((n0 b B t : ℕ) : ℝ) / Real.log 2 := by
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) h3) (le_of_eq ?_)
    rw [Real.logb_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.logb_pow]
    simp only [Real.logb, Real.log_exp]
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : ((n0 b B t : ℕ) : ℝ) / Real.log 2 ≤ 2 * ((n0 b B t : ℕ) : ℝ) := by
    rw [div_le_iff₀ hl2pos]
    nlinarith [hnR, hl2]
  linarith

end

end ReadPrice

end SelectiveLookup
