module

public import FirstBit
public import Thm9_ExactCost

/-! Theorem 9: the finite majority bound with the largest nonempty block.
Average over the ordered rows first, with replacement. This gives the power
of `Qval` even when addresses repeat, without conditioning on distinctness. -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b : ℕ}

/-- The largest block among labels that occur on at least one word. -/
def occupiedHeight (β : Word b → ℕ) : ℕ :=
  (univ.image β).sup fun v => (blkFiber β v).card

theorem occupiedHeight_pos (β : Word b → ℕ) : 0 < occupiedHeight β := by
  let z : Word b := fun _ => false
  have hz : z ∈ blkFiber β (β z) := by simp [blkFiber]
  exact lt_of_lt_of_le (card_pos.mpr ⟨z, hz⟩)
    (le_sup (f := fun v => (blkFiber β v).card) (mem_image_of_mem β (mem_univ z)))

/-- The indicator of a block has squared norm equal to its cardinality. -/
theorem expect_abs_blockSum_sharp (β : Word b → ℕ) (v : ℕ) :
    √((blkFiber β v).card : ℝ) / √3 ≤ 𝔼 g : Table b, |blockSum β g v| := by
  let a : Word b → ℝ := fun z => if β z = v then 1 else 0
  have ha : (∑ z, a z ^ 2) = ((blkFiber β v).card : ℝ) := by
    simp [a, ite_pow, blkFiber]
  have hs (g : Table b) : (∑ z, FirstBit.sg (g z) * a z) = blockSum β g v := by
    simp only [a, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rfl
  have hk := FirstBit.khintchine a
  rw [ha, sum_congr rfl (fun g _ => congrArg abs (hs g))] at hk
  rw [expect_eq_sum_div_card, card_univ, le_div_iff₀ (by positivity)]
  convert hk using 1
  ring

/-- The sharp first-moment constant survives summing over all occupied blocks. -/
theorem expect_Qval_sharp (β : Word b → ℕ) :
    1 / √(3 * (occupiedHeight β : ℝ)) ≤ 𝔼 g : Table b, Qval β g := by
  have hp := occupiedHeight_pos β
  have hm : ∀ z ∈ (univ : Finset (Word b)), β z ∈ univ.image β :=
    fun z hz => mem_image_of_mem β hz
  have hcover : (∑ v ∈ univ.image β, ((blkFiber β v).card : ℝ)) = 2 ^ b := by
    have hc : (∑ v ∈ univ.image β, (blkFiber β v).card) = 2 ^ b :=
      (card_eq_sum_card_fiberwise hm).symm.trans ((card_univ).trans (card_word b))
    exact_mod_cast hc
  have hterm (v : ℕ) (hv : v ∈ univ.image β) :
      ((blkFiber β v).card : ℝ) / √(3 * (occupiedHeight β : ℝ)) ≤
        𝔼 g : Table b, |blockSum β g v| := by
    have hc : (blkFiber β v).card ≤ occupiedHeight β :=
      le_sup (f := fun w => (blkFiber β w).card) hv
    have hmono := Real.sqrt_le_sqrt (show ((blkFiber β v).card : ℝ) ≤ occupiedHeight β by
      exact_mod_cast hc)
    refine le_trans ?_ (expect_abs_blockSum_sharp β v)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), div_le_iff₀ (by positivity),
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact (Real.mul_self_sqrt (by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _))
  rw [expect_congr rfl fun g _ => Qval_eq β g, ← Finset.expect_div, expect_sum_comm]
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_le_sum hterm) (by positivity))
  rw [← Finset.sum_div, hcover]
  exact le_of_eq (by field_simp)

/-- Jensen on the row product, including zero rows. -/
theorem expect_Qval_pow_sharp (β : Word b → ℕ) (n : ℕ) :
    (3 * (occupiedHeight β : ℝ)) ^ (-(n : ℝ) / 2) ≤ 𝔼 g : Table b, Qval β g ^ n := by
  have he : (3 * (occupiedHeight β : ℝ)) ^ (-(n : ℝ) / 2) =
      (1 / √(3 * (occupiedHeight β : ℝ))) ^ n := by
    rw [neg_div, Real.rpow_neg (by positivity), one_div, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [he]
  refine le_trans (pow_le_pow_left₀ (by positivity) (expect_Qval_sharp β) n) ?_
  cases n with
  | zero => simp
  | succ n => exact expect_pow_le (Qval β) (Qval_nonneg β) n

/-- The cyclic partition has height at most `ceil(M / (J k))`, written
as `1 + floor((M-1)/(J k))` to include exact divisibility. -/
theorem occupiedHeight_betaM_le (b B t q r : ℕ) :
    occupiedHeight (betaM b B t q r) ≤ (2 ^ b - 1) / Nblk b B t q r + 1 := by
  let N := Nblk b B t q r
  refine Finset.sup_le fun v _ => ?_
  let F := blkFiber (betaM b B t q r) v
  have hi : Set.InjOn (fun z : Word b => wordIdx b z / N) F := by
    intro z hz w hw he
    have hmod (u : Word b) (hu : u ∈ F) : wordIdx b u % N = v := (mem_filter.mp hu).2
    apply wordIdx_injective b
    calc wordIdx b z = N * (wordIdx b z / N) + wordIdx b z % N := (Nat.div_add_mod _ _).symm
      _ = N * (wordIdx b w / N) + wordIdx b w % N := by
        change wordIdx b z / N = wordIdx b w / N at he
        rw [he, hmod z hz, hmod w hw]
      _ = wordIdx b w := Nat.div_add_mod _ _
  have hsub : F.image (fun z => wordIdx b z / N) ⊆ range ((2 ^ b - 1) / N + 1) := by
    intro i hi'
    obtain ⟨z, _, rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_sub_one_of_lt (wordIdx_lt b z))))
  exact (card_image_of_injOn hi).symm.le.trans ((card_le_card hsub).trans (card_range _).le)

/-- The actual three-message protocol, with no loss in the majority constant.
When `J k ≥ M` each occupied block is a singleton and every answer is exact. -/
theorem protocol9_sharp (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hq : n0 b B t ≤ q) :
    let hch := choose_Jcl_le (r := r) hn
    let h := occupiedHeight (betaM b B t q r)
    Legal9 b B t r q (skel9 b B t q r) (enc9 b B t q r hch) (dec9 b B t q r hch) ∧
    h ≤ (2 ^ b - 1) / Nblk b B t q r + 1 ∧
    (3 * (h : ℝ)) ^ (-(n0 b B t : ℝ) / 2) ≤
      corr9 (enc9 b B t q r hch) (dec9 b B t q r hch) ∧
    (2 ^ b ≤ Nblk b B t q r → h = 1 ∧ Exact9 (enc9 b B t q r hch) (dec9 b B t q r hch)) := by
  intro hch h
  have hk : 1 ≤ kblk b B t q := Nat.div_pos hq hn
  have hheight := occupiedHeight_betaM_le b B t q r
  refine ⟨⟨?_, ?_, enc9_follows b B t q r hch, dec9_follows b B t q r hch,
    dec9_depth b B t q r hch⟩, hheight, ?_, ?_⟩
  · rw [skel9, fwdK_fwdCost, bwdK_fwdCost, fwdK_fwdCost, show PubTree.halt.fwdCost = 0 by rfl]
    omega
  · rw [skel9, fwdK_bwdCost, bwdK_bwdCost, fwdK_bwdCost, show PubTree.halt.bwdCost = 0 by rfl]
    have hcost : n0 b B t * kblk b B t q ≤ q := by
      rw [kblk, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    omega
  · rw [corr9_enc9_dec9 b B t q r hch hk]
    exact expect_Qval_pow_sharp _ _
  · intro hN
    have hp : 0 < h := occupiedHeight_pos _
    have hM : 0 < (2 : ℕ) ^ b := by positivity
    rw [Nat.div_eq_of_lt (show 2 ^ b - 1 < Nblk b B t q r by omega)] at hheight
    exact ⟨le_antisymm hheight hp, exact9_enc9_dec9 b B t q r hch hk hN⟩

theorem Cstar9_lower_sharp (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hq : n0 b B t ≤ q) :
    (3 * (occupiedHeight (betaM b B t q r) : ℝ)) ^ (-(n0 b B t : ℝ) / 2) ≤
      Cstar9 b B t r q := by
  obtain ⟨hlegal, _, hcorr, _⟩ := protocol9_sharp b B t q r hr hn hq
  exact hcorr.trans (le_Cstar9 ⟨_, _, _, hlegal, rfl⟩)

#print axioms expect_abs_blockSum_sharp
#print axioms protocol9_sharp
#print axioms Cstar9_lower_sharp

end

end SelectiveLookup.ReadPrice
