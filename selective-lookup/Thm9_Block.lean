module

public import Thm9_Rounds

/-!
# Theorem 9: blocks and their majorities

Fix a map `β : Word b → ℕ` whose fibers ("blocks") have at most `h` words. The
decoder can report the majority sign of the table on a block, and the encoder can
then return the product of these majorities over its own addresses. The resulting
correlation is governed by

`Q(β, g) = E_z maj(β z) · tableSign (g z) = (1/M) ∑_v |∑_{β z = v} tableSign (g z)|`,

and `E_g Q ≥ 1 / (3 √h)` by the Khintchine step `E|P| ≥ 3^{-1} ‖P‖₂` applied to each
block. Jensen then gives `E_g Q^n ≥ (3 √h)^{-n}`, which is the correlation of the
construction with `n` residual rows.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b : ℕ}

theorem card_word (b : ℕ) : Fintype.card (Word b) = 2 ^ b := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The block of words with a given value of `β`. -/
def blkFiber (β : Word b → ℕ) (v : ℕ) : Finset (Word b) := univ.filter fun z => β z = v

/-- The signed sum of the table over a block. -/
def blockSum (β : Word b → ℕ) (g : Table b) (v : ℕ) : ℝ :=
  ∑ z ∈ blkFiber β v, tableSign (g z)

/-- The majority bit of the table on a block. -/
def majB (β : Word b → ℕ) (g : Table b) (v : ℕ) : Bool := decide (blockSum β g v < 0)

/-- The mean of `maj · sign` over the words. -/
def Qval (β : Word b → ℕ) (g : Table b) : ℝ :=
  𝔼 z : Word b, tableSign (majB β g (β z)) * tableSign (g z)

theorem Qval_eq (β : Word b → ℕ) (g : Table b) :
    Qval β g = (∑ v ∈ image β univ, |blockSum β g v|) / ((2 : ℝ) ^ b) := by
  have hmaps : ∀ z ∈ (univ : Finset (Word b)), β z ∈ image β univ :=
    fun z _ => mem_image_of_mem β (mem_univ z)
  have hsum : (∑ z : Word b, tableSign (majB β g (β z)) * tableSign (g z))
      = ∑ v ∈ image β univ, |blockSum β g v| := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun z => tableSign (majB β g (β z)) * tableSign (g z))]
    refine sum_congr rfl fun v _ => ?_
    have hfib : (univ.filter fun z => β z = v) = blkFiber β v := rfl
    rw [hfib]
    have : ∀ z ∈ blkFiber β v, tableSign (majB β g (β z)) * tableSign (g z)
        = tableSign (majB β g v) * tableSign (g z) := by
      intro z hz
      have : β z = v := by simpa [blkFiber] using hz
      rw [this]
    rw [sum_congr rfl this, ← Finset.mul_sum, ← blockSum, majB, tableSign_decide_mul]
  rw [Qval, Finset.expect_eq_sum_div_card, card_univ, card_word, hsum]
  push_cast
  rfl

theorem Qval_nonneg (β : Word b → ℕ) (g : Table b) : 0 ≤ Qval β g := by
  rw [Qval_eq]
  positivity

/-- Khintchine on one block. -/
theorem expect_abs_blockSum (β : Word b → ℕ) (v : ℕ) :
    Real.sqrt ((blkFiber β v).card) / 3 ≤ 𝔼 g : Table b, |blockSum β g v| := by
  set I : Finset (Finset (Word b)) := (blkFiber β v).image (fun z => ({z} : Finset (Word b)))
    with hI
  set c : Finset (Word b) → ℝ := fun T => if T ∈ I then 1 else 0 with hc
  have hinj : Function.Injective (fun z : Word b => ({z} : Finset (Word b))) := by
    intro z z' hzz
    simpa using hzz
  have hIcard : I.card = (blkFiber β v).card := card_image_of_injective _ hinj
  have hdeg : ∀ T : Finset (Word b), 1 < T.card → c T = 0 := by
    intro T hT
    rw [hc]
    simp only [ite_eq_right_iff]
    intro hmem
    exfalso
    rw [hI, mem_image] at hmem
    obtain ⟨z, _, rfl⟩ := hmem
    simp at hT
  have hsq : (∑ T : Finset (Word b), c T ^ 2) = ((blkFiber β v).card : ℝ) := by
    have : ∀ T : Finset (Word b), c T ^ 2 = if T ∈ I then (1 : ℝ) else 0 := by
      intro T
      rw [hc]
      by_cases hT : T ∈ I <;> simp [hT]
    rw [sum_congr rfl fun T _ => this T, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      mul_one, hIcard]
  have hpoly : ∀ g : Table b, (∑ T : Finset (Word b), c T * fiberCharacter T g)
      = blockSum β g v := by
    intro g
    rw [hc]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, hI, sum_image (fun z _ z' _ h => hinj h)]
    refine sum_congr rfl fun z _ => ?_
    rw [fiberCharacter, prod_singleton]
  have hk := sqrt_le_expect_abs (A := Word b) (k := 1) c hdeg
  rw [hsq, pow_one] at hk
  have hk2 : Real.sqrt ((blkFiber β v).card)
      ≤ 3 * 𝔼 g : Table b, |blockSum β g v| := by
    refine le_trans hk (le_of_eq ?_)
    congr 1
    congr 1
    · ext g
      simp
    · funext g
      rw [hpoly]
  linarith

/-- The mean of `Q` over tables, when every block has at most `h` words. -/
theorem expect_Qval_ge {β : Word b → ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hcard : ∀ v, (blkFiber β v).card ≤ h) :
    1 / (3 * Real.sqrt h) ≤ 𝔼 g : Table b, Qval β g := by
  have hhR : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hswap : (𝔼 g : Table b, Qval β g)
      = (∑ v ∈ image β univ, 𝔼 g : Table b, |blockSum β g v|) / ((2 : ℝ) ^ b) := by
    rw [expect_congr rfl fun g _ => Qval_eq β g, ← Finset.expect_div, Finset.expect_sum_comm]
  -- the fibers cover the words
  have hcover : ∑ v ∈ image β univ, ((blkFiber β v).card : ℝ) = (2 : ℝ) ^ b := by
    have hmaps : ∀ z ∈ (univ : Finset (Word b)), β z ∈ image β univ :=
      fun z _ => mem_image_of_mem β (mem_univ z)
    have := Finset.card_eq_sum_card_fiberwise hmaps
    have hc2 : (univ : Finset (Word b)).card = ∑ v ∈ image β univ, (blkFiber β v).card := this
    have : ((univ : Finset (Word b)).card : ℝ) = ∑ v ∈ image β univ, ((blkFiber β v).card : ℝ) := by
      rw [hc2]; push_cast; rfl
    rw [← this, card_univ, card_word]
    push_cast
    rfl
  have hterm : ∀ v ∈ image β univ,
      ((blkFiber β v).card : ℝ) / (3 * Real.sqrt h) ≤ 𝔼 g : Table b, |blockSum β g v| := by
    intro v _
    refine le_trans ?_ (expect_abs_blockSum β v)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcle : ((blkFiber β v).card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hcard v
    have hs : Real.sqrt ((blkFiber β v).card) * Real.sqrt ((blkFiber β v).card)
        = ((blkFiber β v).card : ℝ) := Real.mul_self_sqrt (by positivity)
    have hmono : Real.sqrt ((blkFiber β v).card) ≤ Real.sqrt h := Real.sqrt_le_sqrt hcle
    nlinarith [Real.sqrt_nonneg ((blkFiber β v).card : ℝ), Real.sqrt_nonneg (h : ℝ)]
  calc 1 / (3 * Real.sqrt h)
      = ((2 : ℝ) ^ b / (3 * Real.sqrt h)) / ((2 : ℝ) ^ b) := by
        field_simp
    _ = (∑ v ∈ image β univ, ((blkFiber β v).card : ℝ) / (3 * Real.sqrt h)) / ((2 : ℝ) ^ b) := by
        rw [← Finset.sum_div, hcover]
    _ ≤ (∑ v ∈ image β univ, 𝔼 g : Table b, |blockSum β g v|) / ((2 : ℝ) ^ b) := by
        exact div_le_div_of_nonneg_right (sum_le_sum hterm) hMpos.le
    _ = 𝔼 g : Table b, Qval β g := hswap.symm

/-! ### Independence of the rows -/

theorem sum_prod_rows {B : ℕ} (S : Finset (Fin B)) (F : Word b → ℝ) :
    (∑ x : Tuple b B, ∏ i ∈ S, F (x i))
      = (∑ z : Word b, F z) ^ S.card * ((2 : ℝ) ^ b) ^ (B - S.card) := by
  set G : Fin B → Word b → ℝ := fun i z => if i ∈ S then F z else 1 with hG
  have hrw : ∀ x : Tuple b B, (∏ i ∈ S, F (x i)) = ∏ i : Fin B, G i (x i) := by
    intro x
    rw [hG]
    simp only
    rw [Finset.prod_ite_mem, univ_inter]
  rw [sum_congr rfl fun x _ => hrw x]
  have hpi : (∑ x : Tuple b B, ∏ i : Fin B, G i (x i)) = ∏ i : Fin B, ∑ z : Word b, G i z := by
    rw [Finset.prod_univ_sum]
    rw [Fintype.piFinset_univ]
  rw [hpi]
  have hinner : ∀ i : Fin B, (∑ z : Word b, G i z)
      = if i ∈ S then (∑ z : Word b, F z) else (2 : ℝ) ^ b := by
    intro i
    rw [hG]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, card_univ]
  rw [prod_congr rfl fun i _ => hinner i, Finset.prod_ite, prod_const, prod_const]
  congr 1
  · congr 1
    simp
  · congr 1
    have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B)))
      (p := fun i => i ∈ S)
    have hS : (univ.filter fun i : Fin B => i ∈ S).card = S.card := by
      congr 1
      ext i
      simp
    rw [card_univ, Fintype.card_fin, hS] at hadd
    omega

theorem expect_prod_rows {B : ℕ} (S : Finset (Fin B)) (F : Word b → ℝ) :
    (𝔼 x : Tuple b B, ∏ i ∈ S, F (x i)) = (𝔼 z : Word b, F z) ^ S.card := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hScard : S.card ≤ B := by
    have := card_le_univ S
    simpa using this
  have hcardT : Fintype.card (Tuple b B) = (2 ^ b) ^ B := by
    rw [Fintype.card_fun, card_word, Fintype.card_fin]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_univ, card_univ,
    card_word, hcardT, sum_prod_rows]
  have hcast : (((2 ^ b) ^ B : ℕ) : ℝ) = ((2 : ℝ) ^ b) ^ B := by push_cast; ring
  rw [hcast, div_pow]
  have hsplit : ((2 : ℝ) ^ b) ^ B = ((2 : ℝ) ^ b) ^ (B - S.card) * ((2 : ℝ) ^ b) ^ S.card := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  have hne1 : ((2 : ℝ) ^ b) ^ (B - S.card) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ b) ^ S.card ≠ 0 := by positivity
  have hcc : (((2 : ℕ) ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by push_cast; ring
  rw [hcc]
  field_simp

end

end ReadPrice

end SelectiveLookup
