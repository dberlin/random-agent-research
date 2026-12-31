module

public import SaturationScale

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter

abbrev Encoder (B : ℕ) (D : Type) := (Fin (columns B) → Table (CodeBit (vertices B))) → Table D

def fibreBits (B : ℕ) :=
  B * columns B - ((6*digits B+28)*columns B + B*shore B)

theorem rearrange {B : ℕ} (hb : 0 < B) (small : 6*digits B+29 ≤ B) :
    B*(columns B + shore B) + (6*digits B+28)*columns B + fibreBits B = B*(2*columns B) := by
  have bound : (6*digits B+28)*columns B + B*shore B ≤ B*columns B := by
    have paid := Nat.mul_le_mul_right (columns B) small
    have := (scales hb).2.1
    rw [Nat.add_mul] at paid ⊢
    omega
  have eq := Nat.sub_add_cancel bound
  unfold fibreBits
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm B 2,Nat.mul_assoc]
  omega

/-- Exact finite contrapositive. No maximum fibre or integer logarithm
    has to be supplied; a fibre above the full integral threshold exists. -/
theorem half_forces {B : ℕ} (hb : 2 ≤ B) (small : 6*digits B+29 ≤ B)
    {D : Type} [Fintype D] (v : Naming B) (enc : Encoder B D)
    (arity : Fintype.card D + 1 ≤ columns B)
    (half : Fintype.card (Instance B) ≤
      #{x : Instance B | Fits {enc (orderedColumns v x)} (columns B + shore B)} * 2) :
    ∃ t : Table D, 2^(fibreBits B) < #{x : Instance B | enc (orderedColumns v x) = t} := by
  have pos : 0 < B := by omega
  by_contra! no
  have upper := (recovery pos (block_lower pos) (digits_cap B) (columns B + shore B)
    (fibreBits B) v enc arity (rearrange pos small).le no).2
  let k := #{x : Instance B | Fits {enc (orderedColumns v x)} (columns B + shore B)}
  change k * 2^(columns B) ≤ Fintype.card (Instance B) at upper
  change Fintype.card (Instance B) ≤ k * 2 at half
  have nonempty : 0 < Fintype.card (Instance B) := by
    rw [population]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have exp : 1 < columns B := lt_of_lt_of_le
    (show 1 < 2^B by have : B < 2^B := Nat.lt_two_pow_self; omega) (scales pos).1
  have strict : 2 < 2^(columns B) := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by decide : 1 < 2) exp
  exact (Nat.mul_lt_mul_of_pos_left strict (show 0 < k by omega)).not_ge (upper.trans half)

theorem fibre_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in atTop, (1-ε)*columns B*logarithm B ≤ (fibreBits B:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,negligible 32 hε] with B hb small
  have logs := log_bounds hb
  have widths : (1-ε)*logarithm B + (6*digits B+29 : ℝ) ≤ B := by
    norm_num at small
    linarith [logs.2,mul_le_mul_of_nonneg_left logs.1 hε.le,Nat.cast_nonneg (α := ℝ) (digits B)]
  have loss := (scales hb).2.1
  have sub : B * columns B ≤ fibreBits B + ((6*digits B+28)*columns B + B*shore B) := by
    unfold fibreBits; omega
  have sub' := (Nat.cast_le (α := ℝ)).mpr sub
  have loss' := (Nat.cast_le (α := ℝ)).mpr loss
  push_cast at sub' loss'
  linarith only [sub',loss',mul_le_mul_of_nonneg_right widths (Nat.cast_nonneg (α := ℝ) (columns B))]

/-- Theorem 9, growing-family saturation of the recovery loss. The cutoff
    is chosen *before* the scalar arity, the encoding, and the numbering.
    Reaching half the family at m+c forces a fibre larger than
    2^((1-ε) m log₂ m), for every fixed ε>0. -/
theorem half_saturation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in atTop, ∀ {D : Type} [Fintype D], ∀ (v : Naming B) (enc : Encoder B D),
      Fintype.card D + 1 ≤ columns B →
      Fintype.card (Instance B) ≤
        #{x : Instance B | Fits {enc (orderedColumns v x)} (columns B + shore B)} * 2 →
      ∃ t : Table D, (2:ℝ)^((1-ε)*columns B*logarithm B) <
        (#{x : Instance B | enc (orderedColumns v x) = t} : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,negligible 32 zero_lt_one,fibre_rate hε] with B hb sm rate
  have small : 32*(digits B+1) ≤ B := by norm_num at sm; exact_mod_cast sm
  intro D inst v enc arity half
  obtain ⟨t,lt⟩ := half_forces hb (by omega) v enc arity half
  refine ⟨t,(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) rate).trans_lt ?_⟩
  rw [Real.rpow_natCast]
  exact_mod_cast lt

end Multi.OrderedFamily.Saturation
