module

public import SaturationFibre

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter

theorem log_window {B : ℕ} (hb : 2 ≤ B) :
    (B:ℝ) ≤ logarithm B ∧ logarithm B ≤ B + 29*Real.logb 2 B ∧
    (6*digits B+28 : ℝ) ≤ 112 * Real.logb 2 (logarithm B) := by
  have pos : 0 < B := by omega
  have one : (1:ℝ) ≤ Real.logb 2 B := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    exact_mod_cast hb
  have cl : Nat.clog 2 B ≤ Nat.log 2 B + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
  have f : (Nat.log 2 B:ℝ) ≤ Real.logb 2 B := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  have dd : (digits B:ℝ) ≤ 10+2*((Nat.log 2 B:ℝ)+1) := by
    exact_mod_cast (show digits B ≤ 10+2*(Nat.log 2 B+1) by have := digits_bound B; omega)
  obtain ⟨lower,upper⟩ := log_bounds pos
  have rise := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) lower
  exact ⟨lower,by linarith,by linarith⟩

def threshold (B : ℕ) :=
  ⌊2*(columns B:ℝ) - 224 * columns B * Real.logb 2 (logarithm B) / logarithm B⌋₊

private theorem thin {B : ℕ} (hb : 2 ≤ B) (sm : 6*digits B+28 ≤ B) :
    B*threshold B + (6*digits B+28)*columns B + 0 ≤ B*(2*columns B) := by
  have pos : 0 < B := by omega
  have width := log_window hb
  have lp : 0 < logarithm B := lt_of_lt_of_le (by positivity) width.1
  have lim : logarithm B ≤ 2*B := (log_bounds pos).2.trans (by
    exact_mod_cast (show B+2*digits B+1 ≤ 2*B by omega))
  let L := 224 * columns B * Real.logb 2 (logarithm B) / logarithm B
  have fee : (6*digits B+28 : ℝ)*columns B ≤ B*L := by
    unfold L
    rw [← mul_div_assoc,le_div_iff₀ lp]
    calc
      _ ≤ (6*digits B+28 : ℝ)*columns B*(2*B) := mul_le_mul_of_nonneg_left lim (by positivity)
      _ ≤ (112*Real.logb 2 (logarithm B))*columns B*(2*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right width.2.2 (by positivity)) (by positivity)
      _ = _ := by ring
  by_cases h : 0 ≤ 2*(columns B:ℝ)-L
  · have floor : (threshold B:ℝ) ≤ 2*(columns B:ℝ)-L := Nat.floor_le h
    have result : (B:ℝ)*threshold B+(6*digits B+28 : ℝ)*columns B+0 ≤ B*(2*(columns B:ℝ)) := by
      linarith only [fee,mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg (α := ℝ) B)]
    exact_mod_cast result
  · have zero : threshold B = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
    rw [zero,Nat.mul_zero,zero_add,add_zero]
    exact (Nat.mul_le_mul_right _ sm).trans (Nat.mul_le_mul_left _ (by omega))

private theorem singleton_bound {A Z : Type} [Fintype A] [DecidableEq Z] (f : A → Z)
    (inj : Function.Injective f) (t : Z) : #{x | f x = t} ≤ 2^0 := by
  rw [pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  exact inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

private theorem decoded_count {B s : ℕ} (pos : 0 < B)
    (slot : B*s+(6*digits B+28)*columns B+0 ≤ B*(2*columns B))
    {D : Type} [Fintype D] (v : Naming B) (enc : Encoder B D)
    (dec : Table D → Fin (columns B) → Table (CodeBit (vertices B)))
    (arity : Fintype.card D + 1 ≤ columns B)
    (correct : ∀ x : Instance B, dec (enc (orderedColumns v x)) = orderedColumns v x) :
    #{x : Instance B | Fits {enc (orderedColumns v x)} s} * 2^(columns B) ≤
      Fintype.card (Instance B) := by
  have inj : Function.Injective (fun x : Instance B => enc (orderedColumns v x)) := by
    intro x y e
    exact faithful v ((correct x).symm.trans ((congrArg dec e).trans (correct y)))
  have fibres (t : Table D) : #{x : Instance B | enc (orderedColumns v x) = t} ≤ 2^0 :=
    singleton_bound (fun x => enc (orderedColumns v x)) inj t
  exact (recovery pos (block_lower pos) (digits_cap B) s 0 v enc arity slot fibres).2
/-- Uniform across all lossless encodings, including ones given only by
    a decoder correct on this family. The coefficient 224 is absolute. -/
theorem lossless_tail : ∀ᶠ B in atTop, ∀ {D : Type} [Fintype D],
    ∀ (v : Naming B) (enc : Encoder B D)
      (dec : Table D → Fin (columns B) → Table (CodeBit (vertices B))),
    Fintype.card D + 1 ≤ columns B →
    (∀ x : Instance B, dec (enc (orderedColumns v x)) = orderedColumns v x) →
    #{x : Instance B | Fits {enc (orderedColumns v x)} (threshold B)} * 2^(columns B) ≤
      Fintype.card (Instance B) := by
  filter_upwards [eventually_ge_atTop 2,negligible 32 zero_lt_one] with B hb sm
  have small : 32*(digits B+1) ≤ B := by norm_num at sm; exact_mod_cast sm
  have pos : 0 < B := by omega
  have slot := thin hb (by omega)
  intro D inst v enc dec arity correct
  exact decoded_count pos slot v enc dec arity correct

/-- Supplying r bits of external recovery information still forces the
    same leading logarithmic loss whenever half reach the joint budget. -/
theorem side_information {ε : ℝ} (hε : 0 < ε) : ∀ᶠ B in atTop, ∀ {D : Type} [Fintype D],
    ∀ (v : Naming B) (enc : Encoder B D) (r : ℕ) (side : Instance B → Fin r → Bool),
      Fintype.card D + 1 ≤ columns B →
      Function.Injective (fun x => (enc (orderedColumns v x),side x)) →
      Fintype.card (Instance B) ≤
        #{x : Instance B | Fits {enc (orderedColumns v x)} (columns B + shore B)} * 2 →
      (1-ε)*columns B*logarithm B < (r:ℝ) := by
  filter_upwards [half_saturation hε] with B sat
  intro D inst v enc r side arity inj half
  obtain ⟨t,low⟩ := sat v enc arity half
  have cap : #{x : Instance B | enc (orderedColumns v x) = t} ≤ 2^r := by
    rw [← show Fintype.card (Fin r → Bool) = 2^r by simp,← card_univ]
    exact card_le_card_of_injOn side (fun _ _ => mem_univ _) (fun _ h _ k eq =>
      inj (Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) eq))
  by_contra! bad
  have bound := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) bad
  rw [Real.rpow_natCast] at bound
  exact (bound.trans_lt low).not_ge (by exact_mod_cast cap)

end Multi.OrderedFamily.Saturation
