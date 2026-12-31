module

public import LadderAbsolute

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Classical Finset Filter Multi.ParityEdges Multi.QueryTail Multi.TwistedLadder
open Multi.DepthLadder
open Multi.LadderConsequences (encodeScalarOutput)

variable {ι : Type*} {l : Filter ι} {n b p u v : ι → ℕ} {C : ℕ} {ε c : ℝ}

/-- All dependence on the arity constant C goes into the starting size,
    not the lower-bound constant. The rounded budget eventually exceeds C. -/
private theorem absorb (hn : Tendsto n l atTop) (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * (n i:ℝ) ≤ b i)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ (n i:ℝ)^(1-ε)) :
    ∀ᶠ i in l, C ≤ cutoff (fractionConstant 2) (b i) (p i) (n i) := by
  have pos := fractionConstant_pos 2
  have cp : (0:ℝ) < C := Nat.cast_pos.mpr (by omega)
  have saved := pay_log_pow hn hε (div_pos (mul_pos pos hc) cp) 1
  filter_upwards [hn.eventually_ge_atTop 2,linear,queries,saved] with i ni bi pi hi
  rw [pow_one] at hi
  have np : 0 < (n i:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.logb 2 (n i) := zero_lt_one.trans_le (log_one ni)
  have pp : 0 < (p i:ℝ) := Nat.cast_pos.mpr pi.1
  apply Nat.le_floor
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ C*((n i:ℝ)^(1-ε)*(fractionConstant 2*c/C*(n i:ℝ)^ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul pi.2 hi hL.le (by positivity)) cp.le
    _ = fractionConstant 2*(c*(n i:ℝ)) := by
      rw [← mul_assoc ((n i:ℝ)^(1-ε)),mul_comm _ (fractionConstant 2*c/C),mul_assoc,
        ← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bi pos.le

/-- The absolute c of the single-output consequence in Theorem 12.
    In particular it does not depend on the constants in u,v=O(log n),
    the linear lower bound on b, or the exponent saving on p. -/
theorem universal_fraction (P : ι → Params) (hn : Tendsto (fun i => (P i).n) l atTop)
    (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ ((P i).n:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ (v i:ℝ) ≤ C * Real.logb 2 (P i).n)
    (out : ∀ i, Cube (P i).b → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (trees : ∀ᶠ i in l, ∃ (hu : 1 ≤ u i) (ts : List (QueryTree (P i).b (p i))), ∀ x,
      ts.map (fun q => evalTree q x) = encodeScalarOutput hu (v i) (out i x))
    (correct : ∀ᶠ i in l, ∀ x, Fits {(out i x).1} (decode i (out i x).2) ↔ parity x = false) :
    ∀ᶠ i in l, 1/2 ≤ prob false (expensive (out i) (decode i)
      (cutoff (1/1536) (P i).b (p i) (P i).n)) := by
  have cp : (0:ℝ) < C := Nat.cast_pos.mpr (by omega)
  have saved := pay_log_pow hn (by norm_num : (0:ℝ) < 1) (one_div_pos.mpr cp) 1
  have bounded : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b ∧ (P i).b ≤ 2*(P i).n := by
    filter_upwards [linear] with i h
    exact ⟨h,by have := (P i).n_eq; omega⟩
  have dummy : ∀ᶠ i in l, ((0:ℕ):ℝ) ≤ (2:ℕ)*Real.logb 2 (P i).n ∧
      ((0:ℕ):ℝ) ≤ (2:ℕ)*Real.logb 2 (P i).n := by
    filter_upwards [hn.eventually_ge_atTop 2] with i h
    constructor <;> norm_num <;> linarith [log_one h]
  have plan := adaptive_schedule (u := fun _ => 0) (v := fun _ => 0) hn hε hc
    (le_refl 2) bounded queries dummy
  rw [show (1:ℝ)/1536 = fractionConstant 2 by norm_num [fractionConstant]]
  filter_upwards [hn.eventually_ge_atTop 2,plan,absorb hn hε hc hC linear queries,saved,
    width,trees,queries,correct] with i high band large save size read query exactOn
  obtain ⟨pb,ht,_,_,bt,st,pay⟩ := band
  obtain ⟨hu,ts,spec⟩ := read
  let L := Real.logb 2 (P i).n
  let t := ⌈(2:ℕ)*L⌉₊
  let s := cutoff (fractionConstant 2) (P i).b (p i) (P i).n
  have lp : 1 ≤ L := log_one high
  have ll : L ≤ t := le_trans (by push_cast; linarith : L ≤ (2:ℕ)*L) (Nat.le_ceil _)
  have paid (j : ℕ) (le : (j:ℝ) ≤ C*L) : j ≤ t*(s+1) := by
    have hs : C ≤ s+1 := Nat.le_succ_of_le large
    have gain := mul_le_mul (Nat.cast_le.mpr hs : (C:ℝ) ≤ ((s+1:ℕ):ℝ)) ll
      (zero_le_one.trans lp) (Nat.cast_nonneg _)
    exact_mod_cast (le.trans (gain.trans_eq (mul_comm _ _)))
  have un : u i ≤ (P i).n := by
    rw [pow_one,Real.rpow_one,one_div,inv_mul_eq_div,le_div_iff₀ cp] at save
    exact Nat.cast_le.mp (size.1.trans ((mul_comm _ _).le.trans save))
  have sb : s < (P i).b := by
    have hp := query.1
    have ht' : 2 ≤ t := ht
    have h : 1 ≤ 256*p i*t := Nat.mul_pos (Nat.mul_pos (by decide) hp) (by omega)
    exact (Nat.le_mul_of_pos_left (s+1) h).trans pay
  have top : 2*(P i).n ≤ 2^t :=
    (width_rounding (le_refl 2) high (le_refl (2*(P i).n))
      (u := 0) (v := 0) (by change _ ≤ (2:ℕ)*L; push_cast; linarith)
      (by change _ ≤ (2:ℕ)*L; push_cast; linarith)).2.2.2.1
  exact absolute_band query.1 pb hu _ _ ts spec exactOn ht bt
    (le_trans (by have := (P i).n_eq; omega : u i+s ≤ 2*(P i).n) top)
    (paid _ size.1) (paid _ size.2) pay

end Multi.LadderRounding
