import Mathlib
import PaperForm

/-!
# Remark (d): the effective range for `m = 6`

For `n = 2 ^ e` and the parameter `b = ⌈√(2 log₂ n)⌉ = bPaper n` of Theorem 2:

* `Hyp d e b` is the conjunction of the three hypotheses of Theorem 15 (`wires_lower`) for
  `m = 6`;
* `Exceeds d e b` says that the bound `n² / (K(6,d) P(b)²)` exceeds `n`, i.e.
  `n · K(6,d) · P(b)² < n²`.

`remark_d_one`, `remark_d_two`, `remark_d_three` give, for `d = 1, 2, 3` and every `e ≥ 1`, the
exact set of exponents `e` for which each holds.  For `d = 1`: the hypotheses hold exactly for
`e ≥ 56`, and the bound exceeds `n` exactly for `e = 98` and `e ≥ 103` (not for `99 ≤ e ≤ 102`).
The exponents up to `200` are checked by evaluation; beyond, `hyp_large` and `exceeds_large`
give a proof.
-/

namespace DepthThree

/-- The three hypotheses of Theorem 15 for `m = 6`, `n = 2 ^ e`. -/
def Hyp (d e b : ℕ) : Prop :=
  (2 ^ e) ^ 2 ≤ (2 ^ b) ^ b ∧ Pslots b * (Qlen d * (2 * Azero d b)) ≤ 2 ^ e ∧
    4 * Nat.clog 2 6 ≤ (2 ^ e) ^ 2

instance (d e b : ℕ) : Decidable (Hyp d e b) := by unfold Hyp; infer_instance

/-- The bound `n² / (K(6,d) P(b)²)` exceeds `n = 2 ^ e`. -/
def Exceeds (d e b : ℕ) : Prop := 2 ^ e * (Kconst 6 d * Pslots b ^ 2) < (2 ^ e) ^ 2

instance (d e b : ℕ) : Decidable (Exceeds d e b) := by unfold Exceeds; infer_instance

/-- `b = ⌈√(2e)⌉` for `n = 2 ^ e`: `(b - 1)² < 2e ≤ b²`. -/
theorem bPaper_spec (e : ℕ) (he : 1 ≤ e) :
    1 ≤ bPaper (2 ^ e) ∧ (bPaper (2 ^ e) - 1) ^ 2 < 2 * e ∧ 2 * e ≤ bPaper (2 ^ e) ^ 2 := by
  have hn : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hb1 := bPaper_pos hn
  have hL : Real.logb 2 ((2 ^ e : ℕ) : ℝ) = e := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hbe : bPaper (2 ^ e) = ⌈Real.sqrt (2 * e)⌉₊ := by unfold bPaper; rw [hL]
  rw [hbe] at hb1 ⊢
  have hup : Real.sqrt (2 * e) ≤ (⌈Real.sqrt (2 * e)⌉₊ : ℝ) := Nat.le_ceil _
  have hlo : (⌈Real.sqrt (2 * e)⌉₊ : ℝ) < Real.sqrt (2 * e) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  generalize ⌈Real.sqrt (2 * e)⌉₊ = b at *
  refine ⟨hb1, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : ((b - 1 : ℕ) : ℝ) < Real.sqrt (2 * e) := by
      rw [Nat.cast_sub hb1]; push_cast; linarith
    have := (Real.lt_sqrt h0).1 hc
    exact_mod_cast this
  · have h0 : (0 : ℝ) ≤ 2 * e := by positivity
    have h2 : (2 * e : ℝ) ≤ (b : ℝ) ^ 2 := by
      have hs := Real.sq_sqrt h0
      nlinarith [Real.sqrt_nonneg (2 * (e : ℝ))]
    exact_mod_cast h2

theorem Pslots_sq_le_pow (b : ℕ) : Pslots b ^ 2 ≤ 2 ^ (8 * b + 8) := by
  have h := Nat.pow_le_pow_left (Pslots_le b) 2
  rwa [← pow_mul, show (4 * b + 4) * 2 = 8 * b + 8 by ring] at h

/-- Beyond `b ≥ 17` the hypotheses of Theorem 15 hold for `d ≤ 3`. -/
theorem hyp_large (d e b : ℕ) (hd : d ≤ 3) (h1 : (b - 1) ^ 2 < 2 * e) (h2 : 2 * e ≤ b ^ 2)
    (hb : 17 ≤ b) : Hyp d e b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have hc : 16 ≤ c := by omega
  have he : 6 * (c + 1) + 3 * d + 10 ≤ e := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · exact (big_le d (c + 1)).trans (Nat.pow_le_pow_right (by norm_num) he)
  · have h3 : Nat.clog 2 6 = 3 := by decide
    rw [h3]
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith

theorem Kconst_lt (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) : Kconst 6 d < 2 ^ 21 := by
  obtain ⟨h1, h3⟩ := hd
  interval_cases d <;> decide

/-- Beyond `b ≥ 21` the bound exceeds `n` for `1 ≤ d ≤ 3`. -/
theorem exceeds_large (d e b : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) (h1 : (b - 1) ^ 2 < 2 * e)
    (hb : 21 ≤ b) : Exceeds d e b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have hc : 20 ≤ c := by omega
  have he : 8 * (c + 1) + 8 + 21 ≤ e := by nlinarith
  have hK := Kconst_lt d hd
  have hP := Pslots_sq_le_pow (c + 1)
  have hlt : Kconst 6 d * Pslots (c + 1) ^ 2 < 2 ^ e :=
    calc Kconst 6 d * Pslots (c + 1) ^ 2 < 2 ^ 21 * 2 ^ (8 * (c + 1) + 8) := by
          have h0 : 0 < 2 ^ (8 * (c + 1) + 8) := Nat.two_pow_pos _
          calc Kconst 6 d * Pslots (c + 1) ^ 2 ≤ Kconst 6 d * 2 ^ (8 * (c + 1) + 8) :=
                Nat.mul_le_mul_left _ hP
            _ < 2 ^ 21 * 2 ^ (8 * (c + 1) + 8) := Nat.mul_lt_mul_of_pos_right hK h0
      _ = 2 ^ (8 * (c + 1) + 8 + 21) := by rw [← pow_add, Nat.add_comm 21]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  unfold Exceeds
  have e2 : (2 ^ e) ^ 2 = 2 ^ e * 2 ^ e := sq _
  rw [e2]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos e)

/-- Reduction of the statement for all `e ≥ 1` to a finite check for `e < 129`. -/
theorem hyp_iff_of_check (d : ℕ) (hd : d ≤ 3) (S : ℕ → Prop) (hS : ∀ e, 129 ≤ e → S e)
    (hF : ∀ e < 129, ∀ b < 18, 1 ≤ e → (b - 1) ^ 2 < 2 * e → 2 * e ≤ b ^ 2 → (Hyp d e b ↔ S e))
    (e : ℕ) (he : 1 ≤ e) : Hyp d e (bPaper (2 ^ e)) ↔ S e := by
  obtain ⟨hb1, h1, h2⟩ := bPaper_spec e he
  by_cases hE : e < 129
  · refine hF e hE _ ?_ he h1 h2
    by_contra hb
    have : 16 ≤ bPaper (2 ^ e) - 1 := by omega
    have : 256 ≤ (bPaper (2 ^ e) - 1) ^ 2 := by nlinarith
    omega
  · have hb : 17 ≤ bPaper (2 ^ e) := by
      by_contra hb
      have : bPaper (2 ^ e) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact iff_of_true (hyp_large d e _ hd h1 h2 hb) (hS e (by omega))

/-- Reduction of the statement for all `e ≥ 1` to a finite check for `e < 201`. -/
theorem exceeds_iff_of_check (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) (S : ℕ → Prop)
    (hS : ∀ e, 201 ≤ e → S e)
    (hF : ∀ e < 201, ∀ b < 22, 1 ≤ e → (b - 1) ^ 2 < 2 * e → 2 * e ≤ b ^ 2 →
      (Exceeds d e b ↔ S e))
    (e : ℕ) (he : 1 ≤ e) : Exceeds d e (bPaper (2 ^ e)) ↔ S e := by
  obtain ⟨hb1, h1, h2⟩ := bPaper_spec e he
  by_cases hE : e < 201
  · refine hF e hE _ ?_ he h1 h2
    by_contra hb
    have : 21 ≤ bPaper (2 ^ e) - 1 := by omega
    have : 441 ≤ (bPaper (2 ^ e) - 1) ^ 2 := by nlinarith
    omega
  · have hb : 21 ≤ bPaper (2 ^ e) := by
      by_contra hb
      have : bPaper (2 ^ e) ^ 2 ≤ 20 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact iff_of_true (exceeds_large d e _ hd h1 hb) (hS e (by omega))

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_hyp_one : ∀ e < 129, ∀ b < 18, 1 ≤ e → (b - 1) ^ 2 < 2 * e → 2 * e ≤ b ^ 2 →
    (Hyp 1 e b ↔ 56 ≤ e) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_hyp_two : ∀ e < 129, ∀ b < 18, 1 ≤ e → (b - 1) ^ 2 < 2 * e → 2 * e ≤ b ^ 2 →
    (Hyp 2 e b ↔ (e = 60 ∨ 64 ≤ e)) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_hyp_three : ∀ e < 129, ∀ b < 18, 1 ≤ e → (b - 1) ^ 2 < 2 * e → 2 * e ≤ b ^ 2 →
    (Hyp 3 e b ↔ 67 ≤ e) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_exceeds_one : ∀ e < 201, ∀ b < 22, 1 ≤ e → (b - 1) ^ 2 < 2 * e →
    2 * e ≤ b ^ 2 → (Exceeds 1 e b ↔ (e = 98 ∨ 103 ≤ e)) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_exceeds_two : ∀ e < 201, ∀ b < 22, 1 ≤ e → (b - 1) ^ 2 < 2 * e →
    2 * e ≤ b ^ 2 → (Exceeds 2 e b ↔ ((108 ≤ e ∧ e ≤ 112) ∨ 114 ≤ e)) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem check_exceeds_three : ∀ e < 201, ∀ b < 22, 1 ≤ e → (b - 1) ^ 2 < 2 * e →
    2 * e ≤ b ^ 2 → (Exceeds 3 e b ↔ (e = 112 ∨ 118 ≤ e)) := by decide +kernel

/-- **Remark (d), `m = 6`, `d = 1`.**  With `n = 2 ^ e` and `b = ⌈√(2 log₂ n)⌉`, the hypotheses
of Theorem 15 hold exactly for `e ≥ 56`, and `n² / (2404 P(b)²) > n` holds exactly for `e = 98`
and for `e ≥ 103`. -/
theorem remark_d_one (e : ℕ) (he : 1 ≤ e) :
    (Hyp 1 e (bPaper (2 ^ e)) ↔ 56 ≤ e) ∧
      (Exceeds 1 e (bPaper (2 ^ e)) ↔ (e = 98 ∨ 103 ≤ e)) :=
  ⟨hyp_iff_of_check 1 (by norm_num) _ (fun e he => by omega) check_hyp_one e he,
    exceeds_iff_of_check 1 (by norm_num) _ (fun e he => by omega) check_exceeds_one e he⟩

/-- **Remark (d), `m = 6`, `d = 2`.**  The hypotheses hold exactly for `e = 60` and `e ≥ 64`;
the bound exceeds `n` exactly for `108 ≤ e ≤ 112` and `e ≥ 114`. -/
theorem remark_d_two (e : ℕ) (he : 1 ≤ e) :
    (Hyp 2 e (bPaper (2 ^ e)) ↔ (e = 60 ∨ 64 ≤ e)) ∧
      (Exceeds 2 e (bPaper (2 ^ e)) ↔ ((108 ≤ e ∧ e ≤ 112) ∨ 114 ≤ e)) :=
  ⟨hyp_iff_of_check 2 (by norm_num) _ (fun e he => by omega) check_hyp_two e he,
    exceeds_iff_of_check 2 (by norm_num) _ (fun e he => by omega) check_exceeds_two e he⟩

/-- **Remark (d), `m = 6`, `d = 3`.**  The hypotheses hold exactly for `e ≥ 67`; the bound
exceeds `n` exactly for `e = 112` and `e ≥ 118`. -/
theorem remark_d_three (e : ℕ) (he : 1 ≤ e) :
    (Hyp 3 e (bPaper (2 ^ e)) ↔ 67 ≤ e) ∧
      (Exceeds 3 e (bPaper (2 ^ e)) ↔ (e = 112 ∨ 118 ≤ e)) :=
  ⟨hyp_iff_of_check 3 (by norm_num) _ (fun e he => by omega) check_hyp_three e he,
    exceeds_iff_of_check 3 (by norm_num) _ (fun e he => by omega) check_exceeds_three e he⟩

theorem Kconst_six_two : Kconst 6 2 = 81316 := by decide
theorem Kconst_six_three : Kconst 6 3 = 1523844 := by decide

end DepthThree

#print axioms DepthThree.remark_d_one
#print axioms DepthThree.remark_d_two
#print axioms DepthThree.remark_d_three
