module

public import RecoverCostWalkCost

@[expose] public section

/-!
# Cost of the instrumented fitting search: explicit bounds

`cwalkPhase_cost` and `cfitSearch_cost'` give explicit bounds in terms of the pool size `M`,
the prime `q`, the dimension `ℓ`, the numbers of observations and unknowns, the entry size
and a uniform operand size `G`.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

variable {m t : ℕ}

/-- Explicit bound for the walk phase. -/
abbrev phaseB (q ℓ t m M P e G : ℕ) : ℕ :=
  M + (4 * G + 5) ^ 2 + (M + 2) * (2 * (4 * G + 5) ^ 2) + 2 * (4 * G + 5) ^ 2 +
    2 * (4 * G + 5) ^ 2 + (P + 1) * ((2 * P + 2) * (6 * (4 * G + 5) ^ 2)) +
    (M + 1) * (2 * (4 * G + 5) ^ 2) + enumB q ℓ t m M e G

/-- The parameters of the walk phase on a pool of size `M`. -/
abbrev phaseP (t M : ℕ) : ℕ := 16 * t ^ 2 * Nat.clog 2 (M + 1)
abbrev phaseQ (t M : ℕ) : ℕ := primeSearch (phaseP t M)
abbrev phaseL (t M : ℕ) : ℕ := Nat.clog (phaseQ t M) M

lemma phaseQ_two_le (t M : ℕ) : 2 ≤ phaseQ t M := primeSearch_two_le _

lemma phaseQ_le (t M : ℕ) : phaseQ t M ≤ 2 * phaseP t M + 2 := by
  rcases Nat.eq_zero_or_pos (phaseP t M) with h | h
  · have : phaseQ t M = 2 := by
      simp only [phaseQ, h, primeSearch]
      decide
    omega
  · have := (primeSearch_spec h).2.2
    simp only [phaseQ]; omega

lemma phaseP_le (t M : ℕ) : phaseP t M ≤ 16 * t ^ 2 * (M + 1) :=
  Nat.mul_le_mul_left _ (clog_le_self (by norm_num) _)

lemma phaseL_le (t M : ℕ) : phaseL t M ≤ M := clog_le_self (by have := phaseQ_two_le t M; omega) M

lemma phaseQ_pow_le (t M : ℕ) (hM : 1 ≤ M) : phaseQ t M ^ phaseL t M ≤ phaseQ t M * M := by
  have hq := phaseQ_two_le t M
  rcases Nat.lt_or_ge 1 M with h | h
  · have := Nat.pow_pred_clog_lt_self (phaseQ t M) h
    rw [Nat.pred_eq_sub_one] at this
    have hpos : 0 < phaseL t M := Nat.clog_pos (by omega) h
    calc phaseQ t M ^ phaseL t M = phaseQ t M * phaseQ t M ^ (phaseL t M - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ phaseQ t M * M := Nat.mul_le_mul_left _ this.le
  · have : M = 1 := by omega
    subst this
    simp [phaseL, Nat.clog_one_right]
    omega

/-- Natural numbers met in the walk phase are at most this. -/
abbrev phaseNat (t M : ℕ) : ℕ :=
  natB (phaseQ t M) (phaseL t M) t M + 2 * (M + 1) + t ^ 2 + t + 16 * t ^ 2 +
    (2 * phaseP t M + 2) + phaseQ t M * M + 16

theorem cwalkPhase_cost (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) {e G : ℕ} (hM : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e)
    (hG : candG m t e (scalarBits u) ≤ G) (hN : phaseNat t pl.length ≤ 2 ^ G) :
    (cwalkPhase A f u pl hpl).cost ≤ phaseB (phaseQ t pl.length) (phaseL t pl.length) t m
      pl.length (phaseP t pl.length) e G := by
  have hq2 := phaseQ_two_le t pl.length
  have : NeZero (phaseQ t pl.length) := ⟨by omega⟩
  have hL : Nat.clog 2 (pl.length + 1) ≤ pl.length + 1 := clog_le_self (by norm_num) _
  have hPdef : 16 * t ^ 2 * Nat.clog 2 (pl.length + 1) = phaseP t pl.length := rfl
  have h1 : opCost (pl.length : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by simp only [phaseNat] at hN; omega) Nat.one_le_two_pow
  have h2 := cclog_cost (b := 2) (n := pl.length + 1) (G := G) (by norm_num)
    (by simp only [phaseNat] at hN; omega) (by omega)
  have h3 := cpowN_cost t 2 (G := G) (by simp only [phaseNat] at hN; omega)
    (by simp only [phaseNat] at hN; omega)
  have h4 : opCost ((16 : ℕ) : ℚ) ((t ^ 2 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by simp only [phaseNat] at hN; omega) (by simp only [phaseNat] at hN; omega)
  have h5 : opCost ((16 * t ^ 2 : ℕ) : ℚ) ((Nat.clog 2 (pl.length + 1) : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by simp only [phaseNat] at hN; omega) (by simp only [phaseNat] at hN; omega)
  have h6 := cprimeSearch_cost (phaseP t pl.length) (G := G) (by simp only [phaseNat] at hN; omega)
  have h7 := cclog_cost (b := phaseQ t pl.length) (n := pl.length) (G := G) (by omega)
    (by simp only [phaseNat] at hN; omega) hpl
  have h8 := cwalkEnum_cost A f u pl hpl (phaseQ t pl.length) (phaseL t pl.length) hM hf hG
    (by simp only [phaseNat] at hN; omega)
  simp only [cwalkPhase, bind_cost, tick_cost, cnat_cost, cnat_val, cpowN_val,
    cclog_val (show 1 < 2 by norm_num), cprimeSearch_val, hPdef]
  rw [cclog_val (show 1 < primeSearch (phaseP t pl.length) by exact hq2)]
  simp only [phaseB]
  change _ ≤ pl.length + (4 * G + 5) ^ 2 + (pl.length + 2) * (2 * (4 * G + 5) ^ 2) + 2 * (4 * G + 5) ^ 2 +
    2 * (4 * G + 5) ^ 2 + (phaseP t pl.length + 1) * ((2 * phaseP t pl.length + 2) * (6 * (4 * G + 5) ^ 2)) +
    (pl.length + 1) * (2 * (4 * G + 5) ^ 2) + enumB (phaseQ t pl.length) (phaseL t pl.length) t m pl.length e G
  have e2 : (pl.length + 1 + 1) * (2 * (4 * G + 5) ^ 2) = (pl.length + 2) * (2 * (4 * G + 5) ^ 2) := by ring
  rw [e2] at h2
  simp only [cclog, phaseQ, phaseL] at h2 h7 h8 ⊢
  omega

/-- Explicit bound for the fitting search. -/
abbrev fitB (t m M e G : ℕ) : ℕ :=
  (4 * G + 5) ^ 2 + passB m t e 0 G + poolB m t e G + (4 * G + 5) ^ 2 +
    phaseB (phaseQ t M) (phaseL t M) t m M (phaseP t M) e G + m * (candB m t e G + 1)

theorem cfitSearch_cost' (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) {e G : ℕ}
    (hM : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e)
    (hG : candG m t e (scalarBits u) ≤ G) (hD : detBits (t + 1) (gramBits t e) ≤ G)
    (hu : scalarBits u + 1 ≤ G) (htG : t + m ≤ G)
    (hN : phaseNat t (poolList A u).length ≤ 2 ^ G) :
    (cfitSearch A f u).cost ≤ fitB t m (poolList A u).length e G := by
  have heG : e ≤ G := by simp only [candG, resBits] at hG; omega
  have hz : opCost (t : ℚ) 0 ≤ (4 * G + 5) ^ 2 := opCost_le' (Fits.natSelf t) Fits.zero
    (by omega) (Nat.zero_le _)
  have hpass := cpass_cost A f u 0 (D := 0) (G := G) hM hf (fun _ => Fits.zero)
    (by
      have hr : (e + 0 + 1) * t ≤ (e + solBits t e + 1) * t := Nat.mul_le_mul_right _ (by omega)
      simp only [candG, resBits] at hG ⊢
      omega)
  have hpool := cpoolList_cost A u hM heG hD hu
  have hlen := poolList_length_le A u
  have hG2 : (2 : ℕ) ≤ 2 ^ G := by
    have : 2 ^ 1 ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hm2 : m ≤ 2 ^ G := (show m ≤ G by omega).trans Nat.lt_two_pow_self.le
  unfold cfitSearch
  simp only [bind_cost, cisZero_cost]
  split
  · simp only [bind_cost, pure_cost, fitB]
    omega
  · simp only [bind_cost, tick_cost]
    rw [cpoolList_val]
    have h2 : opCost ((2 : ℕ) : ℚ) ((poolList A u).length : ℚ) ≤ (4 * G + 5) ^ 2 :=
      opCost_nat_le hG2 (hlen.trans hm2)
    split
    · next h =>
      have := cwalkPhase_cost A f u (poolList A u) (by omega) hM hf hG hN
      simp only [fitB]
      omega
    · have := cfindSome_cost (fun i => cwalkCandidate A f u (fun _ => i)) (poolList A u)
        (c := candB m t e G) (fun i _ => cwalkCandidate_cost A f u _ hM hf hG)
      have h3 : (poolList A u).length * (candB m t e G + 1) ≤ m * (candB m t e G + 1) :=
        Nat.mul_le_mul_right _ hlen
      simp only [fitB]
      omega

end ThresholdCounting.Recover
