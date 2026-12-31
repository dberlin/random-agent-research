module

public import RecoverCostFit

@[expose] public section

/-!
# The fitting search costs `t^{O(t)}` times a polynomial

`cfitSearch_cost`: with `Z ≥ 2` bounding the numbers of observations and unknowns, the entry
sizes and the binary length of the budget, and `K ≥ (t+2)^(t+1)`, the instrumented search costs
at most `K^a Z^b` for explicit numerals `a, b`.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

variable {m t : ℕ}

/-- `Z^a K^b ≤ 2^(a Z + b K)`. -/
lemma pow_le_two_pow (Z K a b : ℕ) : Z ^ a * K ^ b ≤ 2 ^ (a * Z + b * K) := by
  calc Z ^ a * K ^ b ≤ (2 ^ Z) ^ a * (2 ^ K) ^ b :=
        Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (a * Z + b * K) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf

/-- Bounds on the walk-phase parameters in terms of `Z ≥ max(t, M)`. -/
lemma phase_bounds {Z K : ℕ} (t M : ℕ) (hZ : 2 ≤ Z) (ht : t ≤ Z) (hM : M ≤ Z)
    (hK : (t + 2) ^ (t + 1) ≤ K) :
    Nat.clog 2 (M + 1) ≤ Z ^ 2 ∧ phaseP t M ≤ Z ^ 8 ∧ phaseQ t M ≤ Z ^ 10 ∧ phaseL t M ≤ Z ∧
      phaseQ t M ^ phaseL t M ≤ Z ^ 11 ∧
      (phaseQ t M * phaseQ t M) ^ t ≤ Z ^ 3 * K ^ 22 := by
  have hZ2 : Z + 1 ≤ Z ^ 2 := by nlinarith
  have hL : Nat.clog 2 (M + 1) ≤ Z ^ 2 := (clog_le_self (by norm_num) _).trans (by omega)
  have hP : phaseP t M ≤ 32 * Z ^ 3 := by
    have := phaseP_le t M
    calc phaseP t M ≤ 16 * t ^ 2 * (M + 1) := this
      _ ≤ 16 * Z ^ 2 * (2 * Z) := by gcongr; omega
      _ = 32 * Z ^ 3 := by ring
  have h32 : 32 ≤ Z ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hZ 5)
  have h128 : 128 ≤ Z ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left hZ 7)
  have hP8 : phaseP t M ≤ Z ^ 8 := hP.trans (by rw [show Z ^ 8 = Z ^ 5 * Z ^ 3 by ring]; gcongr)
  have hQ : phaseQ t M ≤ 66 * Z ^ 3 := (phaseQ_le t M).trans (by
    have : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega)
  have hQ10 : phaseQ t M ≤ Z ^ 10 := hQ.trans (by
    rw [show Z ^ 10 = Z ^ 7 * Z ^ 3 by ring]; gcongr; omega)
  have hl : phaseL t M ≤ Z := (phaseL_le t M).trans hM
  have hql : phaseQ t M ^ phaseL t M ≤ Z ^ 11 := by
    rcases Nat.eq_zero_or_pos M with hM0 | hM1
    · subst hM0
      simp only [phaseL, Nat.clog_zero_right, pow_zero]
      exact Nat.one_le_pow _ _ (by omega)
    · exact (phaseQ_pow_le t M hM1).trans (by
        calc phaseQ t M * M ≤ Z ^ 10 * Z := Nat.mul_le_mul hQ10 hM
          _ = Z ^ 11 := by ring)
  have hw := word_count_le t M (phaseQ t M) (phaseQ_le t M)
  have hw' : (phaseQ t M * phaseQ t M) ^ t ≤ Z ^ 3 * K ^ 22 := by
    refine hw.trans ?_
    have h1 : 2 * (M + 1) ≤ Z ^ 3 := by nlinarith
    calc ((t + 2) ^ (t + 1)) ^ 22 * (2 * (M + 1)) ≤ K ^ 22 * Z ^ 3 := by gcongr
      _ = Z ^ 3 * K ^ 22 := by ring
  exact ⟨hL, hP8, hQ10, hl, hql, hw'⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Cost of the fitting search.** -/
theorem cfitSearch_cost (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) {e Z K : ℕ}
    (hZ : 2 ≤ Z) (hK : (t + 2) ^ (t + 1) ≤ K) (ht : t ≤ Z) (hm : m ≤ Z) (heZ : e ≤ Z)
    (hu : scalarBits u ≤ Z) (hA : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e) :
    (cfitSearch A f u).cost ≤ Z ^ 400 * K ^ 400 := by
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hK
  have hT1 : (t + 1) ^ (t + 1) ≤ K := le_trans (Nat.pow_le_pow_left (by omega) _) hK
  set G := 2 ^ 10 * K * Z ^ 4 with hGdef
  have hZ4 : 16 ≤ Z ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hZ 4)
  have hZZ : Z ≤ Z ^ 4 := Nat.le_self_pow (by norm_num) Z
  have hKZ4 : Z ^ 4 ≤ K * Z ^ 4 := Nat.le_mul_of_pos_left _ hK1
  have hKK : K ≤ K * Z ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
  have hG' : G = 2 ^ 10 * (K * Z ^ 4) := by rw [hGdef]; ring
  have hKZ : K * Z ^ 3 ≤ G := by
    rw [hGdef]; nlinarith [Nat.one_le_pow 3 Z (by omega)]
  -- operand-size hypotheses
  have hsol : solBits t e ≤ 8 * K * Z ^ 2 := by
    simp only [solBits, detBits, gramBits]
    have : (2 * e + 1) * t + 1 ≤ 4 * Z ^ 2 := by nlinarith
    calc 2 * ((t + 1) ^ (t + 1) * ((2 * e + 1) * t + 1)) ≤ 2 * (K * (4 * Z ^ 2)) := by gcongr
      _ = 8 * K * Z ^ 2 := by ring
  have hcand : candG m t e (scalarBits u) ≤ G := by
    simp only [candG, resBits]
    have h1 : (e + solBits t e + 1) * t ≤ (Z + 8 * K * Z ^ 2 + 1) * Z := by gcongr
    have h2 : (Z + 8 * K * Z ^ 2 + 1) * Z + Z + 1 + 8 * K * Z ^ 2 + Z + Z ≤ 2 ^ 10 * K * Z ^ 4 := by
      nlinarith [Nat.one_le_pow 2 Z (by omega), Nat.one_le_pow 3 Z (by omega)]
    rw [hGdef]
    omega
  have huG : scalarBits u + 1 ≤ G := by rw [hG']; omega
  have htG : t + m ≤ G := by rw [hG']; omega
  -- the pool size
  have hMm : (poolList A u).length ≤ m := poolList_length_le A u
  obtain ⟨hL, hP, hQ, hl, hql, hw⟩ := phase_bounds (K := K) t (poolList A u).length hZ ht (hMm.trans hm) hK
  have hN : phaseNat t (poolList A u).length ≤ 2 ^ G := by
    have : Fact (2 ≤ Z) := ⟨hZ⟩
    have : Fact (1 ≤ K) := ⟨hK1⟩
    have : Pw Z K t 1 0 := ⟨by simpa using ht⟩
    have : Pw Z K (poolList A u).length 1 0 := ⟨by simpa using hMm.trans hm⟩
    have : Pw Z K (Nat.clog 2 ((poolList A u).length + 1)) 2 0 := ⟨by simpa using hL⟩
    have : Pw Z K (phaseQ t (poolList A u).length) 10 0 := ⟨by simpa using hQ⟩
    have : Pw Z K (phaseL t (poolList A u).length) 1 0 := ⟨by simpa using hl⟩
    have : Pw Z K (phaseQ t (poolList A u).length ^ phaseL t (poolList A u).length) 11 0 := ⟨by simpa using hql⟩
    have : Pw Z K ((phaseQ t (poolList A u).length * phaseQ t (poolList A u).length) ^ t) 3 22 := ⟨hw⟩
    have hb := Pw.bound Z K (phaseNat t (poolList A u).length) (k := 30) (l := 30) hZ hK1 (by decide) (by decide)
    refine hb.trans ((pow_le_two_pow Z K 30 30).trans (Nat.pow_le_pow_right (by norm_num) ?_))
    rw [hG']
    omega
  have hc := cfitSearch_cost' A f u hA hf hcand huG htG hN
  refine hc.trans ?_
  have : Fact (2 ≤ Z) := ⟨hZ⟩
  have : Fact (1 ≤ K) := ⟨hK1⟩
  have : Pw Z K t 1 0 := ⟨by simpa using ht⟩
  have : Pw Z K m 1 0 := ⟨by simpa using hm⟩
  have : Pw Z K e 1 0 := ⟨by simpa using heZ⟩
  have : Pw Z K (indexStep m) 11 0 := ⟨by
    unfold indexStep
    exact Pw.bound Z K _ hZ hK1 (by decide) (by decide)⟩
  have : Pw Z K (indexStep t) 11 0 := ⟨by
    unfold indexStep
    exact Pw.bound Z K _ hZ hK1 (by decide) (by decide)⟩
  have : Pw Z K (poolList A u).length 1 0 := ⟨by simpa using hMm.trans hm⟩
  have : Pw Z K Z 1 0 := ⟨by simp⟩
  have : Pw Z K K 0 1 := ⟨by simp⟩
  have : Pw Z K ((t + 1) ^ (t + 1)) 0 1 := ⟨by simpa using hT1⟩
  have : Pw Z K G 14 1 := ⟨by
    rw [hGdef]
    have : 2 ^ 10 ≤ Z ^ 10 := Nat.pow_le_pow_left hZ 10
    calc 2 ^ 10 * K * Z ^ 4 ≤ Z ^ 10 * K * Z ^ 4 := by gcongr
      _ = Z ^ 14 * K ^ 1 := by ring⟩
  have : Pw Z K (Nat.clog 2 ((poolList A u).length + 1)) 2 0 := ⟨by simpa using hL⟩
  have : Pw Z K (phaseQ t (poolList A u).length) 10 0 := ⟨by simpa using hQ⟩
  have : Pw Z K (phaseL t (poolList A u).length) 1 0 := ⟨by simpa using hl⟩
  have : Pw Z K (phaseQ t (poolList A u).length ^ phaseL t (poolList A u).length) 11 0 := ⟨by simpa using hql⟩
  have : Pw Z K ((phaseQ t (poolList A u).length * phaseQ t (poolList A u).length) ^ t) 3 22 := ⟨hw⟩
  have hsize : gramBits t e + (t+1) + (t+1) + 2 ≤ Z ^ 2 * K ^ 2 := by
    have hk : t + 2 ≤ K := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hK
    have hz : 2 * e + 3 ≤ 2 * Z ^ 2 := by nlinarith only [hZ, heZ]
    calc
      gramBits t e + (t+1) + (t+1) + 2 = (2 * e + 3) * t + 4 := by unfold gramBits; ring
      _ ≤ 2 * Z ^ 2 * t + 4 := Nat.add_le_add_right (Nat.mul_le_mul_right t hz) 4
      _ ≤ Z ^ 2 * (t + 2) ^ 2 := by
        have : 4 ≤ Z ^ 2 := by nlinarith only [hZ]
        nlinarith only [this, Nat.zero_le (Z ^ 2 * t), Nat.zero_le (Z ^ 2 * t ^ 2)]
      _ ≤ Z ^ 2 * K ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
  have : Pw Z K (optionSolveCost t (gramBits t e)) 310 310 := ⟨by
    refine (optionSolveCost_poly (T := Z ^ 2 * K ^ 2) (by omega)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]⟩
  have : Pw Z K (rejectCost (gramBits t e) (t+1) (t+1)) 310 310 := ⟨by
    refine (rejectCost_square_poly hsize).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]⟩
  exact Pw.bound Z K _ hZ hK1 (by decide) (by decide)
/-- Binary width of both enumeration ranges and all natural-number operands
of the decoder. This does not price the number of iterations as a polynomial. -/
theorem walk_index_bound {Z : ℕ} (t M : ℕ) (hZ : 2 ≤ Z) (ht : t ≤ Z) (hM : M ≤ Z) :
    natB (phaseQ t M) (phaseL t M) t M ≤ 2 ^ (20*Z^2 + 3) := by
  obtain ⟨_,_,hq,_,hV,_⟩ := phase_bounds t M hZ ht hM le_rfl
  let q := phaseQ t M
  have sq : q*q ≤ Z^20 := by
    calc q*q ≤ Z^10 * Z^10 := Nat.mul_le_mul hq hq
         _ = _ := by rw [← pow_add]
  have hp : Z^20 ≤ 2^(20*Z) := by simpa using pow_le_two_pow Z 1 20 0
  have hsq : q*q ≤ 2^(20*Z) := sq.trans hp
  have hW : (q*q)^t ≤ 2^(20*Z^2) := calc
    _ ≤ (2^(20*Z))^t := Nat.pow_le_pow_left hsq _
    _ ≤ (2^(20*Z))^Z := Nat.pow_le_pow_right (by positivity) ht
    _ = _ := by rw [← pow_mul, mul_assoc, ← pow_two]
  have h20 : Z^20 ≤ 2^(20*Z^2) := hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith))
  have hh := hV.trans ((Nat.pow_le_pow_right (by omega : 0 < Z) (by decide : 11 ≤ 20)).trans h20)
  have hm := hM.trans ((show Z ≤ Z^20 by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Z) (by decide : 1 ≤ 20)).trans h20)
  have hd : 2*q ≤ q*q := Nat.mul_le_mul_right _ (phaseQ_two_le ..)
  have bound := sq.trans h20
  rw [pow_add]
  change phaseQ t M ^ phaseL t M + (q*q)^t + q*q + 2*q + M ≤ 2^(20*Z^2) * 8
  omega

/-- Cost of any enumerated word, including decoding and unsuccessful solves.
The aggregate FPT multiplier belongs to the enclosing enumeration only. -/
theorem walk_one_polynomial (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (pl : List (Fin m)) (hpl : 0 < pl.length) {e Z : ℕ} (hZ : 2 ≤ Z) (ht : t ≤ Z)
    (hp : pl.length ≤ Z) (hA : ∀ i j, Fits (A i j) e) (hf : ∀ i, Fits (f i) e)
    (n r : ℕ) (hn : n < phaseQ t pl.length ^ phaseL t pl.length)
    (hr : r < (phaseQ t pl.length * phaseQ t pl.length)^t) :
    let q := phaseQ t pl.length
    let ℓ := phaseL t pl.length
    (cwalkOne A f u pl hpl q ℓ (q*q) n r).cost ≤ walkB t ℓ pl.length (20*Z^2+3) +
      (gramBits t e + t + t + 2 + m + e + scalarBits u)^200 := by
  have := phaseQ_two_le t pl.length
  have : NeZero (phaseQ t pl.length) := ⟨by omega⟩
  exact charge_walk A f u pl hpl _ _ n r hn hr (fun idx => cwalkCandidate_polynomial A f u idx hA hf)
    (walk_index_bound t pl.length hZ ht hp)

#print axioms walk_index_bound
#print axioms walk_one_polynomial

#print axioms cfitSearch_cost

end ThresholdCounting.Recover
