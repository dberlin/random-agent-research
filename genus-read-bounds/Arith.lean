import Mathlib

/-!
# The arithmetic of P2-Proof §4: from the counting bound to `n · min(log log n, log n / log (g+2))`
-/

namespace GenusReadBounds

open Real

private lemma one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ logb 2 x := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hx
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- **Arithmetic of §4.**  Suppose that for every `k ≥ 1` at most `B^(D^k) (s+1)^k` of the
`n` letters are read at most `k` times, so that the total number `L` of reads satisfies
`(k+1)(n - B^(D^k)(s+1)^k) ≤ L`; suppose also `n ≤ L` (every letter is read) and
`s ≤ g + 1`.  Then, with `c₀ = min (1/4) (1/(2 log₂ D))`, as soon as `n ≥ 4` and
`log₂ n ≥ 16 (log₂ B)²`,
`L ≥ (c₀/2) · n · min (log₂ log₂ n) (log₂ n / log₂ (g+2))`. -/
theorem arith_bound (B D : ℝ) (hB : 2 ≤ B) (hD : 2 ≤ D) (n g s L : ℕ)
    (hn4 : 4 ≤ n) (hnB : 16 * (logb 2 B) ^ 2 ≤ logb 2 n)
    (hs : s ≤ g + 1) (hnL : n ≤ L)
    (hcount : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1) * ((n : ℝ) - B ^ (D ^ k : ℝ) * ((s : ℝ) + 1) ^ k) ≤ (L : ℝ)) :
    min (1 / 4) (1 / (2 * logb 2 D)) / 2 * (n : ℝ) *
        min (logb 2 (logb 2 n)) (logb 2 n / logb 2 ((g : ℝ) + 2)) ≤ (L : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hgpos : (0 : ℝ) < (g : ℝ) + 2 := by linarith
  have hg2 : (2 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have hLn : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnL
  -- name the logarithms
  obtain ⟨ell, hell⟩ : ∃ ell : ℝ, logb 2 (n : ℝ) = ell := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, logb 2 B = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, logb 2 D = d := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, logb 2 ((g : ℝ) + 2) = G := ⟨_, rfl⟩
  have hnpow : (2 : ℝ) ^ ell = (n : ℝ) := by
    rw [← hell]; exact Real.rpow_logb h2pos h2ne hnpos
  have hBpow : (2 : ℝ) ^ b = B := by
    rw [← hb]; exact Real.rpow_logb h2pos h2ne hBpos
  have hDpow : (2 : ℝ) ^ d = D := by
    rw [← hd]; exact Real.rpow_logb h2pos h2ne hDpos
  have hGpow : (2 : ℝ) ^ G = (g : ℝ) + 2 := by
    rw [← hG]; exact Real.rpow_logb h2pos h2ne hgpos
  have hell2 : 2 ≤ ell := by
    rw [← hell]
    have h := Real.logb_le_logb_of_le h2 (by norm_num : (0 : ℝ) < 4) hnR
    have h4 : logb 2 (4 : ℝ) = 2 := by
      have e4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
      rw [e4, Real.logb_rpow h2pos h2ne]
    linarith
  have hb1 : 1 ≤ b := by rw [← hb]; exact one_le_logb_two hB
  have hd1 : 1 ≤ d := by rw [← hd]; exact one_le_logb_two hD
  have hG1 : 1 ≤ G := by rw [← hG]; exact one_le_logb_two hg2
  have hd0 : 0 < d := by linarith
  have hG0 : 0 < G := by linarith
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hGne : G ≠ 0 := ne_of_gt hG0
  have hell0 : 0 < ell := by linarith
  rw [hell, hd, hG]
  rw [hell, hb] at hnB
  obtain ⟨m, hm⟩ : ∃ m : ℝ, logb 2 ell = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [← hm]; exact one_le_logb_two hell2
  have hellpow : (2 : ℝ) ^ m = ell := by
    rw [← hm]; exact Real.rpow_logb h2pos h2ne hell0
  rw [hm]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, min (1 / 4 : ℝ) (1 / (2 * d)) = c := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, min m (ell / G) = u := ⟨_, rfl⟩
  rw [hc, hu]
  have hc0 : 0 < c := by
    rw [← hc]; exact lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hc4 : c ≤ 1 / 4 := by rw [← hc]; exact min_le_left _ _
  have hcd : c ≤ 1 / (2 * d) := by rw [← hc]; exact min_le_right _ _
  have hum : u ≤ m := by rw [← hu]; exact min_le_left _ _
  have huG : u ≤ ell / G := by rw [← hu]; exact min_le_right _ _
  have hu0 : 0 ≤ u := by
    rw [← hu]; exact le_min (by linarith) (div_nonneg hell0.le hG0.le)
  -- the two key exponent bounds
  have hcud : c * u * d ≤ m / 2 := by
    have h1 : c * d ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_right hcd hd0.le
      have e : 1 / (2 * d) * d = 1 / 2 := by field_simp
      linarith
    calc c * u * d = (c * d) * u := by ring
      _ ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right h1 hu0
      _ ≤ m / 2 := by linarith
  have hcuG : c * u * G ≤ ell / 4 := by
    have h1 : u * G ≤ ell := by
      have h := mul_le_mul_of_nonneg_right huG hG0.le
      have e : ell / G * G = ell := div_mul_cancel₀ ell hGne
      linarith
    calc c * u * G = c * (u * G) := by ring
      _ ≤ (1 / 4) * (u * G) := mul_le_mul_of_nonneg_right hc4 (mul_nonneg hu0 hG0.le)
      _ ≤ ell / 4 := by linarith
  -- the floor
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊c * u⌋₊ = k := ⟨_, rfl⟩
  have hcu0 : 0 ≤ c * u := mul_nonneg hc0.le hu0
  have hkle : (k : ℝ) ≤ c * u := by rw [← hk]; exact Nat.floor_le hcu0
  have hklt : c * u < (k : ℝ) + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
  have hgoal : c / 2 * (n : ℝ) * u = (c * u) * ((n : ℝ) / 2) := by ring
  rw [hgoal]
  have hn2 : 0 ≤ (n : ℝ) / 2 := by linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hlt1 : c * u < 1 := by
      rw [hk0] at hklt; simpa using hklt
    have h := mul_le_mul_of_nonneg_right hlt1.le hn2
    linarith
  · have hck := hcount k (by omega)
    have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    -- `D ^ k ≤ √ell`
    have hDk : D ^ k = (2 : ℝ) ^ (d * (k : ℝ)) := by
      rw [Real.rpow_mul h2pos.le, hDpow, Real.rpow_natCast]
    have hx2 : (D ^ k) ^ 2 ≤ ell := by
      have e1 : (D ^ k) ^ 2 = (2 : ℝ) ^ (d * (k : ℝ) * 2) := by
        rw [hDk, Real.rpow_mul h2pos.le (d * (k : ℝ)) 2, Real.rpow_two]
      rw [e1, ← hellpow]
      refine Real.rpow_le_rpow_of_exponent_le h2.le ?_
      have h := mul_le_mul_of_nonneg_left hkle hd0.le
      have e : d * (c * u) = c * u * d := by ring
      linarith
    have hx0 : 0 < D ^ k := pow_pos hDpos k
    -- `B ^ (D ^ k) ≤ 2 ^ (ell / 4)`
    have hbx : b * D ^ k ≤ ell / 4 := by
      by_contra hcon
      have hcon' : ell / 4 < b * D ^ k := not_le.mp hcon
      have h4 : ell < 4 * b * D ^ k := by linarith
      have h5 := mul_self_lt_mul_self hell0.le h4
      have h6 : 16 * b ^ 2 * (D ^ k) ^ 2 ≤ ell * ell :=
        mul_le_mul hnB hx2 (sq_nonneg _) hell0.le
      nlinarith [h5, h6]
    have hBx : B ^ (D ^ k : ℝ) ≤ (2 : ℝ) ^ (ell / 4) := by
      rw [← hBpow, ← Real.rpow_mul h2pos.le]
      exact Real.rpow_le_rpow_of_exponent_le h2.le hbx
    -- `(s + 1) ^ k ≤ 2 ^ (ell / 4)`
    have hsk : ((s : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ (ell / 4) := by
      have hsg : (s : ℝ) + 1 ≤ (g : ℝ) + 2 := by
        have hs' : (s : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast hs
        linarith
      have hs0 : (0 : ℝ) ≤ (s : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        linarith
      have h1 : ((s : ℝ) + 1) ^ k ≤ ((g : ℝ) + 2) ^ k := pow_le_pow_left₀ hs0 hsg k
      have h3 : ((g : ℝ) + 2) ^ k = (2 : ℝ) ^ (G * (k : ℝ)) := by
        rw [Real.rpow_mul h2pos.le, hGpow, Real.rpow_natCast]
      rw [h3] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le h2.le ?_)
      have h := mul_le_mul_of_nonneg_left hkle hG0.le
      have e : G * (c * u) = c * u * G := by ring
      linarith
    -- the product is at most `√n ≤ n / 2`
    have hP : B ^ (D ^ k : ℝ) * ((s : ℝ) + 1) ^ k ≤ (n : ℝ) / 2 := by
      have hy : (2 : ℝ) ^ (ell / 4) * (2 : ℝ) ^ (ell / 4) = (2 : ℝ) ^ (ell / 2) := by
        rw [← Real.rpow_add h2pos]; congr 1; ring
      have hmul : B ^ (D ^ k : ℝ) * ((s : ℝ) + 1) ^ k
          ≤ (2 : ℝ) ^ (ell / 4) * (2 : ℝ) ^ (ell / 4) :=
        mul_le_mul hBx hsk (by positivity) (by positivity)
      have hyy : (2 : ℝ) ^ (ell / 2) * (2 : ℝ) ^ (ell / 2) = (n : ℝ) := by
        rw [← Real.rpow_add h2pos, ← hnpow]; congr 1; ring
      have hy2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ell / 2) := by
        have h := Real.rpow_le_rpow_of_exponent_le h2.le (by linarith : (1 : ℝ) ≤ ell / 2)
        rwa [Real.rpow_one] at h
      have hypos : (0 : ℝ) ≤ (2 : ℝ) ^ (ell / 2) := by positivity
      have h3 : (2 : ℝ) ^ (ell / 2) * 2 ≤ (2 : ℝ) ^ (ell / 2) * (2 : ℝ) ^ (ell / 2) :=
        mul_le_mul_of_nonneg_left hy2 hypos
      rw [hy] at hmul
      linarith
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hfin : ((k : ℝ) + 1) * ((n : ℝ) / 2)
        ≤ ((k : ℝ) + 1) * ((n : ℝ) - B ^ (D ^ k : ℝ) * ((s : ℝ) + 1) ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith) hk1
    have hlast : c * u * ((n : ℝ) / 2) ≤ ((k : ℝ) + 1) * ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hklt.le hn2
    linarith

end GenusReadBounds
