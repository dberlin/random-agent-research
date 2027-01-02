module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SphericalCovering

/-- The first exterior value of `1000 K/n` in the finite range. -/
def exteriorCut (n : ℕ) : ℕ :=
  if n < 50 then 380 else if n < 60 then 370 else if n < 80 then 360 else
  if n < 100 then 350 else if n < 150 then 340 else if n < 200 then 325 else
  if n < 300 then 310 else 300

/-- Right endpoints of the five direct calculations, scaled by `1600`. -/
def directEnd (n : ℕ) : ℕ :=
  if n = 41 then 1366 else if n = 42 then 1372 else if n = 43 then 1377 else
  if n = 44 then 1382 else 1387

def lowStart (n : ℕ) : ℕ :=
  if n < 54 then 8 else if n < 67 then 9 else if n < 77 then 10 else
  if n < 88 then 11 else 12

def highStart (n : ℕ) : ℕ :=
  if n < 181 then 18 else if n < 251 then 24 else if n < 336 then 30 else
  if n < 343 then 40 else 50

/-- Domains for signed-Gram simplex comparisons. Endpoints here and below are closed. -/
inductive LocalRange (n : ℕ) (K : ℝ) : Prop where
  | initial : 41 ≤ n → 1 ≤ K → 400 * K ≤ 2401 → LocalRange n K
  | exterior : 41 ≤ n → n ≤ 399 → (exteriorCut n : ℝ) * n ≤ 1000 * K → LocalRange n K
  | direct : 41 ≤ n → n ≤ 45 → 992 * n ≤ 1600 * ((n : ℝ) - K) →
      1600 * ((n : ℝ) - K) ≤ (directEnd n : ℝ) * n → LocalRange n K
  | angular6 : 46 ≤ n → n ≤ 599 → 6 ≤ K → K ≤ 7 → LocalRange n K
  | angular7 : 46 ≤ n → n ≤ 399 → 7 ≤ K → K ≤ 9 → LocalRange n K
  | angular9 : 67 ≤ n → n ≤ 399 → 9 ≤ K → K ≤ 12 → LocalRange n K
  | angular12 : 101 ≤ n → n ≤ 399 → 12 ≤ K → K ≤ 18 → LocalRange n K
  | angular18 : 181 ≤ n → n ≤ 321 → 18 ≤ K → K ≤ 24 → LocalRange n K
  | angular24 : 251 ≤ n → n ≤ 321 → 24 ≤ K → K ≤ 30 → LocalRange n K
  | low : 46 ≤ n → n ≤ 99 → (lowStart n : ℝ) ≤ K →
      1000 * K ≤ (exteriorCut n : ℝ) * n → LocalRange n K
  | hundred : n = 100 → 12 ≤ K → K ≤ 34 → LocalRange n K
  | high : 101 ≤ n → n ≤ 365 → (highStart n : ℝ) ≤ K →
      1000 * K ≤ (exteriorCut n : ℝ) * n → LocalRange n K

/-- The frame inequalities apply only to the whole covering. -/
inductive FrameRange (n : ℕ) (K : ℝ) : Prop where
  | finite50 : 322 ≤ n → n ≤ 399 → 18 ≤ K → K ≤ 50 → FrameRange n K
  | finite120 : 351 ≤ n → n ≤ 399 → 18 ≤ K → K ≤ 120 → FrameRange n K
  | unbounded : 400 ≤ n → 6 ≤ K → FrameRange n K

private theorem direct_overlap (n : ℕ) (hn : 41 ≤ n) (hn' : n ≤ 45) :
    1600 * ((n : ℝ) - 2401 / 400) ≤ (directEnd n : ℝ) * n := by
  have : n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [directEnd]

private theorem low_le (n : ℕ) : lowStart n ≤ 12 ∧ (n < 67 → lowStart n ≤ 9) := by
  unfold lowStart
  split_ifs <;> omega

private theorem high_le (n : ℕ) : highStart n ≤ 50 ∧ (n < 181 → highStart n ≤ 18) ∧
    (n < 251 → highStart n ≤ 24) ∧ (n < 336 → highStart n ≤ 30) := by
  unfold highStart
  split_ifs <;> omega

/-- Exact join, on real `K`, of the local and the genuinely global calculations.
No inference at an untested radius by continuity or monotonicity is used. -/
theorem radius_partition {n : ℕ} {K : ℝ} (hn : 41 ≤ n) (hK : 1 < K) :
    LocalRange n K ∨ FrameRange n K := by
  by_cases small : 400 * K ≤ 2401
  · exact .inl (.initial hn hK.le small)
  have six : 6 ≤ K := by linarith
  by_cases large : 400 ≤ n
  · exact .inr (.unbounded large six)
  have finite : n ≤ 399 := by omega
  by_cases outer : (exteriorCut n : ℝ) * n ≤ 1000 * K
  · exact .inl (.exterior hn finite outer)
  have inside := (not_le.mp outer).le
  by_cases first : n ≤ 45
  · have cut : exteriorCut n = 380 := by simp [exteriorCut, show n < 50 by omega]
    rw [cut] at inside
    norm_num at inside
    exact .inl (.direct hn first (by linarith) (by linarith [direct_overlap n hn first]))
  have n46 : 46 ≤ n := by omega
  by_cases h7 : K ≤ 7
  · exact .inl (.angular6 n46 (by omega) six h7)
  by_cases h9 : K ≤ 9
  · exact .inl (.angular7 n46 finite (not_le.mp h7).le h9)
  by_cases early : n < 67
  · have hl : (lowStart n : ℝ) ≤ 9 := by exact_mod_cast (low_le n).2 early
    exact .inl (.low n46 (by omega) (hl.trans (not_le.mp h9).le) inside)
  by_cases h12 : K ≤ 12
  · exact .inl (.angular9 (by omega) finite (not_le.mp h9).le h12)
  have above12 := (not_le.mp h12).le
  by_cases low : n ≤ 99
  · have hl : (lowStart n : ℝ) ≤ 12 := by exact_mod_cast (low_le n).1
    exact .inl (.low n46 low (hl.trans above12) inside)
  by_cases hundred : n = 100
  · subst n
    norm_num [exteriorCut] at inside
    exact .inl (.hundred rfl above12 (by linarith))
  have n101 : 101 ≤ n := by omega
  by_cases h18 : K ≤ 18
  · exact .inl (.angular12 n101 finite above12 h18)
  have above18 := (not_le.mp h18).le
  by_cases last : 351 ≤ n
  · have cut : exteriorCut n = 300 := by unfold exteriorCut; split_ifs <;> omega
    rw [cut] at inside
    norm_num at inside
    have h : (n : ℝ) ≤ 399 := by exact_mod_cast finite
    exact .inr (.finite120 last finite above18 (by linarith))
  have useHigh := fun h => Or.inl (b := FrameRange n K)
    (LocalRange.high n101 (by omega) h inside)
  obtain ⟨all, a, b, c⟩ := high_le n
  by_cases mid : 322 ≤ n
  · by_cases h50 : K ≤ 50
    · exact .inr (.finite50 mid finite above18 h50)
    have h : (highStart n : ℝ) ≤ 50 := by exact_mod_cast all
    exact useHigh (h.trans (not_le.mp h50).le)
  by_cases n181 : n < 181
  · have h : (highStart n : ℝ) ≤ 18 := by exact_mod_cast a n181
    exact useHigh (h.trans above18)
  by_cases h24 : K ≤ 24
  · exact .inl (.angular18 (by omega) (by omega) above18 h24)
  have above24 := (not_le.mp h24).le
  by_cases n251 : n < 251
  · have h : (highStart n : ℝ) ≤ 24 := by exact_mod_cast b n251
    exact useHigh (h.trans above24)
  by_cases h30 : K ≤ 30
  · exact .inl (.angular24 (by omega) (by omega) above24 h30)
  have h : (highStart n : ℝ) ≤ 30 := by exact_mod_cast c (by omega)
  exact useHigh (h.trans (not_le.mp h30).le)

end SphericalCovering
