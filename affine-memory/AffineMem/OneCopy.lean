module

public import AffineMem.EntRV

/-! # The nonlinear one-copy optimum of the two-bit source (pure inequalities)

`S - H(U) - H(f(U)) ≥ -log₂ (2(3+√3)/9)` for a pair `U = (X,Y)` of bits and a one-bit label. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-- The optimal squared weight `2(3+√3)/9`. -/
noncomputable def tbM : ℝ := 2 * (3 + √3) / 9

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_bounds : 1.7320 < √3 ∧ √3 < 1.7321 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem one_lt_tbM : 1 < tbM := by
  unfold tbM; have := sqrt3_bounds.1; linarith

theorem tbM_lt : tbM < 1.06 := by
  unfold tbM; have := sqrt3_bounds.2; linarith

/-- The one-variable inequality; equality at `v = 2 - √3`. -/
theorem one_var {v : ℝ} (hv : 0 ≤ v) : (1 + √3 * v) ^ 2 ≤ tbM * (1 + v) ^ 3 := by
  have h3 := sqrt3_sq
  have hs := sqrt3_bounds.1
  have e : tbM * (1 + v) ^ 3 - (1 + √3 * v) ^ 2 =
      tbM * ((v - (2 - √3)) ^ 2 * (v + (1 + √3) / 4)) := by
    unfold tbM
    generalize √3 = s at *
    have h2 : s ^ 2 = 3 := by rw [sq]; exact h3
    have h4 : s ^ 3 = 3 * s := by rw [pow_succ, h2]
    have h5 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h2]; norm_num
    ring_nf
    simp only [h2, h4, h5]
    ring
  have h1 : 0 ≤ tbM * ((v - (2 - √3)) ^ 2 * (v + (1 + √3) / 4)) := by
    have := one_lt_tbM
    positivity
  linarith

theorem schur_ordered {x y z : ℝ} (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  have h1 : 0 ≤ (x - y) ^ 2 * (x + y - z) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ z * ((x - z) * (y - z)) :=
    mul_nonneg hz (mul_nonneg (by linarith) (by linarith))
  linarith

/-- Schur's inequality of degree three. -/
theorem schur_ineq {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ u * (u - v) * (u - w) + v * (v - u) * (v - w) + w * (w - u) * (w - v) := by
  rcases le_total u v with a | a <;> rcases le_total v w with b | b <;>
    rcases le_total u w with c | c
  · linarith [schur_ordered hu a b]
  · linarith [schur_ordered hu a b]
  · linarith [schur_ordered hu c b]
  · linarith [schur_ordered hw c a]
  · linarith [schur_ordered hv a c]
  · linarith [schur_ordered hv b c]
  · linarith [schur_ordered hw b a]
  · linarith [schur_ordered hw b a]

/-- The three-variable inequality in the ratios `u_i`. -/
theorem three_var {u v w τ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hτ : 0 ≤ τ)
    (h : τ ^ 2 = u * v + u * w + v * w) :
    (1 + τ) ^ 2 ≤ tbM * ((1 + u) * (1 + v) * (1 + w)) := by
  have h3 := sqrt3_sq
  have hs := sqrt3_bounds
  set s := √3 with hsdef
  set p := u + v + w with hp
  have hp0 : 0 ≤ p := by positivity
  have he3 : 0 ≤ u * v * w := by positivity
  have hM := one_lt_tbM
  have hprod : (1 + u) * (1 + v) * (1 + w) = 1 + p + τ ^ 2 + u * v * w := by rw [h, hp]; ring
  rw [hprod]
  -- either bound on `p + e₃` suffices
  suffices hor : 2 * τ ≤ p + u * v * w ∨ s * τ + s * τ ^ 3 / 9 ≤ p + u * v * w by
    rcases hor with h1 | h1
    · have : (1 + τ) ^ 2 ≤ 1 + p + τ ^ 2 + u * v * w := by nlinarith
      nlinarith [sq_nonneg (1 + τ)]
    · have h4 := one_var (v := s * τ / 3) (by positivity)
      have e1 : 1 + s * (s * τ / 3) = 1 + τ := by linear_combination τ / 3 * h3
      have e2 : (1 + s * τ / 3) ^ 3 = 1 + s * τ + τ ^ 2 + s * τ ^ 3 / 9 := by
        linear_combination (τ ^ 2 / 3 + s * τ ^ 3 / 27) * h3
      rw [← hsdef, e1, e2] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      linarith
  by_cases h2 : 2 * τ ≤ p
  · left; linarith
  push Not at h2
  have hpt : 3 * τ ^ 2 ≤ p ^ 2 := by
    rw [h, hp]; nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
  have hps : s * τ ≤ p := by
    refine (abs_le_of_sq_le_sq' ?_ hp0).2
    rw [mul_pow, sq s, h3]; exact hpt
  -- Schur's inequality
  have schur : p * (4 * τ ^ 2 - p ^ 2) ≤ 9 * (u * v * w) := by
    have key := schur_ineq hu hv hw
    have : 9 * (u * v * w) - p * (4 * τ ^ 2 - p ^ 2) =
        u * (u - v) * (u - w) + v * (v - u) * (v - w) + w * (w - u) * (w - v) := by
      rw [h, hp]; ring
    linarith
  by_cases h5 : 9 ≤ p * (p + 2 * τ)
  · left
    have : 0 ≤ (2 * τ - p) * (p * (p + 2 * τ) - 9) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · right
    push Not at h5
    have h6 : p ^ 2 + p * (s * τ) ≤ 9 + τ ^ 2 := by
      have : p * (s * τ) ≤ p * (2 * τ) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) hp0
      nlinarith [sq_nonneg τ]
    have h7 : 0 ≤ (p - s * τ) * (9 + τ ^ 2 - (p ^ 2 + p * (s * τ))) :=
      mul_nonneg (by linarith) (by linarith)
    have e : (p - s * τ) * (9 + τ ^ 2 - (p ^ 2 + p * (s * τ))) =
        9 * p + p * (4 * τ ^ 2 - p ^ 2) - 9 * (s * τ) - s * τ ^ 3 := by
      linear_combination (p * τ ^ 2) * h3
    linarith

/-- Singleton against triple. -/
theorem singleton_triple {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    √(a * b * c) + √(a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c) ≤
      √tbM := by
  have a1 : 0 ≤ 1 - a := by linarith
  have b1 : 0 ≤ 1 - b := by linarith
  have c1 : 0 ≤ 1 - c := by linarith
  have hM := one_lt_tbM
  set P1 := a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c with hP1
  by_cases h0 : a * b * c = 0
  · rw [h0, Real.sqrt_zero, zero_add]
    refine Real.sqrt_le_sqrt (le_trans ?_ hM.le)
    have n1 : 0 ≤ a * b * (1 - c) := by positivity
    have n2 : 0 ≤ a * (1 - b) * c := by positivity
    have n3 : 0 ≤ (1 - a) * b * c := by positivity
    have n4 : 0 ≤ (1 - a) * (1 - b) * (1 - c) := by positivity
    have : a * b * c + a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c +
      (1 - a) * (1 - b) * (1 - c) + P1 = 1 := by rw [hP1]; ring
    linarith
  · have hane : a ≠ 0 := by rintro rfl; simp at h0
    have hbne : b ≠ 0 := by rintro rfl; simp at h0
    have hcne : c ≠ 0 := by rintro rfl; simp at h0
    have ha0 : 0 < a := ha.lt_of_ne' hane
    have hb0 : 0 < b := hb.lt_of_ne' hbne
    have hc0 : 0 < c := hc.lt_of_ne' hcne
    let T := (1 - a) / a * ((1 - b) / b) + (1 - a) / a * ((1 - c) / c) +
      (1 - b) / b * ((1 - c) / c)
    have hT0 : 0 ≤ T := by positivity
    have hPT : P1 = a * b * c * T := by
      simp only [T, hP1]; field_simp; ring
    have h1 := three_var (u := (1 - a) / a) (v := (1 - b) / b) (w := (1 - c) / c) (τ := √T)
      (by positivity) (by positivity) (by positivity) (Real.sqrt_nonneg _) (Real.sq_sqrt hT0)
    have h2 : a * b * c * ((1 + (1 - a) / a) * (1 + (1 - b) / b) * (1 + (1 - c) / c)) = 1 := by
      field_simp; ring
    rw [hPT, Real.sqrt_mul (show 0 ≤ a * b * c by positivity) T]
    apply Real.le_sqrt_of_sq_le
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a * b * c)
    calc (√(a * b * c) + √(a * b * c) * √T) ^ 2 = √(a * b * c) ^ 2 * (1 + √T) ^ 2 := by ring
      _ = a * b * c * (1 + √T) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ _ := h3
      _ = tbM * (a * b * c * ((1 + (1 - a) / a) * (1 + (1 - b) / b) * (1 + (1 - c) / c))) := by
          ring
      _ = tbM := by rw [h2, mul_one]

/-- Two level pairs: Cauchy–Schwarz. -/
theorem pair_split {x s : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    √(x * s) + √((1 - x) * (1 - s)) ≤ √tbM := by
  have hM := one_lt_tbM
  have h1 : √(x * s) ≤ (x + s) / 2 := by
    apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (x - s)]⟩
  have h2 : √((1 - x) * (1 - s)) ≤ ((1 - x) + (1 - s)) / 2 := by
    apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (x - s)]⟩
  have h3 : (1 : ℝ) ≤ √tbM := Real.one_le_sqrt.2 hM.le
  linarith

/-- All sixteen labellings of four outcomes by one bit. -/
theorem sixteen {p00 p01 p10 p11 C : ℝ} (h0 : √(p00 + p01 + p10 + p11) ≤ C)
    (s1 : √p00 + √(p01 + p10 + p11) ≤ C) (s2 : √p01 + √(p00 + p10 + p11) ≤ C)
    (s3 : √p10 + √(p00 + p01 + p11) ≤ C) (s4 : √p11 + √(p00 + p01 + p10) ≤ C)
    (t1 : √(p00 + p01) + √(p10 + p11) ≤ C) (t2 : √(p00 + p10) + √(p01 + p11) ≤ C)
    (t3 : √(p00 + p11) + √(p01 + p10) ≤ C) (l00 l01 l10 l11 : Fin 2) :
    √((if l00 = 0 then p00 else 0) + (if l01 = 0 then p01 else 0) + (if l10 = 0 then p10 else 0) +
      (if l11 = 0 then p11 else 0)) +
    √((if l00 = 1 then p00 else 0) + (if l01 = 1 then p01 else 0) + (if l10 = 1 then p10 else 0) +
      (if l11 = 1 then p11 else 0)) ≤ C := by
  fin_cases l00 <;> fin_cases l01 <;> fin_cases l10 <;> fin_cases l11 <;>
    simp <;> linarith

/-- The label step: `H(U) + H(f(U)) ≤ (cross-entropy to p) + 2 log ∑_g √P_g`. -/
theorem label_cost {𝒰 : Type*} [Fintype 𝒰] {m : ℕ} {P p : 𝒰 → ℝ} (hP : IsLaw P)
    (hp : ∀ u, 0 ≤ p u) (hs : ∀ u, 0 < P u → 0 < p u) (f : 𝒰 → Fin m) {M : ℝ}
    (hM : ∑ g, √(pushLaw f p g) ≤ M) :
    entropyBits P + entropyBits (pushLaw f P) ≤
      -(∑ u, P u * Real.log (p u)) / Real.log 2 + 2 * Real.logb 2 M := by
  classical
  obtain ⟨u0, hu0⟩ := exists_pos_of_isLaw hP
  set Sg := ∑ g, √(pushLaw f p g) with hSg
  have hPg : ∀ g, 0 ≤ pushLaw f p g := fun g => pushLaw_nonneg f hp g
  have hPgpos : ∀ u, 0 < P u → 0 < √(pushLaw f p (f u)) := fun u hu =>
    Real.sqrt_pos.2 ((hs u hu).trans_le (le_pushLaw f hp u))
  have hSg0 : 0 < Sg := (hPgpos u0 hu0).trans_le
    (Finset.single_le_sum (f := fun g => √(pushLaw f p g)) (fun g _ => Real.sqrt_nonneg _)
      (mem_univ (f u0)))
  have g1 := gibbs (P := P) (q := fun u => p u / (√(pushLaw f p (f u)) * Sg)) hP
    (fun u => div_nonneg (hp u) (mul_nonneg (Real.sqrt_nonneg _) hSg0.le)) (by
      have h1 : ∑ u, p u / (√(pushLaw f p (f u)) * Sg) =
          ∑ u, p u * (1 / (√(pushLaw f p (f u)) * Sg)) := by
        refine sum_congr rfl fun u _ => by ring
      rw [h1, ← sum_pushLaw_mul f p (fun g => 1 / (√(pushLaw f p g) * Sg))]
      have h2 : ∀ g, pushLaw f p g * (1 / (√(pushLaw f p g) * Sg)) = √(pushLaw f p g) / Sg := by
        intro g
        rcases (hPg g).eq_or_lt with h | h
        · rw [← h]; simp
        · have h3 := Real.mul_self_sqrt (hPg g)
          have h4 := (Real.sqrt_pos.2 h).ne'
          field_simp
          nlinarith
      simp only [h2]
      rw [← Finset.sum_div, ← hSg, div_self hSg0.ne'])
    (fun u hu => div_pos (hs u hu) (mul_pos (hPgpos u hu) hSg0))
  have g2 := gibbs_rv hP f (q := fun g => √(pushLaw f p g) / Sg)
    (fun g => div_nonneg (Real.sqrt_nonneg _) hSg0.le)
    (by rw [← Finset.sum_div, ← hSg, div_self hSg0.ne'])
    (fun u hu => div_pos (hPgpos u hu) hSg0)
  unfold Hr at g2
  have e1 : ∑ u, P u * Real.log (p u / (√(pushLaw f p (f u)) * Sg)) =
      ∑ u, P u * Real.log (p u) - ∑ u, P u * Real.log (√(pushLaw f p (f u))) - Real.log Sg := by
    have : Real.log Sg = ∑ u, P u * Real.log Sg := by rw [← Finset.sum_mul, hP.sum_one, one_mul]
    rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rcases (hP.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div (hs u h).ne' (mul_pos (hPgpos u h) hSg0).ne',
        Real.log_mul (hPgpos u h).ne' hSg0.ne']; ring
  have e2 : ∑ u, P u * Real.log (√(pushLaw f p (f u)) / Sg) =
      ∑ u, P u * Real.log (√(pushLaw f p (f u))) - Real.log Sg := by
    have : Real.log Sg = ∑ u, P u * Real.log Sg := by rw [← Finset.sum_mul, hP.sum_one, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rcases (hP.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div (hPgpos u h).ne' hSg0.ne']; ring
  rw [e1] at g1
  rw [e2] at g2
  have g3 : Real.logb 2 Sg ≤ Real.logb 2 M := Real.logb_le_logb_of_le (by norm_num) hSg0 hM
  have hl := log_two_pos'
  unfold Real.logb at g3 ⊢
  have : entropyBits P + entropyBits (pushLaw f P) ≤
      -(∑ u, P u * Real.log (p u)) / Real.log 2 + 2 * (Real.log Sg / Real.log 2) := by
    refine (add_le_add g1 g2).trans (le_of_eq ?_)
    ring
  linarith

/-- **The one-copy bound.**  For two bits `X`, `Y` and a one-bit label `f`,
`H(X) + H(Y) + H(X+Y) - H(X,Y) - H(f(X,Y)) ≥ -log₂ (2(3+√3)/9)`. -/
theorem one_copy_bound {P : ZMod 2 × ZMod 2 → ℝ} (hP : IsLaw P) (f : ZMod 2 × ZMod 2 → Fin 2) :
    -Real.logb 2 tbM ≤ Hr P Prod.fst + Hr P Prod.snd + Hr P (fun u => u.1 + u.2) -
      entropyBits P - Hr P f := by
  classical
  have hX := pushLaw_isLaw (Prod.fst : ZMod 2 × ZMod 2 → ZMod 2) hP
  have hY := pushLaw_isLaw (Prod.snd : ZMod 2 × ZMod 2 → ZMod 2) hP
  have hZ := pushLaw_isLaw (fun u : ZMod 2 × ZMod 2 => u.1 + u.2) hP
  set α := pushLaw (Prod.fst : ZMod 2 × ZMod 2 → ZMod 2) P with hα
  set β := pushLaw (Prod.snd : ZMod 2 × ZMod 2 → ZMod 2) P with hβ
  set γ := pushLaw (fun u : ZMod 2 × ZMod 2 => u.1 + u.2) P with hγ
  have two : ∀ q : ZMod 2 → ℝ, ∑ x, q x = q 0 + q 1 := fun q => Fin.sum_univ_two q
  have hα1 : α 1 = 1 - α 0 := by have := hX.sum_one; rw [two] at this; linarith
  have hβ1 : β 1 = 1 - β 0 := by have := hY.sum_one; rw [two] at this; linarith
  have hγ1 : γ 1 = 1 - γ 0 := by have := hZ.sum_one; rw [two] at this; linarith
  have a0 := hX.nonneg 0
  have a1 := hX.nonneg 1
  have b0 := hY.nonneg 0
  have b1 := hY.nonneg 1
  have c0 := hZ.nonneg 0
  have c1 := hZ.nonneg 1
  rw [hα1] at a1
  rw [hβ1] at b1
  rw [hγ1] at c1
  let p : ZMod 2 × ZMod 2 → ℝ := fun u => α u.1 * β u.2 * γ (u.1 + u.2)
  have hp : ∀ u, 0 ≤ p u := fun u =>
    mul_nonneg (mul_nonneg (hX.nonneg _) (hY.nonneg _)) (hZ.nonneg _)
  have hpos : ∀ u, 0 < P u → 0 < α u.1 ∧ 0 < β u.2 ∧ 0 < γ (u.1 + u.2) := fun u hu =>
    ⟨lt_of_lt_of_le hu (le_pushLaw Prod.fst hP.nonneg u),
      lt_of_lt_of_le hu (le_pushLaw Prod.snd hP.nonneg u),
      lt_of_lt_of_le hu (le_pushLaw (fun u : ZMod 2 × ZMod 2 => u.1 + u.2) hP.nonneg u)⟩
  have hsum : ∑ g, √(pushLaw f p g) ≤ √tbM := by
    rw [Fin.sum_univ_two]
    have four : ∀ g, pushLaw f p g = (if f (0, 0) = g then p (0, 0) else 0) +
        (if f (0, 1) = g then p (0, 1) else 0) + (if f (1, 0) = g then p (1, 0) else 0) +
        (if f (1, 1) = g then p (1, 1) else 0) := by
      intro g
      unfold pushLaw
      rw [Finset.sum_filter, Fintype.sum_prod_type, two, two, two]
      ring_nf
    rw [four, four]
    have e00 : p (0, 0) = α 0 * β 0 * γ 0 := rfl
    have e01 : p (0, 1) = α 0 * (1 - β 0) * (1 - γ 0) := by rw [← hβ1, ← hγ1]; rfl
    have e10 : p (1, 0) = (1 - α 0) * β 0 * (1 - γ 0) := by rw [← hα1, ← hγ1]; rfl
    have e11 : p (1, 1) = (1 - α 0) * (1 - β 0) * γ 0 := by rw [← hα1, ← hβ1]; rfl
    rw [e00, e01, e10, e11]
    generalize α 0 = a at *
    generalize β 0 = b at *
    generalize γ 0 = c at *
    have a2 : a ≤ 1 := by linarith
    have b2 : b ≤ 1 := by linarith
    have c2 : c ≤ 1 := by linarith
    have hM := one_lt_tbM
    have bc1 : b * c + (1 - b) * (1 - c) ≤ 1 := by nlinarith
    have ac1 : a * c + (1 - a) * (1 - c) ≤ 1 := by nlinarith
    have ab1 : a * b + (1 - a) * (1 - b) ≤ 1 := by nlinarith
    have bc0 : 0 ≤ b * c + (1 - b) * (1 - c) := by positivity
    have ac0 : 0 ≤ a * c + (1 - a) * (1 - c) := by positivity
    have ab0 : 0 ≤ a * b + (1 - a) * (1 - b) := by positivity
    refine sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
    · refine Real.sqrt_le_sqrt (le_trans ?_ hM.le)
      have n1 : 0 ≤ a * b * (1 - c) := by positivity
      have n2 : 0 ≤ a * (1 - b) * c := by positivity
      have n3 : 0 ≤ (1 - a) * b * c := by positivity
      have n4 : 0 ≤ (1 - a) * (1 - b) * (1 - c) := by positivity
      nlinarith
    · exact singleton_triple a0 a2 b0 b2 c0 c2
    · refine le_trans (le_of_eq ?_) (singleton_triple a0 a2 b1 (by linarith) c1 (by linarith))
      congr 2; ring
    · refine le_trans (le_of_eq ?_) (singleton_triple a1 (by linarith) b0 b2 c1 (by linarith))
      congr 2; ring
    · refine le_trans (le_of_eq ?_) (singleton_triple a1 (by linarith) b1 (by linarith) c0 c2)
      congr 2; ring
    · refine le_trans (le_of_eq ?_) (pair_split a0 a2 bc0 bc1)
      congr 2 <;> ring
    · refine le_trans (le_of_eq ?_) (pair_split b0 b2 ac0 ac1)
      congr 2 <;> ring
    · refine le_trans (le_of_eq ?_) (pair_split c0 c2 ab0 ab1)
      congr 2 <;> ring
  have h := label_cost hP hp (fun u hu => mul_pos (mul_pos (hpos u hu).1 (hpos u hu).2.1)
    (hpos u hu).2.2) f hsum
  have hcross : -(∑ u, P u * Real.log (p u)) / Real.log 2 =
      Hr P Prod.fst + Hr P Prod.snd + Hr P (fun u => u.1 + u.2) := by
    rw [Hr_eq, Hr_eq, Hr_eq, ← add_div, ← add_div, ← neg_add, ← neg_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 2
    refine sum_congr rfl fun u _ => ?_
    rcases (hP.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · obtain ⟨h1, h2, h3⟩ := hpos u h
      simp only [p]
      rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  have hlog : 2 * Real.logb 2 √tbM = Real.logb 2 tbM := by
    unfold Real.logb
    rw [Real.log_sqrt (by have := one_lt_tbM; linarith)]; ring
  rw [hcross, hlog] at h
  have : Hr P f = entropyBits (pushLaw f P) := rfl
  linarith

end AffineMemory
