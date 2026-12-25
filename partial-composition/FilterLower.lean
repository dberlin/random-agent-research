module
public import FilterPack
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace PartialComposition
open Finset

/-! ## Section 1: Elementary analytic and combinatorial inequalities -/

/-- `(n / 3)^n ≤ n!` for all `n : ℕ`. -/
private lemma div_three_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hnpos : (0 : ℝ) < n := by positivity
      have hratio : ((n + 1 : ℝ) / n) ^ n ≤ 3 := by
        have h1 : ((n + 1 : ℝ) / n) ^ n = (1 + (1 : ℝ) / n) ^ n := by
          congr 1; field_simp
        rw [h1]
        have h2 := Real.one_add_div_pow_le_exp (m := n) (x := (1 : ℝ)) (by linarith)
        linarith [Real.exp_one_lt_d9]
      rw [Nat.cast_add, Nat.cast_one]
      calc ((n + 1 : ℝ) / 3) ^ (n + 1)
          = ((n + 1 : ℝ) / 3) * (((n + 1 : ℝ) / n) ^ n * ((n : ℝ) / 3) ^ n) := by
              rw [pow_succ']
              congr 1
              rw [← mul_pow]
              congr 1
              field_simp
        _ ≤ ((n + 1 : ℝ) / 3) * (3 * (n.factorial : ℝ)) := by
              gcongr
        _ = ((n + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              ring

/-- Derivative bound implies power bound for functions vanishing at `0`. -/
private lemma abs_le_pow_div_factorial_of_deriv {f g : ℝ → ℝ} {k : ℕ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hf0 : f 0 = 0)
    (hg : ∀ t, |g t| ≤ |t| ^ k / (k.factorial : ℝ)) (x : ℝ) :
    |f x| ≤ |x| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have haux : ∀ {F G : ℝ → ℝ}, (∀ t, HasDerivAt F (G t) t) → F 0 = 0 →
      (∀ t ≥ 0, |G t| ≤ t ^ k / (k.factorial : ℝ)) →
      ∀ y ≥ 0, |F y| ≤ y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro F G hF hF0 hG y hy
    have hpow : ∀ t : ℝ, HasDerivAt (fun s => s ^ (k + 1) / ((k + 1).factorial : ℝ))
        (t ^ k / (k.factorial : ℝ)) t := by
      intro t
      have h1 := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
      convert h1 using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
    have hmono1 : MonotoneOn (fun t => t ^ (k + 1) / ((k + 1).factorial : ℝ) - F t)
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow (k + 1)).div_const _).sub hFcont).continuousOn
      · exact fun t _ => ((hpow t).sub (hF t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt (fun s => s ^ (k + 1) / ((k + 1).factorial : ℝ) - F s)
            (t ^ k / (k.factorial : ℝ) - G t) t := (hpow t).sub (hF t)
        rw [hd.deriv]
        have := (abs_le.mp (hG t (le_of_lt (by simpa using ht)))).2
        linarith
    have hmono2 : MonotoneOn (fun t => t ^ (k + 1) / ((k + 1).factorial : ℝ) + F t)
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow (k + 1)).div_const _).add hFcont).continuousOn
      · exact fun t _ => ((hpow t).add (hF t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt (fun s => s ^ (k + 1) / ((k + 1).factorial : ℝ) + F s)
            (t ^ k / (k.factorial : ℝ) + G t) t := (hpow t).add (hF t)
        rw [hd.deriv]
        have := (abs_le.mp (hG t (le_of_lt (by simpa using ht)))).1
        linarith
    have h1 := hmono1 (Set.mem_Ici.mpr le_rfl) hy hy
    have h2 := hmono2 (Set.mem_Ici.mpr le_rfl) hy hy
    simp only [zero_pow (Nat.succ_ne_zero k), zero_div, hF0, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact haux hf hf0 (fun t ht => by simpa [abs_of_nonneg ht] using hg t) x hx
  · rw [abs_of_nonpos hx]
    have hneg : ∀ t, HasDerivAt (fun s => f (-s)) (-g (-t)) t := by
      intro t
      have h1 := (hf (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h1
    have hres := haux hneg (by simp [hf0]) (fun t ht => by
      rw [abs_neg]
      simpa [abs_neg, abs_of_nonneg ht] using hg (-t)) (-x) (by linarith)
    simpa using hres

/-- Arbitrary-order Taylor remainder for `sin` and `cos`. -/
private lemma sin_cos_taylor_remainder (m : ℕ) :
    (∀ x : ℝ, |Real.cos x - ∑ k ∈ range m, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      |x| ^ (2 * m) / ((2 * m).factorial : ℝ)) ∧
    (∀ x : ℝ, |Real.sin x - ∑ k ∈ range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      ((2 * k + 1).factorial : ℝ)| ≤ |x| ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := by
  induction m with
  | zero =>
    refine ⟨fun x => by simpa using Real.abs_cos_le_one x, fun x => ?_⟩
    simpa using Real.abs_sin_le_abs
  | succ m ih =>
    obtain ⟨ihc, ihs⟩ := ih
    have hcos : ∀ x : ℝ, |Real.cos x - ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        |x| ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
      intro x
      have hd : ∀ t : ℝ, HasDerivAt
          (fun s => Real.cos s - ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ))
          (-(Real.sin t - ∑ k ∈ range m,
            (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) t := by
        intro t
        have hsum : HasDerivAt
            (fun s => ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ))
            (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((2 * k : ℕ) * t ^ (2 * k - 1)) /
              ((2 * k).factorial : ℝ)) t := by
          have := HasDerivAt.fun_sum (u := range (m + 1))
            (A := fun k s => (-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ))
            (A' := fun k => (-1 : ℝ) ^ k * ((2 * k : ℕ) * t ^ (2 * k - 1)) /
              ((2 * k).factorial : ℝ)) (x := t)
            (fun k _ => ((hasDerivAt_pow (2 * k) t).const_mul _).div_const _)
          simpa using this
        convert (Real.hasDerivAt_cos t).sub hsum using 1
        rw [Finset.sum_range_succ']
        simp only [mul_zero, Nat.cast_zero, zero_mul, zero_div, add_zero]
        have hterm : ∀ k ∈ range m,
            (-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) : ℕ) * t ^ (2 * (k + 1) - 1)) /
              ((2 * (k + 1)).factorial : ℝ) =
            -((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
          intro k _
          have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h1, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
          have hne : ((2 * k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        ring
      have h0 : Real.cos 0 - ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) = 0 := by
        rw [Real.cos_zero, Finset.sum_range_succ']
        have hzero : ∀ k ∈ range m,
            (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) = 0 := by
          intro k _
          rw [zero_pow (by omega)]
          simp
        rw [Finset.sum_eq_zero hzero]
        simp
      exact abs_le_pow_div_factorial_of_deriv hd h0 (fun t => by rw [abs_neg]; exact ihs t) x
    refine ⟨hcos, fun x => ?_⟩
    have hd : ∀ t : ℝ, HasDerivAt
        (fun s => Real.sin s - ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        (Real.cos t - ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
      intro t
      have hsum : HasDerivAt
          (fun s => ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
          (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) * t ^ (2 * k)) /
            ((2 * k + 1).factorial : ℝ)) t := by
        have := HasDerivAt.fun_sum (u := range (m + 1))
          (A := fun k s => (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
          (A' := fun k => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) * t ^ (2 * k)) /
            ((2 * k + 1).factorial : ℝ)) (x := t)
          (fun k _ => by
            simpa [Nat.add_sub_cancel] using ((hasDerivAt_pow (2 * k + 1) t).const_mul _).div_const _)
        simpa using this
      convert (Real.hasDerivAt_sin t).sub hsum using 1
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h0 : Real.sin 0 - ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) = 0 := by
      rw [Real.sin_zero]
      have hzero : ∀ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) = 0 := by
        intro k _
        rw [zero_pow (by omega)]
        simp
      rw [Finset.sum_eq_zero hzero, sub_zero]
    exact abs_le_pow_div_factorial_of_deriv hd h0 hcos x

/-- Lower bound on the central binomial probability `centralBinom ℓ / 4^ℓ`. -/
private lemma centralBinom_div_four_pow_ge (ℓ : ℕ) :
    1 / (2 * Real.sqrt ((ℓ : ℝ) + 1)) ≤ (Nat.centralBinom ℓ : ℝ) / (4 : ℝ) ^ ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0; norm_num
  · have hge : ∀ k : ℕ, 1 ≤ k → 1 / (2 * Real.sqrt (k : ℝ)) ≤
        (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num [Nat.centralBinom]
        · have hk1 : 1 ≤ k := by omega
          have ih' := ih hk1
          have hrec : (Nat.centralBinom (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
              ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) *
                ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) := by
            have hnat := Nat.succ_mul_centralBinom_succ k
            have hr : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
                2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
              exact_mod_cast hnat
            have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
            rw [pow_succ]
            field_simp at hr ⊢
            push_cast at hr
            linarith
          rw [hrec]
          have hstep : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
              ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * (1 / (2 * Real.sqrt (k : ℝ))) := by
            have hkpos : (0 : ℝ) < k := by positivity
            have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            push_cast
            rw [div_mul_div_comm, mul_one,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : (1 * (2 * ((k : ℝ) + 1) * (2 * Real.sqrt k))) ^ 2 ≤
                ((2 * (k : ℝ) + 1) * (2 * Real.sqrt ((k : ℝ) + 1))) ^ 2 := by
              rw [one_mul, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt hkpos.le, Real.sq_sqrt hk1pos.le]
              nlinarith
            exact le_of_sq_le_sq hsq (by positivity)
          exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by positivity))
    have h1 := hge ℓ (by omega)
    have h2 : 1 / (2 * Real.sqrt ((ℓ : ℝ) + 1)) ≤ 1 / (2 * Real.sqrt (ℓ : ℝ)) := by
      have hpos : (0 : ℝ) < ℓ := by positivity
      gcongr
      linarith
    exact h2.trans h1

/-- Hoeffding MGF bound for a `{-1, 1}`-valued variable of mean `β ∈ [-1, 1]`. -/
private lemma hoeffding_mgf {β : ℝ} (hβ : |β| ≤ 1) (t : ℝ) :
    Real.cosh t - β * Real.sinh t ≤ Real.exp (-t * β + t ^ 2 / 2) := by
  have hβ1 : -1 ≤ β ∧ β ≤ 1 := abs_le.mp hβ
  by_cases h1 : β = 1
  · subst h1
    have hcs : Real.cosh t - 1 * Real.sinh t = Real.exp (-t) := by
      rw [one_mul, Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcs]
    exact Real.exp_le_exp.mpr (by nlinarith)
  by_cases hm1 : β = -1
  · subst hm1
    have hcs : Real.cosh t - (-1) * Real.sinh t = Real.exp t := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcs]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlt1 : β < 1 := lt_of_le_of_ne hβ1.2 h1
  have hgt1 : -1 < β := lt_of_le_of_ne hβ1.1 (Ne.symm hm1)
  have hpos : ∀ s : ℝ, 0 < Real.cosh s - β * Real.sinh s := by
    intro s
    have hcs : Real.cosh s - β * Real.sinh s =
        ((1 - β) / 2) * Real.exp s + ((1 + β) / 2) * Real.exp (-s) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcs]
    have ha : 0 < (1 - β) / 2 := by linarith
    have hb : 0 < (1 + β) / 2 := by linarith
    positivity
  let φ : ℝ → ℝ := fun s => Real.cosh s - β * Real.sinh s
  let φ' : ℝ → ℝ := fun s => Real.sinh s - β * Real.cosh s
  let g : ℝ → ℝ := fun s => Real.log (φ s) + s * β - s ^ 2 / 2
  let g' : ℝ → ℝ := fun s => φ' s / φ s + β - s
  have hφ : ∀ s, HasDerivAt φ (φ' s) s := fun s =>
    (Real.hasDerivAt_cosh s).sub ((Real.hasDerivAt_sinh s).const_mul β)
  have hφ' : ∀ s, HasDerivAt φ' (φ s) s := fun s =>
    (Real.hasDerivAt_sinh s).sub ((Real.hasDerivAt_cosh s).const_mul β)
  have hg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have h1 := (hφ s).log (hpos s).ne'
    have h2 : HasDerivAt (fun u => u * β) β s := by simpa using (hasDerivAt_id s).mul_const β
    have h3 : HasDerivAt (fun u => u ^ 2 / 2) s s := by
      simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 s).div_const 2
    exact (h1.add h2).sub h3
  have hg' : ∀ s, HasDerivAt g' ((1 - β ^ 2) / (φ s) ^ 2 - 1) s := by
    intro s
    have h1 := (hφ' s).div (hφ s) (hpos s).ne'
    have h2 := (h1.add_const β).sub (hasDerivAt_id s)
    have hid : φ s * φ s - φ' s * φ' s = 1 - β ^ 2 := by
      dsimp only [φ, φ']
      have := Real.cosh_sq_sub_sinh_sq s
      nlinarith
    have hval : (φ s * φ s - φ' s * φ' s) / (φ s) ^ 2 - 1 = (1 - β ^ 2) / (φ s) ^ 2 - 1 := by
      rw [hid]
    simpa [g', Pi.sub_def, Pi.div_def, hval] using h2
  have hg''_nonpos : ∀ s, (1 - β ^ 2) / (φ s) ^ 2 - 1 ≤ 0 := by
    intro s
    rw [sub_nonpos, div_le_one (sq_pos_of_pos (hpos s))]
    have hid : (φ s) ^ 2 - (φ' s) ^ 2 = 1 - β ^ 2 := by
      dsimp only [φ, φ']
      have := Real.cosh_sq_sub_sinh_sq s
      nlinarith
    nlinarith [sq_nonneg (φ' s)]
  have hg'_anti : Antitone g' :=
    antitone_of_deriv_nonpos (fun s => (hg' s).differentiableAt)
      (fun s => by rw [(hg' s).deriv]; exact hg''_nonpos s)
  have hg'0 : g' 0 = 0 := by simp [g', φ, φ']
  have hg0 : g 0 = 0 := by simp [g, φ]
  have hgt_nonpos : g t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn
          (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg s).deriv, ← hg'0]
            exact hg'_anti (le_of_lt (by simpa using hs)))
      simpa [hg0] using hanti (Set.mem_Ici.mpr le_rfl) ht ht
    · have hmono : MonotoneOn g (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn
          (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg s).deriv, ← hg'0]
            exact hg'_anti (le_of_lt (by simpa using hs)))
      simpa [hg0] using hmono ht (Set.mem_Iic.mpr le_rfl) ht
  have hlog : Real.log (φ t) ≤ -t * β + t ^ 2 / 2 := by
    dsimp only [g] at hgt_nonpos; linarith
  calc φ t = Real.exp (Real.log (φ t)) := (Real.exp_log (hpos t)).symm
    _ ≤ Real.exp (-t * β + t ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- `(t + 2) * 2^(-t) ≤ 2` for all `t ≥ 0`. -/
private lemma add_two_mul_two_rpow_neg_le {t : ℝ} (ht : 0 ≤ t) :
    (t + 2) * (2 : ℝ) ^ (-t) ≤ 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  rw [Real.rpow_neg (by norm_num), mul_inv_le_iff₀ h2pos]
  have hexp : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hexp]
  have h1 := Real.add_one_le_exp (t * Real.log 2)
  have hlog := Real.log_two_gt_d9
  nlinarith

/-- `(B + 1)^2 ≤ 5 * 2^B` for all `B ≥ 0`. -/
private lemma sq_add_one_le_five_mul_two_rpow {B : ℝ} (hB : 0 ≤ B) :
    (B + 1) ^ 2 ≤ 5 * (2 : ℝ) ^ B := by
  have hexp : (2 : ℝ) ^ B = Real.exp (B * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hexp]
  have hlog := Real.log_two_gt_d9
  have hx : 0 ≤ B * Real.log 2 := by nlinarith
  have h2 := Real.sum_le_exp_of_nonneg hx 3
  have h2' : 1 + B * Real.log 2 + (B * Real.log 2) ^ 2 / 2 ≤ Real.exp (B * Real.log 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using h2
  have hsq : (0.6931471803 * B) ^ 2 ≤ (B * Real.log 2) ^ 2 := by
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  nlinarith

/-! ## Section 2: Discrete moment test on the sign plateaus -/

/-- The power series `S(z) = ∑' a, (-1)^a * centralBinom a / 4^a * z^a` satisfies
`(1 + z) * S(z)^2 = 1` for `‖z‖ ≤ 1/2`. -/
private lemma inv_sqrt_series_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    let c : ℕ → ℂ := fun a => ((-1 : ℂ) ^ a * (Nat.centralBinom a : ℂ)) / (4 : ℂ) ^ a
    (1 + z) * (∑' a, c a * z ^ a) ^ 2 = 1 := by
  intro c
  have hc_norm : ∀ a : ℕ, ‖c a‖ ≤ 1 := by
    intro a
    dsimp only [c]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.centralBinom_le_four_pow a)
  have hc_rec : ∀ a : ℕ, ((a + 1 : ℕ) : ℂ) * c (a + 1) + (a : ℂ) * c a = -(1 / 2 : ℂ) * c a := by
    intro a
    dsimp only [c]
    have hnat : ((a + 1 : ℕ) : ℂ) * (Nat.centralBinom (a + 1) : ℂ) =
        2 * (2 * (a : ℂ) + 1) * (Nat.centralBinom a : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ a
    rw [pow_succ, pow_succ]
    have h4 : (4 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    field_simp
    calc (-(↑(a + 1) * ↑(a + 1).centralBinom) + 4 * ↑a * ↑a.centralBinom) * 2
        = -2 * (((a + 1 : ℕ) : ℂ) * (Nat.centralBinom (a + 1) : ℂ)) +
          8 * (a : ℂ) * (Nat.centralBinom a : ℂ) := by ring
      _ = -2 * (2 * (2 * (a : ℂ) + 1) * (Nat.centralBinom a : ℂ)) +
          8 * (a : ℂ) * (Nat.centralBinom a : ℂ) := by rw [hnat]
      _ = -(4 * (Nat.centralBinom a : ℂ)) := by ring
  let f : ℝ → ℂ := fun t => ∑' a, c a * ((t : ℂ) * z) ^ a
  let g : ℝ → ℂ := fun t => ∑' a, ((a + 1 : ℕ) : ℂ) * c (a + 1) * z ^ (a + 1) * (t : ℂ) ^ a
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    have hmem : ∀ s ∈ Metric.ball t (1 / 4), ‖(s : ℂ)‖ ≤ 5 / 4 := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_lt_iff.mp hs
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hbound : ∀ a : ℕ, ∀ s ∈ Metric.ball t (1 / 4),
        ‖((a : ℂ) * c a * z ^ a) * (s : ℂ) ^ (a - 1)‖ ≤
          (a : ℝ) * (5 / 8 : ℝ) ^ (a - 1) := by
      intro a s hs
      by_cases ha : a = 0
      · subst ha; simp
      · have h1 := hmem s hs
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
        have hza : ‖z‖ ^ a ≤ (1 / 2 : ℝ) ^ a := pow_le_pow_left₀ (norm_nonneg z) hz a
        have hsa : ‖(s : ℂ)‖ ^ (a - 1) ≤ (5 / 4 : ℝ) ^ (a - 1) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 (a - 1)
        calc (a : ℝ) * ‖c a‖ * ‖z‖ ^ a * ‖(s : ℂ)‖ ^ (a - 1)
            ≤ (a : ℝ) * 1 * (1 / 2 : ℝ) ^ a * (5 / 4 : ℝ) ^ (a - 1) := by gcongr; exact hc_norm a
          _ ≤ (a : ℝ) * (5 / 8 : ℝ) ^ (a - 1) := by
              have ha1 : a = (a - 1) + 1 := by omega
              have hpow : (1 / 2 : ℝ) ^ a * (5 / 4 : ℝ) ^ (a - 1) =
                  (1 / 2 : ℝ) * (5 / 8 : ℝ) ^ (a - 1) := by
                have h2a : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) := by
                  conv_lhs => rw [ha1, pow_succ]
                rw [h2a, show (5 / 8 : ℝ) = (1 / 2) * (5 / 4) by norm_num, mul_pow]
                ring
              rw [mul_one, mul_assoc, hpow]
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 5 / 8 by norm_num) (a - 1)]
    have hsum_u : Summable (fun a : ℕ => (a : ℝ) * (5 / 8 : ℝ) ^ (a - 1)) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (5 / 8 : ℝ))
        (by norm_num)
      refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
        (h1.mul_left (8 / 5 : ℝ))
      by_cases ha : a = 0
      · subst ha; simp
      · have ha1 : a = (a - 1) + 1 := by omega
        have hpow : (5 / 8 : ℝ) ^ a = (5 / 8 : ℝ) ^ (a - 1) * (5 / 8 : ℝ) := by
          conv_lhs => rw [ha1, pow_succ]
        simp only [pow_one, hpow]
        linarith
    have hsum_t : Summable (fun a : ℕ => c a * ((t : ℂ) * z) ^ a) := by
      refine Summable.of_norm_bounded (g := fun a : ℕ => (5 / 8 : ℝ) ^ a)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun a => ?_)
      rw [norm_mul, norm_pow, norm_mul]
      have ht54 : ‖(t : ℂ)‖ ≤ 5 / 4 := hmem t (Metric.mem_ball_self (by norm_num))
      calc ‖c a‖ * (‖(t : ℂ)‖ * ‖z‖) ^ a
          ≤ 1 * ((5 / 4 : ℝ) * (1 / 2 : ℝ)) ^ a := by
            gcongr
            exact hc_norm a
        _ = (5 / 8 : ℝ) ^ a := by norm_num
    have hterm : ∀ a : ℕ, ∀ s ∈ Metric.ball t (1 / 4),
        HasDerivAt (fun u : ℝ => c a * ((u : ℂ) * z) ^ a)
          (((a : ℂ) * c a * z ^ a) * (s : ℂ) ^ (a - 1)) s := by
      intro a s _
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ a) ((a : ℂ) * (s : ℂ) ^ (a - 1)) s := by
        simpa using (hasDerivAt_pow a (s : ℂ)).comp_ofReal
      have h2 := h1.const_mul (c a * z ^ a)
      convert h2 using 1
      · funext u; rw [mul_pow]; ring
      · ring
    have hres := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
      (u := fun a : ℕ => (a : ℝ) * (5 / 8 : ℝ) ^ (a - 1))
      hsum_u Metric.isOpen_ball (convex_ball t (1 / 4)).isPreconnected
      hterm hbound (Metric.mem_ball_self (by norm_num)) hsum_t (Metric.mem_ball_self (by norm_num))
    convert hres using 1
    have hsum_deriv : Summable (fun a : ℕ => ((a : ℂ) * c a * z ^ a) * (t : ℂ) ^ (a - 1)) :=
      Summable.of_norm_bounded hsum_u (fun a => hbound a t (Metric.mem_ball_self (by norm_num)))
    rw [hsum_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    rfl
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * (1 + (t : ℂ) * z) * g t = -z * f t := by
    intro t ht
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    have hsg : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℂ) * c (a + 1) * z ^ (a + 1) * (t : ℂ) ^ a) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (1 / 2 : ℝ)) (by norm_num)
      have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      refine Summable.of_norm_bounded (g := fun a : ℕ => ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a)
        ((h1.add h2).congr (fun a => by simp; ring)) (fun a => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      calc ((a + 1 : ℕ) : ℝ) * ‖c (a + 1)‖ * ‖z‖ ^ (a + 1) * ‖(t : ℂ)‖ ^ a
          ≤ ((a : ℝ) + 1) * 1 * (1 / 2 : ℝ) ^ (a + 1) * 1 ^ a := by
            push_cast
            gcongr
            exact hc_norm (a + 1)
        _ ≤ ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a := by
            rw [one_pow, mul_one, mul_one, pow_succ]
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) a]
    have hsf : Summable (fun a : ℕ => c a * ((t : ℂ) * z) ^ a) := by
      refine Summable.of_norm_bounded (g := fun a : ℕ => (1 / 2 : ℝ) ^ a)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun a => ?_)
      rw [norm_mul, norm_pow, norm_mul]
      calc ‖c a‖ * (‖(t : ℂ)‖ * ‖z‖) ^ a ≤ 1 * (1 * (1 / 2 : ℝ)) ^ a := by
            gcongr
            exact hc_norm a
        _ = (1 / 2 : ℝ) ^ a := by norm_num
    have hs_shift : Summable (fun a : ℕ => (a : ℂ) * c a * z ^ (a + 1) * (t : ℂ) ^ a) := by
      rw [← summable_nat_add_iff 1]
      convert hsg.mul_left ((t : ℂ) * z) using 1
      funext a; rw [pow_succ, pow_succ]; ring
    have hshift : ((t : ℂ) * z) * g t =
        ∑' a : ℕ, (a : ℂ) * c a * z ^ (a + 1) * (t : ℂ) ^ a := by
      rw [← tsum_mul_left]
      symm
      rw [hs_shift.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      congr 1; funext a; rw [pow_succ, pow_succ]; ring
    have hsum_add : g t + ((t : ℂ) * z) * g t =
        ∑' a : ℕ, (((a + 1 : ℕ) : ℂ) * c (a + 1) + (a : ℂ) * c a) * z ^ (a + 1) * (t : ℂ) ^ a := by
      rw [hshift, ← hsg.tsum_add hs_shift]
      congr 1; funext a; ring
    calc 2 * (1 + (t : ℂ) * z) * g t
        = 2 * (g t + ((t : ℂ) * z) * g t) := by ring
      _ = 2 * ∑' a : ℕ, (-(1 / 2 : ℂ) * c a) * z ^ (a + 1) * (t : ℂ) ^ a := by
          rw [hsum_add]; congr 1; congr 1; funext a; rw [hc_rec a]
      _ = ∑' a : ℕ, (-z) * (c a * ((t : ℂ) * z) ^ a) := by
          rw [← tsum_mul_left]; congr 1; funext a; rw [pow_succ, mul_pow]; ring
      _ = -z * f t := tsum_mul_left
  let F : ℝ → ℂ := fun t => (1 + (t : ℂ) * z) * (f t) ^ 2
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * z) z t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      simpa using this.const_add (1 : ℂ)
    have h2 : HasDerivAt (fun u : ℝ => (f u) ^ 2) (2 * f t * g t) t := by
      have := (hderiv t ht).mul (hderiv t ht)
      convert this using 1
      · funext u; change f u ^ 2 = f u * f u; ring
      · ring
    have h3 := h1.mul h2
    convert h3 using 1
    have ho := hode t ht
    linear_combination -f t * ho
  have hF_const : F 1 = F 0 := by
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd := (hF_deriv t ht).hasDerivWithinAt (s := Set.Icc 0 1)
        have hf := hd.hasFDerivWithinAt
        rw [hf.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)]
        simp)
      (Set.right_mem_Icc.mpr (by norm_num)) (Set.left_mem_Icc.mpr (by norm_num))
  have hF0 : F 0 = 1 := by
    have hf0 : f 0 = 1 := by
      dsimp only [f]
      rw [tsum_eq_single 0]
      · simp [c]
      · intro a ha; simp [zero_pow ha]
    simp [F, hf0]
  have hF1 : F 1 = (1 + z) * (∑' a, c a * z ^ a) ^ 2 := by
    simp [F, f]
  rw [← hF1, hF_const, hF0]

/-- Sum of `M`-th roots of unity raised to an integer power `m`. -/
private lemma sum_roots_of_unity {M : ℕ} (hM : 0 < M) (m : ℤ) :
    (∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (M : ℂ))) =
      if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hsum : (∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (M : ℂ))) =
      ∑ j ∈ range M, ζ ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (M : ℂ)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have harg : 2 * Real.pi * Complex.I * ((M : ℤ) * k : ℤ) / (M : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have hmk : (m : ℂ) = (M : ℂ) * (k : ℂ) := by
        have h2 : 2 * Real.pi * Complex.I * (m : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
          exact (div_eq_iff hMne).mp hk
        apply mul_left_cancel₀ hpi
        linear_combination h2
      have hm_int : m = (M : ℤ) * k := by exact_mod_cast hmk
      exact hdvd ⟨k, hm_int⟩
    have hζM : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-- `(5 + 4 cos θ)^k` is a trigonometric polynomial with frequencies in `[-k, k]`. -/
private lemma five_add_four_cos_pow_trig (k : ℕ) :
    ∃ α : ℤ → ℂ, ∀ θ : ℝ,
      ((5 + 4 * Real.cos θ : ℝ) : ℂ) ^ k =
        ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), α m * Complex.exp ((m : ℂ) * θ * Complex.I) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun θ => by simp⟩
  | succ k ih =>
    obtain ⟨α, hα⟩ := ih
    let α' : ℤ → ℂ := fun m =>
      (if m ∈ Icc (-(k : ℤ)) k then 5 * α m else 0) +
      (if m - 1 ∈ Icc (-(k : ℤ)) k then 2 * α (m - 1) else 0) +
      (if m + 1 ∈ Icc (-(k : ℤ)) k then 2 * α (m + 1) else 0)
    refine ⟨α', fun θ => ?_⟩
    have hcos : ((5 + 4 * Real.cos θ : ℝ) : ℂ) =
        5 + 2 * Complex.exp (θ * Complex.I) + 2 * Complex.exp (-(θ * Complex.I)) := by
      push_cast
      rw [Complex.cos]
      ring_nf
    rw [pow_succ, hα θ, hcos]
    have hS' : ∀ (a : ℂ) (d : ℤ), |d| ≤ 1 →
        (∑ m ∈ Icc (-(k : ℤ)) k, α m * Complex.exp ((m : ℂ) * θ * Complex.I)) *
          (a * Complex.exp ((d : ℂ) * θ * Complex.I)) =
        ∑ m ∈ Icc (-(k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ),
          (if m - d ∈ Icc (-(k : ℤ)) k then a * α (m - d) else 0) *
            Complex.exp ((m : ℂ) * θ * Complex.I) := by
      intro a d hd
      rw [Finset.sum_mul]
      have hfilt : (∑ m ∈ Icc (-(k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ),
          (if m - d ∈ Icc (-(k : ℤ)) k then a * α (m - d) else 0) *
            Complex.exp ((m : ℂ) * θ * Complex.I)) =
          ∑ m ∈ (Icc (-(k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ)).filter (fun m => m - d ∈ Icc (-(k : ℤ)) k),
            a * α (m - d) * Complex.exp ((m : ℂ) * θ * Complex.I) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun m _ => m + d) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_filter, mem_Icc]
        rw [mem_Icc] at hm
        have hd' := abs_le.mp hd
        refine ⟨⟨by omega, by omega⟩, by simpa using hm⟩
      · intro m₁ _ m₂ _ h; omega
      · intro m hm
        rw [mem_filter] at hm
        exact ⟨m - d, hm.2, by omega⟩
      · intro m _
        rw [add_sub_cancel_right]
        push_cast
        have hexp : Complex.exp ((m : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I) =
            Complex.exp (((m : ℂ) + (d : ℂ)) * θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc α m * Complex.exp ((m : ℂ) * θ * Complex.I) * (a * Complex.exp ((d : ℂ) * θ * Complex.I))
            = a * α m * (Complex.exp ((m : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I)) := by ring
          _ = a * α m * Complex.exp (((m : ℂ) + (d : ℂ)) * θ * Complex.I) := by rw [hexp]
    have h0 := hS' 5 0 (by norm_num)
    have h1 := hS' 2 1 (by norm_num)
    have hm1 := hS' 2 (-1) (by norm_num)
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero] at h0
    simp only [Int.cast_one, one_mul] at h1
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at hm1
    rw [mul_add, mul_add, h0, h1, hm1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [α']
    ring

/-- Orthogonality of `cos(ℓ θ_j)` against `t(θ_j)^(2k)` for `k < ℓ` on `2ℓ + 2` roots of unity. -/
private lemma moment_trig_orthog {ℓ k : ℕ} (hk : k < ℓ) :
    let M : ℕ := 2 * ℓ + 2
    let θ : Fin M → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (M : ℝ)
    let t : Fin M → ℝ := fun j => Real.sqrt (5 + 4 * Real.cos (θ j)) / 3
    ∑ j : Fin M, Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) = 0 := by
  intro M θ t
  have hMpos : 0 < M := by omega
  suffices hC : (∑ j : Fin M, ((Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) : ℝ) : ℂ)) = 0 by
    have := congrArg Complex.re hC
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at this
    exact this
  obtain ⟨α, hα⟩ := five_add_four_cos_pow_trig k
  have ht2k : ∀ j : Fin M, ((t j : ℂ) ^ (2 * k)) =
      ((9 : ℂ) ^ k)⁻¹ * ((5 + 4 * Real.cos (θ j) : ℝ) : ℂ) ^ k := by
    intro j
    have hsq : (t j) ^ 2 = (5 + 4 * Real.cos (θ j)) / 9 := by
      dsimp only [t]
      have hnn : 0 ≤ 5 + 4 * Real.cos (θ j) := by linarith [Real.neg_one_le_cos (θ j)]
      rw [div_pow, Real.sq_sqrt hnn]; norm_num
    have hpow : (t j) ^ (2 * k) = ((t j) ^ 2) ^ k := by rw [pow_mul]
    rw [← Complex.ofReal_pow, hpow, hsq, div_pow, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_pow]
    push_cast
    ring
  have hcos_exp : ∀ j : Fin M, (Real.cos ((ℓ : ℝ) * θ j) : ℂ) =
      (Complex.exp ((ℓ : ℂ) * θ j * Complex.I) + Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2 := by
    intro j
    rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cos]
    congr 1; ring_nf
  have hrew : (∑ j : Fin M, ((Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) : ℝ) : ℂ)) =
      ((9 : ℂ) ^ k)⁻¹ * ∑ m ∈ Icc (-(k : ℤ)) k,
        ∑ j : Fin M, α m * Complex.exp ((m : ℂ) * θ j * Complex.I) *
          ((Complex.exp ((ℓ : ℂ) * θ j * Complex.I) +
            Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2) := by
    calc (∑ j : Fin M, ((Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) : ℝ) : ℂ))
        = ∑ j : Fin M, ((9 : ℂ) ^ k)⁻¹ *
            ((∑ m ∈ Icc (-(k : ℤ)) k, α m * Complex.exp ((m : ℂ) * θ j * Complex.I)) *
              ((Complex.exp ((ℓ : ℂ) * θ j * Complex.I) +
                Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ht2k j, hα (θ j), hcos_exp j]
          ring
      _ = ((9 : ℂ) ^ k)⁻¹ * ∑ j : Fin M,
            ∑ m ∈ Icc (-(k : ℤ)) k, α m * Complex.exp ((m : ℂ) * θ j * Complex.I) *
              ((Complex.exp ((ℓ : ℂ) * θ j * Complex.I) +
                Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2) := by
          rw [← Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      _ = _ := by rw [Finset.sum_comm]
  rw [hrew]
  have hinner : ∀ m ∈ Icc (-(k : ℤ)) k,
      ∑ j : Fin M, α m * Complex.exp ((m : ℂ) * θ j * Complex.I) *
        ((Complex.exp ((ℓ : ℂ) * θ j * Complex.I) +
          Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2) = 0 := by
    intro m hm
    rw [mem_Icc] at hm
    have hsplit : ∀ j : Fin M,
        α m * Complex.exp ((m : ℂ) * θ j * Complex.I) *
          ((Complex.exp ((ℓ : ℂ) * θ j * Complex.I) +
            Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2) =
        (α m / 2) * (Complex.exp (2 * Real.pi * Complex.I * ((m + ℓ : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * ((m - ℓ : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))) := by
      intro j
      have e1 : Complex.exp ((m : ℂ) * θ j * Complex.I) * Complex.exp ((ℓ : ℂ) * θ j * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * ((m + ℓ : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
      have e2 : Complex.exp ((m : ℂ) * θ j * Complex.I) * Complex.exp (-(ℓ : ℂ) * θ j * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * ((m - ℓ : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
      linear_combination (α m / 2) * e1 + (α m / 2) * e2
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, sum_roots_of_unity hMpos]
    have hnd1 : ¬((M : ℤ) ∣ (m + ℓ : ℤ)) := by
      intro ⟨q, hq⟩
      have h1 : 0 < m + (ℓ : ℤ) := by omega
      have h2 : m + (ℓ : ℤ) < (M : ℤ) := by omega
      have hq1 : 1 ≤ q := by nlinarith
      nlinarith
    have hnd2 : ¬((M : ℤ) ∣ (m - ℓ : ℤ)) := by
      intro ⟨q, hq⟩
      have h1 : -(M : ℤ) < m - (ℓ : ℤ) := by omega
      have h2 : m - (ℓ : ℤ) < 0 := by omega
      have hq1 : q ≤ -1 := by nlinarith
      nlinarith
    simp [hnd1, hnd2]
  rw [Finset.sum_eq_zero hinner, mul_zero]

/-- Lower bound on the bias numerator `∑ j, (-1)^ℓ cos(ℓ θ_j) / t(θ_j)` on `2ℓ + 2` roots of unity. -/
private lemma moment_inv_t_sum_ge (ℓ : ℕ) :
    let M : ℕ := 2 * ℓ + 2
    let θ : Fin M → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (M : ℝ)
    let t : Fin M → ℝ := fun j => Real.sqrt (5 + 4 * Real.cos (θ j)) / 3
    (3 / 2 : ℝ) * (M : ℝ) * ((Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ) ≤
      ∑ j : Fin M, (-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j := by
  intro M θ t
  have hMpos : 0 < M := by omega
  have ht_pos : ∀ j : Fin M, 0 < t j := by
    intro j; dsimp only [t]
    have h1 : (1 : ℝ) ≤ 5 + 4 * Real.cos (θ j) := by linarith [Real.neg_one_le_cos (θ j)]
    have h2 : 0 < Real.sqrt (5 + 4 * Real.cos (θ j)) := Real.sqrt_pos.mpr (by linarith)
    linarith
  let c : ℕ → ℂ := fun a => ((-1 : ℂ) ^ a * (Nat.centralBinom a : ℂ)) / (4 : ℂ) ^ a
  let cR : ℕ → ℝ := fun a => (Nat.centralBinom a : ℝ) / (8 : ℝ) ^ a
  have hc_norm : ∀ a, ‖c a‖ ≤ 1 := by
    intro a
    dsimp only [c]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.centralBinom_le_four_pow a)
  have hinv_t : ∀ j : Fin M, ((t j)⁻¹ : ℂ) =
      (3 / 2 : ℂ) * ∑' p : ℕ × ℕ,
        ((-1 : ℂ) ^ (p.1 + p.2) * (cR p.1 : ℂ) * (cR p.2 : ℂ)) *
          Complex.exp (((p.1 : ℤ) - (p.2 : ℤ) : ℂ) * θ j * Complex.I) := by
    intro j
    let z : ℂ := Complex.exp ((θ j : ℂ) * Complex.I) / 2
    have hz_norm : ‖z‖ = 1 / 2 := by
      dsimp only [z]
      rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
    have hsq := inv_sqrt_series_sq (z := z) hz_norm.le
    let S : ℂ := ∑' a, c a * z ^ a
    have hS_norm_sq : ‖S‖ ^ 2 = ‖1 + z‖⁻¹ := by
      have h1 : ‖(1 + z) * S ^ 2‖ = 1 := by rw [hsq]; simp
      rw [norm_mul, norm_pow] at h1
      have h1z : ‖1 + z‖ ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; norm_num at h1
      exact eq_inv_of_mul_eq_one_right (by linarith)
    have h1z_eq : ‖1 + z‖ = (3 / 2 : ℝ) * t j := by
      have hre : (1 + z).re = 1 + Real.cos (θ j) / 2 := by
        dsimp only [z]; simp [Complex.exp_ofReal_mul_I_re]
      have him : (1 + z).im = Real.sin (θ j) / 2 := by
        dsimp only [z]; simp [Complex.exp_ofReal_mul_I_im]
      have hnsq : ‖1 + z‖ ^ 2 = ((3 / 2 : ℝ) * t j) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        dsimp only [t]
        have hnn : 0 ≤ 5 + 4 * Real.cos (θ j) := by linarith [Real.neg_one_le_cos (θ j)]
        have hsc := Real.sin_sq_add_cos_sq (θ j)
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hnn]
        nlinarith
      nlinarith [norm_nonneg (1 + z), ht_pos j]
    have hconj : starRingEnd ℂ S = ∑' b, c b * (starRingEnd ℂ z) ^ b := by
      dsimp only [S]
      rw [Complex.conj_tsum]
      congr 1; funext b
      rw [map_mul, map_pow]
      have hc_real : starRingEnd ℂ (c b) = c b := by
        dsimp only [c]; simp [map_div₀, map_pow, map_ofNat]
      rw [hc_real]
    have hmul_S : S * starRingEnd ℂ S = ((‖1 + z‖⁻¹ : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hS_norm_sq]
    have hs1 : Summable (fun a : ℕ => ‖c a * z ^ a‖) := by
      refine Summable.of_nonneg_of_le (fun a => norm_nonneg _) (fun a => ?_)
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rw [norm_mul, norm_pow, hz_norm]
      calc ‖c a‖ * (1 / 2 : ℝ) ^ a ≤ 1 * (1 / 2 : ℝ) ^ a := by gcongr; exact hc_norm a
        _ = (1 / 2 : ℝ) ^ a := one_mul _
    have hs2 : Summable (fun b : ℕ => ‖c b * (starRingEnd ℂ z) ^ b‖) := by
      refine Summable.of_nonneg_of_le (fun b => norm_nonneg _) (fun b => ?_)
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rw [norm_mul, norm_pow, RCLike.norm_conj, hz_norm]
      calc ‖c b‖ * (1 / 2 : ℝ) ^ b ≤ 1 * (1 / 2 : ℝ) ^ b := by gcongr; exact hc_norm b
        _ = (1 / 2 : ℝ) ^ b := one_mul _
    have hprod : S * starRingEnd ℂ S =
        ∑' p : ℕ × ℕ, (c p.1 * z ^ p.1) * (c p.2 * (starRingEnd ℂ z) ^ p.2) := by
      rw [hconj]; exact tsum_mul_tsum_of_summable_norm hs1 hs2
    have hterm_eq : ∀ p : ℕ × ℕ,
        (c p.1 * z ^ p.1) * (c p.2 * (starRingEnd ℂ z) ^ p.2) =
        ((-1 : ℂ) ^ (p.1 + p.2) * (cR p.1 : ℂ) * (cR p.2 : ℂ)) *
          Complex.exp (((p.1 : ℤ) - (p.2 : ℤ) : ℂ) * θ j * Complex.I) := by
      rintro ⟨a, b⟩
      have hcz : starRingEnd ℂ z = Complex.exp (-((θ j : ℂ) * Complex.I)) / 2 := by
        dsimp only [z]; rw [map_div₀, map_ofNat, ← Complex.exp_conj]; simp
      have hz_pow : z ^ a = Complex.exp ((a : ℂ) * θ j * Complex.I) / (2 : ℂ) ^ a := by
        dsimp only [z]; rw [div_pow, ← Complex.exp_nat_mul]; congr 2; ring
      have hcz_pow : (starRingEnd ℂ z) ^ b = Complex.exp (-(b : ℂ) * θ j * Complex.I) / (2 : ℂ) ^ b := by
        rw [hcz, div_pow, ← Complex.exp_nat_mul]; congr 2; ring
      rw [hz_pow, hcz_pow]
      dsimp only [c, cR]; push_cast
      have h8a : (4 : ℂ) ^ a * (2 : ℂ) ^ a = (8 : ℂ) ^ a := by rw [← mul_pow]; norm_num
      have h8b : (4 : ℂ) ^ b * (2 : ℂ) ^ b = (8 : ℂ) ^ b := by rw [← mul_pow]; norm_num
      have hexp : Complex.exp ((a : ℂ) * θ j * Complex.I) *
          Complex.exp (-(b : ℂ) * θ j * Complex.I) =
          Complex.exp (((a : ℂ) - (b : ℂ)) * θ j * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← h8a, ← h8b, pow_add]
      calc ((-1 : ℂ) ^ a * (Nat.centralBinom a : ℂ) / (4 : ℂ) ^ a *
            (Complex.exp ((a : ℂ) * θ j * Complex.I) / (2 : ℂ) ^ a)) *
          ((-1 : ℂ) ^ b * (Nat.centralBinom b : ℂ) / (4 : ℂ) ^ b *
            (Complex.exp (-(b : ℂ) * θ j * Complex.I) / (2 : ℂ) ^ b))
          = ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b * ((Nat.centralBinom a : ℂ) / ((4 : ℂ) ^ a * (2 : ℂ) ^ a)) *
            ((Nat.centralBinom b : ℂ) / ((4 : ℂ) ^ b * (2 : ℂ) ^ b))) *
            (Complex.exp ((a : ℂ) * θ j * Complex.I) * Complex.exp (-(b : ℂ) * θ j * Complex.I)) := by
              ring
        _ = _ := by rw [hexp]
    simp_rw [hterm_eq] at hprod
    rw [← hprod, hmul_S, h1z_eq]
    push_cast
    have htne : (t j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos j).ne'
    field_simp
  have hs_prod : Summable (fun p : ℕ × ℕ => cR p.1 * cR p.2) := by
    have hsR : Summable cR := by
      refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      dsimp only [cR]
      have hle : (Nat.centralBinom a : ℝ) ≤ (4 : ℝ) ^ a := by
        exact_mod_cast Nat.centralBinom_le_four_pow a
      calc (Nat.centralBinom a : ℝ) / (8 : ℝ) ^ a ≤ (4 : ℝ) ^ a / (8 : ℝ) ^ a := by gcongr
        _ = (1 / 2 : ℝ) ^ a := by rw [← div_pow]; norm_num
    exact hsR.mul_of_nonneg hsR (fun _ => by positivity) (fun _ => by positivity)
  let term : ℕ × ℕ → ℂ := fun p =>
    (3 / 2 : ℂ) * ((-1 : ℂ) ^ (ℓ + p.1 + p.2) * (cR p.1 : ℂ) * (cR p.2 : ℂ)) *
      ((if (M : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ)) then (M : ℂ) else 0) +
       (if (M : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ)) then (M : ℂ) else 0)) / 2
  have hsum_eq : (∑ j : Fin M, (((-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j : ℝ) : ℂ)) =
      ∑' p : ℕ × ℕ, term p := by
    have hstep1 : ∀ j : Fin M,
        (((-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, (3 / 2 : ℂ) * ((-1 : ℂ) ^ (ℓ + p.1 + p.2) * (cR p.1 : ℂ) * (cR p.2 : ℂ)) *
          ((Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))) / 2) := by
      intro j
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv, hinv_t j]
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext p
      have hcos : (Real.cos ((ℓ : ℝ) * θ j) : ℂ) =
          (Complex.exp ((ℓ : ℂ) * θ j * Complex.I) + Complex.exp (-(ℓ : ℂ) * θ j * Complex.I)) / 2 := by
        rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cos]
        congr 1; ring_nf
      rw [hcos]
      have e1 : Complex.exp (((p.1 : ℤ) - (p.2 : ℤ) : ℂ) * θ j * Complex.I) *
          Complex.exp ((ℓ : ℂ) * θ j * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
      have e2 : Complex.exp (((p.1 : ℤ) - (p.2 : ℤ) : ℂ) * θ j * Complex.I) *
          Complex.exp (-(ℓ : ℂ) * θ j * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
      rw [pow_add, pow_add]
      linear_combination ((3 / 2 : ℂ) / 2) * (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2 *
        (cR p.1 : ℂ) * (cR p.2 : ℂ) * (e1 + e2)
    simp_rw [hstep1]
    have hs_j : ∀ j : Fin M, Summable (fun p : ℕ × ℕ =>
        (3 / 2 : ℂ) * ((-1 : ℂ) ^ (ℓ + p.1 + p.2) * (cR p.1 : ℂ) * (cR p.2 : ℂ)) *
          ((Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))) / 2)) := by
      intro j
      refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (3 / 2 : ℝ) * (cR p.1 * cR p.2))
        (hs_prod.mul_left _) (fun p => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
        rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have hexp_le : ‖(Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat]
        have ha : ‖Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ) =
            ((2 * Real.pi * ((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hb : ‖Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ) =
            ((2 * Real.pi * ((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have htri := norm_add_le
          (Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (j : ℂ) / (M : ℂ)))
        linarith
      rw [h32]
      nlinarith [show 0 ≤ cR p.1 * cR p.2 by positivity]
    rw [← Summable.tsum_finsetSum (fun j _ => hs_j j)]
    congr 1; funext p
    dsimp only [term]
    rw [← Finset.mul_sum]
    have hdiv2 : ∀ f : Fin M → ℂ, (∑ j : Fin M, f j / 2) = (∑ j : Fin M, f j) / 2 := by
      intro f; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    rw [hdiv2, Finset.sum_add_distrib,
      sum_roots_of_unity hMpos, sum_roots_of_unity hMpos]
    ring
  let termR : ℕ × ℕ → ℝ := fun p =>
    (3 / 4 : ℝ) * (cR p.1 * cR p.2) *
      ((if (M : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ) + (ℓ : ℤ)) then (M : ℝ) else 0) +
       (if (M : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ) - (ℓ : ℤ)) then (M : ℝ) else 0))
  have hterm_re : ∀ p : ℕ × ℕ, term p = (termR p : ℂ) := by
    rintro ⟨a, b⟩
    dsimp only [term, termR]
    have heven : ∀ s : ℤ, (s = (ℓ : ℤ) ∨ s = -(ℓ : ℤ)) →
        (M : ℤ) ∣ ((a : ℤ) - (b : ℤ) + s) → (-1 : ℂ) ^ (ℓ + a + b) = 1 := by
      intro s hs ⟨q, hq⟩
      have h2dvd : 2 ∣ (ℓ + a + b) := by
        have hMdef : (M : ℤ) = 2 * ((ℓ : ℤ) + 1) := by dsimp only [M]; push_cast; ring
        have : (2 : ℤ) ∣ ((ℓ : ℤ) + (a : ℤ) + (b : ℤ)) := by
          rw [hMdef] at hq
          rcases hs with rfl | rfl
          · refine ⟨((ℓ : ℤ) + 1) * q + (b : ℤ), ?_⟩; linarith
          · refine ⟨((ℓ : ℤ) + 1) * q + (b : ℤ) + (ℓ : ℤ), ?_⟩; linarith
        exact_mod_cast this
      obtain ⟨r, hr⟩ := h2dvd
      rw [hr, pow_mul]; norm_num
    by_cases h1 : (M : ℤ) ∣ ((a : ℤ) - (b : ℤ) + (ℓ : ℤ))
    · rw [heven (ℓ : ℤ) (Or.inl rfl) h1]; split_ifs <;> (push_cast; ring)
    · by_cases h2 : (M : ℤ) ∣ ((a : ℤ) - (b : ℤ) - (ℓ : ℤ))
      · rw [heven (-(ℓ : ℤ)) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h2)]
        simp [h1, h2]; ring
      · simp [h1, h2]
  have hsumR : Summable termR := by
    refine Summable.of_nonneg_of_le (fun p => by dsimp only [termR]; split_ifs <;> positivity)
      (fun p => ?_) (hs_prod.mul_left ((3 / 2 : ℝ) * (M : ℝ)))
    dsimp only [termR]
    split_ifs <;> nlinarith [show 0 ≤ cR p.1 * cR p.2 by positivity]
  have hreal_eq : (∑ j : Fin M, (-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j) =
      ∑' p : ℕ × ℕ, termR p := by
    have h1 := congrArg Complex.re hsum_eq
    simp_rw [hterm_re] at h1
    rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_tsum, Complex.ofReal_re] at h1
    exact h1
  rw [hreal_eq]
  have hnn : ∀ p : ℕ × ℕ, 0 ≤ termR p := fun p => by dsimp only [termR]; split_ifs <;> positivity
  by_cases hℓ0 : ℓ = 0
  · have hle := hsumR.le_tsum (0, 0) (fun p _ => hnn p)
    refine le_trans ?_ hle
    simp only [termR, cR, hℓ0, Nat.centralBinom_zero, Nat.cast_one, pow_zero, div_one, mul_one,
      Nat.cast_zero, sub_self, add_zero, dvd_zero, ↓reduceIte]
    ring_nf; rfl
  · have hne : ((ℓ, 0) : ℕ × ℕ) ≠ (0, ℓ) := by simp [hℓ0]
    have hle := hsumR.sum_le_tsum ({(ℓ, 0), (0, ℓ)} : Finset (ℕ × ℕ)) (fun p _ => hnn p)
    rw [Finset.sum_pair hne] at hle
    refine le_trans ?_ hle
    have h1 : (3 / 4 : ℝ) * (cR ℓ * 1) * (M : ℝ) ≤ termR (ℓ, 0) := by
      dsimp only [termR]
      have h0 : cR 0 = 1 := by simp [cR]
      have hd : (M : ℤ) ∣ ((ℓ : ℤ) - ((0 : ℕ) : ℤ) - (ℓ : ℤ)) := by simp
      rw [h0, ite_eq_left hd]
      split_ifs <;> nlinarith [show 0 ≤ cR ℓ by positivity]
    have h2 : (3 / 4 : ℝ) * (1 * cR ℓ) * (M : ℝ) ≤ termR (0, ℓ) := by
      dsimp only [termR]
      have h0 : cR 0 = 1 := by simp [cR]
      have hd : (M : ℤ) ∣ (((0 : ℕ) : ℤ) - (ℓ : ℤ) + (ℓ : ℤ)) := by simp
      rw [h0, ite_eq_left hd]
      split_ifs <;> nlinarith [show 0 ≤ cR ℓ by positivity]
    linarith

/-- A finite discrete distribution `(prob, X, Z)` on `Ω` for the moment test at parameter `λ ≥ 0`
and exact target bias `b` with `0 ≤ b ≤ 2^(-λ/2) / (64 * √(λ + 4))`. -/
private structure MomentDist (r : ℕ) (b : ℝ) where
  Ω : Type
  [fintype : Fintype Ω]
  prob : Ω → ℝ
  X : Ω → ℝ
  Z : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1
  X_plateau : ∀ ω, 1 / 3 ≤ |X ω| ∧ |X ω| ≤ 1
  Z_sign : ∀ ω, Z ω = 1 ∨ Z ω = -1
  moments_zero : ∀ j < r, ∑ ω, prob ω * (Z ω * X ω ^ j) = 0
  bias_eq : ∑ ω, prob ω * (Z ω * (if 0 ≤ X ω then 1 else -1)) = b

attribute [instance] MomentDist.fintype

/-- Existence of a finite discrete moment-test distribution for any `λ ≥ 0` and target bias
`0 ≤ b ≤ 2^(-λ/2) / (64 * √(λ + 4))`. -/
private lemma exists_moment_dist {lam b : ℝ} (hlam : 0 ≤ lam) (hb0 : 0 ≤ b)
    (hb : b ≤ (2 : ℝ) ^ (-lam / 2) / (64 * Real.sqrt (lam + 4))) :
    Nonempty (MomentDist (2 * Nat.ceil (lam / 2) + 1) b) := by
  let ℓ : ℕ := Nat.ceil (lam / 2)
  let M : ℕ := 2 * ℓ + 2
  have hMpos : 0 < M := by omega
  let θ : Fin M → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (M : ℝ)
  let t : Fin M → ℝ := fun j => Real.sqrt (5 + 4 * Real.cos (θ j)) / 3
  have ht_bounds : ∀ j : Fin M, 1 / 3 ≤ t j ∧ t j ≤ 1 := by
    intro j
    have hc := Real.cos_le_one (θ j)
    have hcm := Real.neg_one_le_cos (θ j)
    have h1 : 1 ≤ Real.sqrt (5 + 4 * Real.cos (θ j)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (5 + 4 * Real.cos (θ j)) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    dsimp only [t]
    constructor <;> linarith
  have ht_pos : ∀ j : Fin M, 0 < t j := fun j => by linarith [(ht_bounds j).1]
  let w : Fin M → ℝ := fun j => |Real.cos ((ℓ : ℝ) * θ j)| / t j
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => div_nonneg (abs_nonneg _) (ht_pos j).le
  have hw_le3 : ∀ j, w j ≤ 3 := by
    intro j
    dsimp only [w]
    rw [div_le_iff₀ (ht_pos j)]
    have h1 := Real.abs_cos_le_one ((ℓ : ℝ) * θ j)
    have h2 := (ht_bounds j).1
    linarith
  let W : ℝ := ∑ j : Fin M, w j
  have hW_pos : 0 < W := by
    have h0 : w ⟨0, hMpos⟩ = 1 := by
      have h9 : Real.sqrt (5 + 4) = 3 := by
        rw [show (5 + 4 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [w, t, θ, h9]
    have hle : w ⟨0, hMpos⟩ ≤ W :=
      Finset.single_le_sum (f := w) (fun j _ => hw_nonneg j) (mem_univ _)
    linarith
  have hW_le : W ≤ 3 * (M : ℝ) := by
    calc W = ∑ j : Fin M, w j := rfl
      _ ≤ ∑ _j : Fin M, (3 : ℝ) := Finset.sum_le_sum fun j _ => hw_le3 j
      _ = 3 * (M : ℝ) := by simp [mul_comm]
  -- Base distribution on `Fin M × Bool`.
  let p0 : Fin M × Bool → ℝ := fun ⟨j, _⟩ => w j / (2 * W)
  let X0 : Fin M × Bool → ℝ := fun ⟨j, s⟩ => (if s then 1 else -1) * t j
  let sgnCos : Fin M → ℝ := fun j => if 0 ≤ Real.cos ((ℓ : ℝ) * θ j) then 1 else -1
  let Z0 : Fin M × Bool → ℝ := fun ⟨j, s⟩ => (if s then 1 else -1) * (-1 : ℝ) ^ ℓ * sgnCos j
  have hp0_nonneg : ∀ ω, 0 ≤ p0 ω := fun ⟨j, _⟩ => div_nonneg (hw_nonneg j) (by linarith)
  have hp0_sum : ∑ ω : Fin M × Bool, p0 ω = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p0]
    rw [Finset.sum_add_distrib]
    have hdiv : ∑ j : Fin M, w j / (2 * W) = W / (2 * W) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hdiv]
    field_simp [hW_pos.ne']
    ring
  have hX0_plateau : ∀ ω, 1 / 3 ≤ |X0 ω| ∧ |X0 ω| ≤ 1 := by
    rintro ⟨j, s⟩
    dsimp only [X0]
    rw [abs_mul, abs_of_pos (ht_pos j)]
    cases s <;> simpa using ht_bounds j
  have hZ0_sign : ∀ ω, Z0 ω = 1 ∨ Z0 ω = -1 := by
    rintro ⟨j, s⟩
    dsimp only [Z0, sgnCos]
    have hpow : (-1 : ℝ) ^ ℓ = 1 ∨ (-1 : ℝ) ^ ℓ = -1 := neg_one_pow_eq_or ℝ ℓ
    cases s <;> rcases hpow with h | h <;> split_ifs <;> simp [h]
  have hsgnX0 : ∀ j s, (if 0 ≤ X0 (j, s) then (1 : ℝ) else -1) = if s then 1 else -1 := by
    intro j s
    dsimp only [X0]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith [ht_pos j]
  have hsgnCos_mul : ∀ j, sgnCos j * |Real.cos ((ℓ : ℝ) * θ j)| = Real.cos ((ℓ : ℝ) * θ j) := by
    intro j
    dsimp only [sgnCos]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  -- Vanishing moments for `j < 2 * ℓ + 1`.
  have hmom0 : ∀ m < 2 * ℓ + 1, ∑ ω : Fin M × Bool, p0 ω * (Z0 ω * X0 ω ^ m) = 0 := by
    intro m hm
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p0, Z0, X0]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · apply Finset.sum_eq_zero
      intro j _
      simp only [↓reduceIte, Bool.false_eq_true]
      have h1 : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [one_mul, one_mul, mul_pow, h1, one_mul]
      ring
    · have hk : k < ℓ := by omega
      have hterm : ∀ j : Fin M,
          w j / (2 * W) * (1 * (-1 : ℝ) ^ ℓ * sgnCos j * (1 * t j) ^ (2 * k + 1)) +
          w j / (2 * W) * (-1 * (-1 : ℝ) ^ ℓ * sgnCos j * (-1 * t j) ^ (2 * k + 1)) =
          ((-1 : ℝ) ^ ℓ / W) * (Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k)) := by
        intro j
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [one_mul, one_mul, mul_pow, hodd, pow_succ (t j) (2 * k)]
        dsimp only [w]
        have htne : t j ≠ 0 := (ht_pos j).ne'
        have hsc := hsgnCos_mul j
        field_simp [hW_pos.ne', htne]
        linear_combination 2 * hsc
      have hsum_step : (∑ j : Fin M, (w j / (2 * W) *
            ((if True then 1 else -1) * (-1 : ℝ) ^ ℓ * sgnCos j *
              ((if True then 1 else -1) * t j) ^ (2 * k + 1)) +
          w j / (2 * W) *
            ((if false = true then 1 else -1) * (-1 : ℝ) ^ ℓ * sgnCos j *
              ((if false = true then 1 else -1) * t j) ^ (2 * k + 1)))) =
          ((-1 : ℝ) ^ ℓ / W) * ∑ j : Fin M, Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) := by
        calc _ = ∑ j : Fin M, ((-1 : ℝ) ^ ℓ / W) * (Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k)) := by
              apply Finset.sum_congr rfl
              intro j _
              simpa only [↓reduceIte, Bool.false_eq_true] using hterm j
          _ = ((-1 : ℝ) ^ ℓ / W) * ∑ j : Fin M, Real.cos ((ℓ : ℝ) * θ j) * (t j) ^ (2 * k) :=
              (Finset.mul_sum _ _ _).symm
      rw [hsum_step, moment_trig_orthog hk, mul_zero]
  -- Lower bound on the base bias `b0`.
  let b0 : ℝ := ∑ ω : Fin M × Bool, p0 ω * (Z0 ω * (if 0 ≤ X0 ω then 1 else -1))
  have hb0_ge : (1 / 2 : ℝ) * (Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ ≤ b0 := by
    have hb0_eq : b0 = (1 / W) * ∑ j : Fin M, (-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j := by
      dsimp only [b0]
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fintype.sum_bool, hsgnX0, p0, Z0, ↓reduceIte, Bool.false_eq_true]
      dsimp only [w]
      have hsc := hsgnCos_mul j
      have htne : t j ≠ 0 := (ht_pos j).ne'
      field_simp [hW_pos.ne', htne]
      linear_combination -2 * hsc
    rw [hb0_eq]
    have hnum := moment_inv_t_sum_ge ℓ
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (3 / 2 : ℝ) * (M : ℝ) *
      ((Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ)) hW_pos hW_le
    calc (1 / 2 : ℝ) * (Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ
        = (3 / 2 : ℝ) * (M : ℝ) * ((Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ) / (3 * (M : ℝ)) := by
            have hMne : (M : ℝ) ≠ 0 := by positivity
            field_simp
      _ ≤ (3 / 2 : ℝ) * (M : ℝ) * ((Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ) / W := hdiv
      _ ≤ (1 / W) * ∑ j : Fin M, (-1 : ℝ) ^ ℓ * Real.cos ((ℓ : ℝ) * θ j) / t j := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hnum hW_pos.le
  -- Compare `b ≤ b0`.
  have hb_le_b0 : b ≤ b0 := by
    have hcb := centralBinom_div_four_pow_ge ℓ
    have hℓ_lt : (ℓ : ℝ) < lam / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2pow : (2 : ℝ) ^ (-lam / 2) / 4 ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ ℓ := by
      have h1 : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) = (1 / 2 : ℝ) / (2 : ℝ) ^ ℓ := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
          Real.rpow_one]
        ring
      have h2 : (2 : ℝ) ^ (-lam / 2) / 4 = (2 : ℝ) ^ (-lam / 2 - 2) := by
        rw [Real.rpow_sub (by norm_num)]
        norm_num
      rw [← h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsqrt : 1 / (2 * Real.sqrt (lam + 4)) ≤ 1 / (2 * Real.sqrt ((ℓ : ℝ) + 1)) := by
      have hpos : 0 < (ℓ : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hℓ_lt, hlam])) (by norm_num))
    have h8 : (1 / 2 : ℝ) * (Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ =
        ((1 / 2 : ℝ) / (2 : ℝ) ^ ℓ) * ((Nat.centralBinom ℓ : ℝ) / (4 : ℝ) ^ ℓ) := by
      have h84 : (8 : ℝ) ^ ℓ = (2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
      rw [h84]; ring
    calc b ≤ (2 : ℝ) ^ (-lam / 2) / (64 * Real.sqrt (lam + 4)) := hb
      _ ≤ ((2 : ℝ) ^ (-lam / 2) / 4) * (1 / (2 * Real.sqrt (lam + 4))) := by
          have hs : 0 < Real.sqrt (lam + 4) := Real.sqrt_pos.mpr (by linarith)
          have hp : 0 < (2 : ℝ) ^ (-lam / 2) := Real.rpow_pos_of_pos (by norm_num) _
          rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ ((1 / 2 : ℝ) / (2 : ℝ) ^ ℓ) * ((Nat.centralBinom ℓ : ℝ) / (4 : ℝ) ^ ℓ) := by
          exact mul_le_mul h2pow (hsqrt.trans hcb) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ := h8.symm
      _ ≤ b0 := hb0_ge
  have hb0_pos : 0 < b0 := by
    have hpos : 0 < (1 / 2 : ℝ) * (Nat.centralBinom ℓ : ℝ) / (8 : ℝ) ^ ℓ := by
      have := Nat.centralBinom_pos ℓ
      positivity
    linarith
  -- Attenuate bias from `b0` to exact `b` using an independent sign multiplier.
  let α : ℝ := b / b0
  have hα0 : 0 ≤ α := div_nonneg hb0 hb0_pos.le
  have hα1 : α ≤ 1 := (div_le_one hb0_pos).mpr hb_le_b0
  refine ⟨{
    Ω := (Fin M × Bool) × Bool
    prob := fun ⟨ω, u⟩ => p0 ω * (if u then (1 + α) / 2 else (1 - α) / 2)
    X := fun ⟨ω, _⟩ => X0 ω
    Z := fun ⟨ω, u⟩ => (if u then 1 else -1) * Z0 ω
    prob_nonneg := by
      rintro ⟨ω, u⟩
      cases u <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact mul_nonneg (hp0_nonneg ω) (by linarith)
    prob_sum := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have : ∀ ω, p0 ω * ((1 + α) / 2) + p0 ω * ((1 - α) / 2) = p0 ω := fun ω => by ring
      simp_rw [this]
      exact hp0_sum
    X_plateau := fun ⟨ω, _⟩ => hX0_plateau ω
    Z_sign := by
      rintro ⟨ω, u⟩
      rcases hZ0_sign ω with h | h <;> cases u <;> simp [h]
    moments_zero := by
      intro j hj
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have : ∀ ω, p0 ω * ((1 + α) / 2) * (1 * Z0 ω * X0 ω ^ j) +
          p0 ω * ((1 - α) / 2) * (-1 * Z0 ω * X0 ω ^ j) =
          α * (p0 ω * (Z0 ω * X0 ω ^ j)) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hmom0 j hj, mul_zero]
    bias_eq := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have : ∀ ω, p0 ω * ((1 + α) / 2) * (1 * Z0 ω * (if 0 ≤ X0 ω then 1 else -1)) +
          p0 ω * ((1 - α) / 2) * (-1 * Z0 ω * (if 0 ≤ X0 ω then 1 else -1)) =
          α * (p0 ω * (Z0 ω * (if 0 ≤ X0 ω then 1 else -1))) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum]
      change α * b0 = b
      exact div_mul_cancel₀ b hb0_pos.ne'
  }⟩

/-! ## Section 3: Low-degree signed distribution lower bound on the sign cube -/

/-- Map `Bool` to `{-1, 1} ⊆ ℝ`. -/
private def bsign (b : Bool) : ℝ := if b then 1 else -1

private lemma bsign_sq (b : Bool) : (bsign b) ^ 2 = 1 := by
  cases b <;> norm_num [bsign]

private lemma abs_bsign (b : Bool) : |bsign b| = 1 := by
  cases b <;> norm_num [bsign]

/-- Uniform expectation on `Fin m → Bool`. -/
private noncomputable def unifAvg {m : ℕ} (f : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, f x) / (2 : ℝ) ^ m

private lemma unifAvg_nonneg {m : ℕ} {f : (Fin m → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ unifAvg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

private lemma unifAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    unifAvg f ≤ unifAvg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma unifAvg_add {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    unifAvg (fun x => f x + g x) = unifAvg f + unifAvg g := by
  simp only [unifAvg, Finset.sum_add_distrib, add_div]

private lemma unifAvg_sub {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    unifAvg (fun x => f x - g x) = unifAvg f - unifAvg g := by
  simp only [unifAvg, Finset.sum_sub_distrib, sub_div]

private lemma unifAvg_const_mul {m : ℕ} (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    unifAvg (fun x => c * f x) = c * unifAvg f := by
  simp only [unifAvg, ← Finset.mul_sum, mul_div_assoc]

private lemma unifAvg_const {m : ℕ} (c : ℝ) : unifAvg (m := m) (fun _ => c) = c := by
  simp only [unifAvg, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

private lemma unifAvg_prod {m : ℕ} (g : Fin m → Bool → ℝ) :
    unifAvg (fun x => ∏ i : Fin m, g i (x i)) = ∏ i : Fin m, ((g i true + g i false) / 2) := by
  unfold unifAvg
  rw [← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Fintype.sum_bool _

/-- Walsh character `χ_S(x) = ∏ i ∈ S, bsign (x i)`. -/
private def walsh {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, bsign (x i)

private lemma walsh_mul {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → Bool) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  classical
  have hsplit : ∀ U : Finset (Fin m),
      walsh U x = ∏ i : Fin m, (if i ∈ U then bsign (x i) else 1) := by
    intro U; simp [walsh, Finset.prod_ite_mem]
  rw [hsplit S, hsplit T, hsplit (symmDiff S T), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, ← sq, bsign_sq]

private lemma unifAvg_walsh {m : ℕ} (S : Finset (Fin m)) :
    unifAvg (walsh S) = if S = ∅ then 1 else 0 := by
  classical
  have hprod : unifAvg (walsh S) =
      ∏ i : Fin m, (((if i ∈ S then bsign true else 1) + (if i ∈ S then bsign false else 1)) / 2) := by
    convert unifAvg_prod (fun i b => if i ∈ S then bsign b else 1) using 2
    funext x; simp [walsh, Finset.prod_ite_mem]
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi, bsign])

/-- Fourier coefficient `f̂(S) = E_U[f * χ_S]`. -/
private noncomputable def fHat {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  unifAvg (fun x => f x * walsh S x)

private lemma fourier_expansion {m : ℕ} (f : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    f x = ∑ S : Finset (Fin m), fHat f S * walsh S x := by
  classical
  have hker : ∀ y : Fin m → Bool,
      (∑ S : Finset (Fin m), walsh S y * walsh S x) = if y = x then (2 : ℝ) ^ m else 0 := by
    intro y
    have hprod : (∑ S : Finset (Fin m), walsh S y * walsh S x) =
        ∏ i : Fin m, (1 + bsign (y i) * bsign (x i)) := by
      have h1 : ∀ S : Finset (Fin m), walsh S y * walsh S x =
          ∏ i ∈ S, (bsign (y i) * bsign (x i)) := fun S => by
        simp only [walsh, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [show (∏ i : Fin m, (1 + bsign (y i) * bsign (x i))) =
          ∏ i : Fin m, (bsign (y i) * bsign (x i) + 1) by
        apply Finset.prod_congr rfl; intro i _; ring]
      rw [Finset.prod_add]
      have hpow : (univ : Finset (Finset (Fin m))) = (univ : Finset (Fin m)).powerset := by
        ext S; simp
      rw [hpow]
      apply Finset.sum_congr rfl
      intro S _
      simp
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      have : ∀ i : Fin m, 1 + bsign (y i) * bsign (y i) = 2 := fun i => by
        rw [← sq, bsign_sq]; norm_num
      simp [this]
    · rw [ite_eq_right hyx]
      have hne : ∃ i : Fin m, y i ≠ x i := by
        by_contra h; push Not at h; exact hyx (funext h)
      obtain ⟨i, hi⟩ := hne
      apply Finset.prod_eq_zero (mem_univ i)
      cases hyi : y i <;> cases hxi : x i
      · exact False.elim (hi (by rw [hyi, hxi]))
      · simp [bsign]
      · simp [bsign]
      · exact False.elim (hi (by rw [hyi, hxi]))
  calc f x = (∑ y : Fin m → Bool, f y * (if y = x then (2 : ℝ) ^ m else 0)) / (2 : ℝ) ^ m := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
    _ = (∑ y : Fin m → Bool, f y * ∑ S : Finset (Fin m), walsh S y * walsh S x) / (2 : ℝ) ^ m := by
        simp_rw [hker]
    _ = ∑ S : Finset (Fin m), fHat f S * walsh S x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro S _
        simp only [fHat, unifAvg, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _; ring

private lemma parseval {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    unifAvg (fun x => (f x) ^ 2) = ∑ S : Finset (Fin m), (fHat f S) ^ 2 := by
  classical
  have h1 : ∀ x : Fin m → Bool, (f x) ^ 2 = ∑ S : Finset (Fin m), fHat f S * (f x * walsh S x) := by
    intro x
    calc (f x) ^ 2 = f x * f x := sq (f x)
      _ = f x * ∑ S : Finset (Fin m), fHat f S * walsh S x := by rw [← fourier_expansion f x]
      _ = ∑ S : Finset (Fin m), fHat f S * (f x * walsh S x) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
  simp_rw [h1]
  unfold unifAvg
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have h2 : (∑ x : Fin m → Bool, fHat f S * (f x * walsh S x) * ((2 : ℝ) ^ m)⁻¹) =
      fHat f S * ((∑ x : Fin m → Bool, f x * walsh S x) * ((2 : ℝ) ^ m)⁻¹) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h2, sq, fHat, unifAvg, div_eq_mul_inv]

/-- Splitting uniform average on `Fin (m + 1) → Bool` into head coordinate `Bool` and tail `Fin m → Bool`. -/
private lemma unifAvg_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    unifAvg f = (unifAvg (fun x => f (Fin.cons true x)) +
      unifAvg (fun x => f (Fin.cons false x))) / 2 := by
  unfold unifAvg
  have heq : (∑ x : Fin (m + 1) → Bool, f x) =
      (∑ x : Fin m → Bool, f (Fin.cons true x)) + (∑ x : Fin m → Bool, f (Fin.cons false x)) := by
    have hbij : (∑ x : Fin (m + 1) → Bool, f x) =
        ∑ p : Bool × (Fin m → Bool), f (Fin.cons p.1 p.2) := by
      refine (Finset.sum_bij (fun (p : Bool × (Fin m → Bool)) _ => Fin.cons p.1 p.2)
        (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)).symm
      · intro p₁ _ p₂ _ h
        ext
        · have := congrFun h 0; simpa using this
        · rename_i i
          have := congrFun h i.succ; simpa using this
      · intro x _
        refine ⟨(x 0, fun i => x i.succ), mem_univ _, ?_⟩
        funext i
        cases i using Fin.cases <;> simp
    rw [hbij, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [heq, pow_succ]
  ring

/-- Hypercontractivity: `E_U[f^4] ≤ (∑_S 3^|S| f̂(S)^2)^2`. -/
private lemma hypercontractivity_four :
    ∀ {m : ℕ} (f : (Fin m → Bool) → ℝ),
      unifAvg (fun x => (f x) ^ 4) ≤
        (∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat f S) ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro f
    have h1 : unifAvg (fun x : Fin 0 → Bool => (f x) ^ 4) = (f Fin.elim0) ^ 4 := by
      unfold unifAvg
      rw [Fintype.sum_unique]
      simp [Unique.eq_default Fin.elim0]
    have h2 : (∑ S : Finset (Fin 0), (3 : ℝ) ^ S.card * (fHat f S) ^ 2) = (f Fin.elim0) ^ 2 := by
      rw [Fintype.sum_unique]
      have hempty : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
      rw [hempty]
      simp only [Finset.card_empty, pow_zero, one_mul, fHat, walsh, Finset.prod_empty, mul_one,
        unifAvg, Fintype.sum_unique, div_one]
      exact congrArg (fun g => (f g) ^ 2) (Subsingleton.elim _ _)
    rw [h1, h2]
    ring_nf; rfl
  | succ m ih =>
    intro f
    let a : (Fin m → Bool) → ℝ := fun x => (f (Fin.cons true x) + f (Fin.cons false x)) / 2
    let c : (Fin m → Bool) → ℝ := fun x => (f (Fin.cons true x) - f (Fin.cons false x)) / 2
    have havg4 : unifAvg (fun x => (f x) ^ 4) =
        unifAvg (fun x => (a x) ^ 4) + 6 * unifAvg (fun x => (a x) ^ 2 * (c x) ^ 2) +
        unifAvg (fun x => (c x) ^ 4) := by
      rw [unifAvg_succ]
      have hpt : ∀ x : Fin m → Bool,
          ((f (Fin.cons true x)) ^ 4 + (f (Fin.cons false x)) ^ 4) / 2 =
          (a x) ^ 4 + 6 * ((a x) ^ 2 * (c x) ^ 2) + (c x) ^ 4 := by
        intro x; dsimp only [a, c]; ring
      calc (unifAvg (fun x => (f (Fin.cons true x)) ^ 4) +
              unifAvg (fun x => (f (Fin.cons false x)) ^ 4)) / 2
          = unifAvg (fun x => ((f (Fin.cons true x)) ^ 4 + (f (Fin.cons false x)) ^ 4) / 2) := by
              rw [← unifAvg_add, div_eq_mul_inv, mul_comm, ← unifAvg_const_mul]
              congr 1; funext x; ring
        _ = unifAvg (fun x => (a x) ^ 4 + 6 * ((a x) ^ 2 * (c x) ^ 2) + (c x) ^ 4) := by
              congr 1; funext x; exact hpt x
        _ = _ := by rw [unifAvg_add, unifAvg_add, unifAvg_const_mul]
    have hcs : unifAvg (fun x => (a x) ^ 2 * (c x) ^ 2) ≤
        Real.sqrt (unifAvg (fun x => (a x) ^ 4)) * Real.sqrt (unifAvg (fun x => (c x) ^ 4)) := by
      have hsq : (unifAvg (fun x => (a x) ^ 2 * (c x) ^ 2)) ^ 2 ≤
          unifAvg (fun x => (a x) ^ 4) * unifAvg (fun x => (c x) ^ 4) := by
        unfold unifAvg
        rw [div_pow, div_mul_div_comm, ← sq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → Bool))
          (fun x => (a x) ^ 2) (fun x => (c x) ^ 2)
        have ha4' : ∀ x, ((a x) ^ 2) ^ 2 = (a x) ^ 4 := fun x => by ring
        have hc4' : ∀ x, ((c x) ^ 2) ^ 2 = (c x) ^ 4 := fun x => by ring
        simpa only [ha4', hc4'] using h
      have hnn : 0 ≤ unifAvg (fun x => (a x) ^ 2 * (c x) ^ 2) :=
        unifAvg_nonneg fun x => by positivity
      rw [← Real.sqrt_mul (unifAvg_nonneg fun x => by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    let A : ℝ := ∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat a S) ^ 2
    let C : ℝ := ∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat c S) ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
    have ha4 : unifAvg (fun x => (a x) ^ 4) ≤ A ^ 2 := ih a
    have hc4 : unifAvg (fun x => (c x) ^ 4) ≤ C ^ 2 := ih c
    have ha_sq : Real.sqrt (unifAvg (fun x => (a x) ^ 4)) ≤ A :=
      (Real.sqrt_le_sqrt ha4).trans (by rw [Real.sqrt_sq hA_nn])
    have hc_sq : Real.sqrt (unifAvg (fun x => (c x) ^ 4)) ≤ C :=
      (Real.sqrt_le_sqrt hc4).trans (by rw [Real.sqrt_sq hC_nn])
    have hAC_eq : A + 3 * C = ∑ T : Finset (Fin (m + 1)), (3 : ℝ) ^ T.card * (fHat f T) ^ 2 := by
      classical
      have hfHat_even : ∀ S : Finset (Fin m),
          fHat f (S.map ⟨Fin.succ, Fin.succ_injective m⟩) = fHat a S := by
        intro S
        simp only [fHat]
        rw [unifAvg_succ]
        have hwt : ∀ (b : Bool) (x : Fin m → Bool),
            walsh (S.map ⟨Fin.succ, Fin.succ_injective m⟩) (Fin.cons b x) = walsh S x := by
          intro b x; simp [walsh]
        simp_rw [hwt]
        rw [← unifAvg_add, div_eq_mul_inv, mul_comm, ← unifAvg_const_mul]
        congr 1; funext x; dsimp only [a]; ring
      have hfHat_odd : ∀ S : Finset (Fin m),
          fHat f (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective m⟩)) = fHat c S := by
        intro S
        simp only [fHat]
        rw [unifAvg_succ]
        have hnotmem : (0 : Fin (m + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          simp [Fin.succ_ne_zero]
        have hwt : ∀ (b : Bool) (x : Fin m → Bool),
            walsh (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective m⟩)) (Fin.cons b x) =
              bsign b * walsh S x := by
          intro b x
          simp [walsh, Finset.prod_insert hnotmem]
        simp_rw [hwt]
        simp only [bsign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        rw [← unifAvg_add, div_eq_mul_inv, mul_comm, ← unifAvg_const_mul]
        congr 1; funext x; dsimp only [c]; ring
      -- Split `univ : Finset (Finset (Fin (m + 1)))` by whether `0 ∈ T`.
      have hsplit : (∑ T : Finset (Fin (m + 1)), (3 : ℝ) ^ T.card * (fHat f T) ^ 2) =
          (∑ T ∈ univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ T),
            (3 : ℝ) ^ T.card * (fHat f T) ^ 2) +
          (∑ T ∈ univ.filter (fun T : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ T),
            (3 : ℝ) ^ T.card * (fHat f T) ^ 2) := by
        symm
        rw [add_comm]
        exact Finset.sum_filter_add_sum_filter_not _ _ _
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun S _ => S.map ⟨Fin.succ, Fin.succ_injective m⟩) ?_ ?_ ?_ ?_
        · intro S _; simp [Fin.succ_ne_zero]
        · intro S₁ _ S₂ _ h; exact Finset.map_injective _ h
        · intro T hT
          rw [mem_filter] at hT
          refine ⟨T.preimage Fin.succ (Fin.succ_injective m).injOn, mem_univ _, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero => simp [hT.2, Fin.succ_ne_zero]
          | succ j => simp
        · intro S _; rw [Finset.card_map, hfHat_even S]
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => insert 0 (S.map ⟨Fin.succ, Fin.succ_injective m⟩))
          ?_ ?_ ?_ ?_
        · intro S _; simp
        · intro S₁ _ S₂ _ h
          have h1 : ∀ j : Fin m, j ∈ S₁ ↔ j ∈ S₂ := by
            intro j
            have hj := Finset.ext_iff.mp h j.succ
            simpa [Fin.succ_ne_zero] using hj
          exact Finset.ext h1
        · intro T hT
          rw [mem_filter] at hT
          refine ⟨(T.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn, mem_univ _, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero => simp [hT.2]
          | succ j => simp [Fin.succ_ne_zero]
        · intro S _
          have hnotmem : (0 : Fin (m + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
            simp [Fin.succ_ne_zero]
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, pow_succ', hfHat_odd S]
          ring
    rw [← hAC_eq, havg4]
    have hprod : unifAvg (fun x => (a x) ^ 2 * (c x) ^ 2) ≤ A * C :=
      hcs.trans (mul_le_mul ha_sq hc_sq (Real.sqrt_nonneg _) hA_nn)
    nlinarith [sq_nonneg C]

/-- Degree-`≤ k` functions on `{-1, 1}^m` satisfy `‖f‖₂² ≤ 9^k ‖f‖₁²`. -/
private lemma l2_sq_le_nine_pow_mul_l1_sq {m k : ℕ} {f : (Fin m → Bool) → ℝ}
    (hdeg : ∀ S : Finset (Fin m), k < S.card → fHat f S = 0) :
    unifAvg (fun x => (f x) ^ 2) ≤ (9 : ℝ) ^ k * (unifAvg (fun x => |f x|)) ^ 2 := by
  have h4 : unifAvg (fun x => (f x) ^ 4) ≤ (9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 2 := by
    have hhc := hypercontractivity_four f
    have hsum : (∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat f S) ^ 2) ≤
        (3 : ℝ) ^ k * ∑ S : Finset (Fin m), (fHat f S) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      by_cases hS : S.card ≤ k
      · gcongr; norm_num
      · rw [hdeg S (by omega)]; simp
    rw [← parseval f] at hsum
    have hnn : 0 ≤ ∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat f S) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc unifAvg (fun x => (f x) ^ 4)
        ≤ (∑ S : Finset (Fin m), (3 : ℝ) ^ S.card * (fHat f S) ^ 2) ^ 2 := hhc
      _ ≤ ((3 : ℝ) ^ k * unifAvg (fun x => (f x) ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
      _ = (9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  -- Double Cauchy-Schwarz: `(E[f^2])^4 ≤ (E|f|)^2 * E[f^2] * E[f^4]`.
  have hcs1 : (unifAvg (fun x => (f x) ^ 2)) ^ 2 ≤
      unifAvg (fun x => |f x|) * unifAvg (fun x => |f x| ^ 3) := by
    unfold unifAvg
    rw [div_pow, div_mul_div_comm, ← sq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → Bool))
      (fun x => Real.sqrt |f x|) (fun x => |f x| * Real.sqrt |f x|)
    have hlhs : ∀ x, Real.sqrt |f x| * (|f x| * Real.sqrt |f x|) = (f x) ^ 2 := fun x => by
      calc Real.sqrt |f x| * (|f x| * Real.sqrt |f x|)
          = |f x| * (Real.sqrt |f x|) ^ 2 := by ring
        _ = |f x| * |f x| := by rw [Real.sq_sqrt (abs_nonneg _)]
        _ = (f x) ^ 2 := by rw [← sq, sq_abs]
    have hr1 : ∀ x, (Real.sqrt |f x|) ^ 2 = |f x| := fun x => Real.sq_sqrt (abs_nonneg _)
    have hr2 : ∀ x, (|f x| * Real.sqrt |f x|) ^ 2 = |f x| ^ 3 := fun x => by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    simpa only [hlhs, hr1, hr2] using h
  have hcs2 : (unifAvg (fun x => |f x| ^ 3)) ^ 2 ≤
      unifAvg (fun x => (f x) ^ 2) * unifAvg (fun x => (f x) ^ 4) := by
    unfold unifAvg
    rw [div_pow, div_mul_div_comm, ← sq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → Bool))
      (fun x => |f x|) (fun x => (f x) ^ 2)
    have hlhs : ∀ x, |f x| * (f x) ^ 2 = |f x| ^ 3 := fun x => by
      rw [← sq_abs (f x)]; ring
    have hr1 : ∀ x, |f x| ^ 2 = (f x) ^ 2 := fun x => sq_abs (f x)
    have hr2 : ∀ x, ((f x) ^ 2) ^ 2 = (f x) ^ 4 := fun x => by ring
    simpa only [hlhs, hr1, hr2] using h
  by_cases hz : unifAvg (fun x => (f x) ^ 2) = 0
  · rw [hz]; positivity
  · have hpos : 0 < unifAvg (fun x => (f x) ^ 2) :=
      lt_of_le_of_ne (unifAvg_nonneg fun x => by positivity) (Ne.symm hz)
    have hpow4 : (unifAvg (fun x => (f x) ^ 2)) ^ 4 ≤
        (9 : ℝ) ^ k * (unifAvg (fun x => |f x|)) ^ 2 * (unifAvg (fun x => (f x) ^ 2)) ^ 3 := by
      have hsq1 : ((unifAvg (fun x => (f x) ^ 2)) ^ 2) ^ 2 ≤
          (unifAvg (fun x => |f x|) * unifAvg (fun x => |f x| ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs1 2
      have h1 : (unifAvg (fun x => (f x) ^ 2)) ^ 4 ≤
          (unifAvg (fun x => |f x|)) ^ 2 * (unifAvg (fun x => |f x| ^ 3)) ^ 2 := by
        calc (unifAvg (fun x => (f x) ^ 2)) ^ 4 = ((unifAvg (fun x => (f x) ^ 2)) ^ 2) ^ 2 := by ring
          _ ≤ (unifAvg (fun x => |f x|) * unifAvg (fun x => |f x| ^ 3)) ^ 2 := hsq1
          _ = (unifAvg (fun x => |f x|)) ^ 2 * (unifAvg (fun x => |f x| ^ 3)) ^ 2 := mul_pow _ _ 2
      have h2 : (unifAvg (fun x => |f x| ^ 3)) ^ 2 ≤
          (9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 3 := by
        calc (unifAvg (fun x => |f x| ^ 3)) ^ 2
            ≤ unifAvg (fun x => (f x) ^ 2) * unifAvg (fun x => (f x) ^ 4) := hcs2
          _ ≤ unifAvg (fun x => (f x) ^ 2) * ((9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 hpos.le
          _ = (9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 3 := by ring
      calc (unifAvg (fun x => (f x) ^ 2)) ^ 4
          ≤ (unifAvg (fun x => |f x|)) ^ 2 * ((9 : ℝ) ^ k * (unifAvg (fun x => (f x) ^ 2)) ^ 3) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (9 : ℝ) ^ k * (unifAvg (fun x => |f x|)) ^ 2 * (unifAvg (fun x => (f x) ^ 2)) ^ 3 := by
            ring
    have hpos3 : 0 < (unifAvg (fun x => (f x) ^ 2)) ^ 3 := pow_pos hpos 3
    have h4eq : (unifAvg (fun x => (f x) ^ 2)) ^ 4 =
        unifAvg (fun x => (f x) ^ 2) * (unifAvg (fun x => (f x) ^ 2)) ^ 3 := by ring
    rw [h4eq] at hpow4
    exact le_of_mul_le_mul_right hpow4 hpos3

/-- Product density of independent `{-1, 1}` signs of mean `β` relative to uniform measure. -/
private def prodDensity {m : ℕ} (β : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, (1 + β * bsign (x i))

private lemma prodDensity_nonneg {m : ℕ} {β : ℝ} (hβ : |β| ≤ 1) (x : Fin m → Bool) :
    0 ≤ prodDensity β x := by
  apply Finset.prod_nonneg
  intro i _
  have := abs_le.mp hβ
  cases x i <;> simp [bsign] <;> linarith

private lemma unifAvg_prodDensity {m : ℕ} (β : ℝ) : unifAvg (prodDensity (m := m) β) = 1 := by
  unfold prodDensity
  rw [unifAvg_prod (g := fun _ b => 1 + β * bsign b)]
  have h1 : ((1 + β * bsign true) + (1 + β * bsign false)) / 2 = 1 := by
    unfold bsign; norm_num; ring
  simp only [h1, Finset.prod_const_one]

/-- A signed measure within `ℓ₁` distance `1/32` of `β`-biased independent signs (`β ≥ 1/2`)
cannot have Fourier degree `k` with `128 * (k + 1) < m`. -/
private lemma low_degree_fourier_lower {m k : ℕ} {β : ℝ} (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β ≤ 1)
    {f : (Fin m → Bool) → ℝ}
    (hclose : unifAvg (fun x => |f x - prodDensity β x|) ≤ 1 / 32)
    (hdeg : ∀ S : Finset (Fin m), k < S.card → fHat f S = 0) :
    m ≤ 128 * (k + 1) := by
  by_contra hm_gt
  push Not at hm_gt
  have hm128 : (128 : ℝ) ≤ (m : ℝ) := by
    have : 128 ≤ m := by omega
    exact_mod_cast this
  have hβ_abs : |β| ≤ 1 := abs_le.mpr ⟨by linarith, hβ_hi⟩
  -- Event `E = {x | ∑ i, bsign (x i) ≥ β * m / 2}`.
  let indE : (Fin m → Bool) → ℝ := fun x =>
    if β * (m : ℝ) / 2 ≤ ∑ i : Fin m, bsign (x i) then 1 else 0
  let indEc : (Fin m → Bool) → ℝ := fun x =>
    if β * (m : ℝ) / 2 ≤ ∑ i : Fin m, bsign (x i) then 0 else 1
  -- Hoeffding bound under uniform measure: `P_U(E) ≤ exp(-β^2 m / 8)`.
  have hPU : unifAvg indE ≤ Real.exp (-β ^ 2 * (m : ℝ) / 8) := by
    let t : ℝ := β / 2
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have hpt : ∀ x : Fin m → Bool,
        indE x ≤ Real.exp (-t * (β * (m : ℝ) / 2)) *
          ∏ i : Fin m, Real.exp (t * bsign (x i)) := by
      intro x
      dsimp only [indE]
      split_ifs with h
      · rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
        have harg : 0 ≤ -t * (β * (m : ℝ) / 2) + t * ∑ i : Fin m, bsign (x i) := by
          nlinarith
        exact (Real.one_le_exp harg)
      · positivity
    have havg := unifAvg_mono hpt
    rw [unifAvg_const_mul, unifAvg_prod (g := fun _ b => Real.exp (t * bsign b))] at havg
    have hcosh : ∀ i : Fin m,
        (Real.exp (t * bsign true) + Real.exp (t * bsign false)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
      intro _
      have h1 : (Real.exp (t * bsign true) + Real.exp (t * bsign false)) / 2 =
          Real.cosh t - 0 * Real.sinh t := by
        simp [bsign, Real.cosh_eq]
      rw [h1]
      simpa using hoeffding_mgf (β := 0) (by norm_num) t
    have hprod_le : (∏ i : Fin m, (Real.exp (t * bsign true) + Real.exp (t * bsign false)) / 2) ≤
        Real.exp ((m : ℝ) * (t ^ 2 / 2)) := by
      calc (∏ i : Fin m, (Real.exp (t * bsign true) + Real.exp (t * bsign false)) / 2)
          ≤ ∏ _i : Fin m, Real.exp (t ^ 2 / 2) := by
            gcongr with i
            exact hcosh i
        _ = (Real.exp (t ^ 2 / 2)) ^ m := by simp
        _ = Real.exp ((m : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ m).symm
    calc unifAvg indE
        ≤ Real.exp (-t * (β * (m : ℝ) / 2)) * Real.exp ((m : ℝ) * (t ^ 2 / 2)) :=
          havg.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _))
      _ = Real.exp (-β ^ 2 * (m : ℝ) / 8) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  -- Hoeffding bound under `μ_β`: `P_{μ_β}(E^c) ≤ exp(-β^2 m / 8)`.
  have hPB : unifAvg (fun x => indEc x * prodDensity β x) ≤ Real.exp (-β ^ 2 * (m : ℝ) / 8) := by
    let t : ℝ := β / 2
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have hpt : ∀ x : Fin m → Bool,
        indEc x * prodDensity β x ≤ Real.exp (t * (β * (m : ℝ) / 2)) *
          ∏ i : Fin m, ((1 + β * bsign (x i)) * Real.exp (-t * bsign (x i))) := by
      intro x
      dsimp only [indEc]
      split_ifs with h
      · rw [zero_mul]
        refine mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => ?_)
        refine mul_nonneg ?_ (Real.exp_nonneg _)
        have := abs_le.mp hβ_abs
        cases x i <;> simp [bsign] <;> linarith
      · rw [one_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc,
          mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, ← Finset.mul_sum]
        have hlt : ∑ i : Fin m, bsign (x i) < β * (m : ℝ) / 2 := lt_of_not_ge h
        have harg : 0 ≤ t * (β * (m : ℝ) / 2) + (-t) * ∑ i : Fin m, bsign (x i) := by
          nlinarith
        have h1 : 1 ≤ Real.exp (t * (β * (m : ℝ) / 2) + (-t) * ∑ i : Fin m, bsign (x i)) :=
          Real.one_le_exp harg
        calc prodDensity β x = prodDensity β x * 1 := (mul_one _).symm
          _ ≤ prodDensity β x * Real.exp (t * (β * (m : ℝ) / 2) + (-t) * ∑ i : Fin m, bsign (x i)) :=
              mul_le_mul_of_nonneg_left h1 (prodDensity_nonneg hβ_abs x)
    have havg := unifAvg_mono hpt
    rw [unifAvg_const_mul,
      unifAvg_prod (g := fun _ b => (1 + β * bsign b) * Real.exp (-t * bsign b))] at havg
    have hmgf : ∀ i : Fin m,
        ((1 + β * bsign true) * Real.exp (-t * bsign true) +
         (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2 ≤
        Real.exp (-t * β + t ^ 2 / 2) := by
      intro _
      have h1 : ((1 + β * bsign true) * Real.exp (-t * bsign true) +
          (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2 =
          Real.cosh t - β * Real.sinh t := by
        simp [bsign, Real.cosh_eq, Real.sinh_eq]; ring
      rw [h1]
      exact hoeffding_mgf hβ_abs t
    have hprod_le : (∏ _i : Fin m,
        ((1 + β * bsign true) * Real.exp (-t * bsign true) +
         (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2) ≤
        Real.exp ((m : ℝ) * (-t * β + t ^ 2 / 2)) := by
      have hnn : 0 ≤ ((1 + β * bsign true) * Real.exp (-t * bsign true) +
          (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2 := by
        have := abs_le.mp hβ_abs
        have ha : 0 ≤ 1 + β * bsign true := by unfold bsign; norm_num; linarith
        have hb : 0 ≤ 1 + β * bsign false := by unfold bsign; norm_num; linarith
        exact div_nonneg (add_nonneg (mul_nonneg ha (Real.exp_nonneg _))
          (mul_nonneg hb (Real.exp_nonneg _))) (by norm_num)
      have hbase : ((1 + β * bsign true) * Real.exp (-t * bsign true) +
          (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2 ≤
          Real.exp (-t * β + t ^ 2 / 2) := by
        have h1 : ((1 + β * bsign true) * Real.exp (-t * bsign true) +
            (1 + β * bsign false) * Real.exp (-t * bsign false)) / 2 =
            Real.cosh t - β * Real.sinh t := by
          unfold bsign; simp [Real.cosh_eq, Real.sinh_eq]; ring
        rw [h1]
        exact hoeffding_mgf hβ_abs t
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc _ ≤ (Real.exp (-t * β + t ^ 2 / 2)) ^ m := pow_le_pow_left₀ hnn hbase m
        _ = Real.exp ((m : ℝ) * (-t * β + t ^ 2 / 2)) := (Real.exp_nat_mul _ m).symm
    calc unifAvg (fun x => indEc x * prodDensity β x)
        ≤ Real.exp (t * (β * (m : ℝ) / 2)) * Real.exp ((m : ℝ) * (-t * β + t ^ 2 / 2)) :=
          havg.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _))
      _ = Real.exp (-β ^ 2 * (m : ℝ) / 8) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  -- Lower bound on `E_U[f * indE]`.
  have hlow : 1 - 1 / 32 - Real.exp (-β ^ 2 * (m : ℝ) / 8) ≤ unifAvg (fun x => f x * indE x) := by
    have h1 : unifAvg (fun x => indE x * prodDensity β x) +
        unifAvg (fun x => indEc x * prodDensity β x) = 1 := by
      rw [← unifAvg_add]
      have hpt : ∀ x, indE x * prodDensity β x + indEc x * prodDensity β x = prodDensity β x := by
        intro x; dsimp only [indE, indEc]; split_ifs <;> ring
      simp_rw [hpt]
      exact unifAvg_prodDensity β
    have h2 : unifAvg (fun x => indE x * prodDensity β x - f x * indE x) ≤ 1 / 32 := by
      calc unifAvg (fun x => indE x * prodDensity β x - f x * indE x)
          ≤ unifAvg (fun x => |f x - prodDensity β x|) := by
            apply unifAvg_mono
            intro x
            dsimp only [indE]
            split_ifs
            · have := neg_le_abs (f x - prodDensity β x)
              linarith
            · simp [abs_nonneg]
        _ ≤ 1 / 32 := hclose
    rw [unifAvg_sub] at h2
    linarith
  -- Upper bound on `E_U[f * indE]` via Cauchy-Schwarz + `l2_sq_le_nine_pow_mul_l1_sq`.
  have hl1 : unifAvg (fun x => |f x|) ≤ 33 / 32 := by
    have hpt : ∀ x, |f x| ≤ prodDensity β x + |f x - prodDensity β x| := fun x => by
      have hnn := prodDensity_nonneg hβ_abs x
      have htri := abs_add_le (f x - prodDensity β x) (prodDensity β x)
      rw [sub_add_cancel, abs_of_nonneg hnn] at htri
      linarith
    have := unifAvg_mono hpt
    rw [unifAvg_add, unifAvg_prodDensity] at this
    linarith
  have hup : unifAvg (fun x => f x * indE x) ≤
      (33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-β ^ 2 * (m : ℝ) / 16) := by
    have hcs : (unifAvg (fun x => f x * indE x)) ^ 2 ≤
        unifAvg (fun x => (f x) ^ 2) * unifAvg indE := by
      unfold unifAvg
      rw [div_pow, div_mul_div_comm, ← sq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → Bool)) f indE
      have hind : ∀ x, (indE x) ^ 2 = indE x := fun x => by dsimp only [indE]; split_ifs <;> norm_num
      simpa only [hind] using h
    have hsq : (unifAvg (fun x => f x * indE x)) ^ 2 ≤
        ((33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-β ^ 2 * (m : ℝ) / 16)) ^ 2 := by
      have hl2 := l2_sq_le_nine_pow_mul_l1_sq hdeg
      have hl1_sq : (unifAvg (fun x => |f x|)) ^ 2 ≤ (33 / 32 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (unifAvg_nonneg fun _ => abs_nonneg _) hl1 2
      have hprod1 : unifAvg (fun x => (f x) ^ 2) ≤ (9 : ℝ) ^ k * (33 / 32 : ℝ) ^ 2 :=
        hl2.trans (mul_le_mul_of_nonneg_left hl1_sq (by positivity))
      calc (unifAvg (fun x => f x * indE x)) ^ 2
          ≤ ((9 : ℝ) ^ k * (33 / 32 : ℝ) ^ 2) * Real.exp (-β ^ 2 * (m : ℝ) / 8) :=
            hcs.trans (mul_le_mul hprod1 hPU (unifAvg_nonneg fun x => by dsimp only [indE]; split_ifs <;> norm_num) (by positivity))
        _ = ((33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-β ^ 2 * (m : ℝ) / 16)) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2, pow_mul]
            have hexp2 : Real.exp (-β ^ 2 * (m : ℝ) / 8) = Real.exp ((2 : ℕ) * (-β ^ 2 * (m : ℝ) / 16)) := by
              congr 1; push_cast; ring
            rw [hexp2]
            norm_num
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  -- Numeric contradiction: `e^(-β^2 m / 8) ≤ e^(-4) < 1/32` and `3^k < (1/2) e^(m/64)`.
  have hβsq : (1 / 4 : ℝ) ≤ β ^ 2 := by nlinarith
  have hm8 : (4 : ℝ) ≤ β ^ 2 * (m : ℝ) / 8 := by nlinarith
  have hexp4 : Real.exp (-β ^ 2 * (m : ℝ) / 8) ≤ 1 / 32 := by
    have h1 : Real.exp (-β ^ 2 * (m : ℝ) / 8) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (32 : ℝ) ≤ Real.exp 4 := by
      have he := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this
      linarith
    calc Real.exp (-β ^ 2 * (m : ℝ) / 8) ≤ Real.exp (-4) := h1
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hcomb : (15 / 16 : ℝ) ≤ (33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-(m : ℝ) / 64) := by
    have h1 : Real.exp (-β ^ 2 * (m : ℝ) / 16) ≤ Real.exp (-(m : ℝ) / 64) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 := hlow.trans hup
    have h3 : (33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-β ^ 2 * (m : ℝ) / 16) ≤
        (33 / 32 : ℝ) * (3 : ℝ) ^ k * Real.exp (-(m : ℝ) / 64) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h3k_ge : (30 / 33 : ℝ) * Real.exp ((m : ℝ) / 64) ≤ (3 : ℝ) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_nonneg ((m : ℝ) / 64))
    rw [mul_assoc, ← Real.exp_add] at hmul
    have h0 : -(m : ℝ) / 64 + (m : ℝ) / 64 = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at hmul
    linarith
  -- Since `m > 128 * (k + 1)`, `(m : ℝ) / 64 > 2 * (k + 1) = 2 * k + 2`.
  have hm_real : (128 * (k + 1) : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
  have hexp_gt : Real.exp (2 * (k : ℝ) + 2) < Real.exp ((m : ℝ) / 64) :=
    Real.exp_lt_exp.mpr (by linarith)
  have h3k_le : (3 : ℝ) ^ k ≤ Real.exp (2 * (k : ℝ)) := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    calc (3 : ℝ) ^ k ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h3 k
      _ = Real.exp ((k : ℝ) * 2) := (Real.exp_nat_mul 2 k).symm
      _ = Real.exp (2 * (k : ℝ)) := by ring_nf
  have he2 : (2 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hcontr : (30 / 33 : ℝ) * Real.exp (2 * (k : ℝ) + 2) > Real.exp (2 * (k : ℝ)) := by
    rw [Real.exp_add]
    have hpos := Real.exp_pos (2 * (k : ℝ))
    nlinarith
  linarith

/-! ## Section 4: Sparse local witness via odd Taylor-sine blocks -/

/-- Evaluation of a multilinear polynomial represented by its monomial coefficients `c`. -/
private def evalML {α : Type*} [Fintype α] (c : Finset α → ℝ) (x : α → ℝ) : ℝ :=
  ∑ S : Finset α, c S * ∏ i ∈ S, x i

/-- A multilinear polynomial bounded by `B` on the Boolean cube `{-1, 1}^α` is bounded by `B`
on the entire real cube `[-1, 1]^α`. -/
private lemma abs_evalML_le_of_bool {α : Type*} [Fintype α] [DecidableEq α]
    {c : Finset α → ℝ} {B : ℝ}
    (hbool : ∀ y : α → Bool, |evalML c (fun i => bsign (y i))| ≤ B)
    {x : α → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |evalML c x| ≤ B := by
  let w : (α → Bool) → ℝ := fun y => ∏ i : α, ((1 + x i * bsign (y i)) / 2)
  have hw_nn : ∀ y, 0 ≤ w y := by
    intro y
    apply Finset.prod_nonneg
    intro i _
    have hi := abs_le.mp (hx i)
    cases y i <;> simp [bsign] <;> linarith
  have hw_sum : ∑ y : α → Bool, w y = 1 := by
    have hps := (Fintype.prod_sum (fun (i : α) (b : Bool) => (1 + x i * bsign b) / 2)).symm
    change (∑ y : α → Bool, ∏ i : α, (1 + x i * bsign (y i)) / 2) = 1
    rw [hps]
    have h1 : ∀ i : α, ∑ b : Bool, (1 + x i * bsign b) / 2 = 1 := fun i => by
      rw [Fintype.sum_bool]; simp only [bsign, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [h1]
    exact Finset.prod_const_one
  have hmon : ∀ S : Finset α,
      ∑ y : α → Bool, w y * (∏ i ∈ S, bsign (y i)) = ∏ i ∈ S, x i := by
    intro S
    have hrew : ∀ y : α → Bool, w y * (∏ i ∈ S, bsign (y i)) =
        ∏ i : α, (((1 + x i * bsign (y i)) / 2) * (if i ∈ S then bsign (y i) else 1)) := by
      intro y
      dsimp only [w]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (i : α) (b : Bool) =>
      ((1 + x i * bsign b) / 2) * (if i ∈ S then bsign b else 1))]
    have hfac : ∀ i : α,
        (∑ b : Bool, ((1 + x i * bsign b) / 2) * (if i ∈ S then bsign b else 1)) =
        if i ∈ S then x i else 1 := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S <;> simp [hi, bsign] <;> ring
    simp_rw [hfac]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have heq : evalML c x = ∑ y : α → Bool, w y * evalML c (fun i => bsign (y i)) := by
    simp only [evalML, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [← hmon S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _; ring
  rw [heq]
  calc |∑ y : α → Bool, w y * evalML c (fun i => bsign (y i))|
      ≤ ∑ y : α → Bool, |w y * evalML c (fun i => bsign (y i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : α → Bool, w y * |evalML c (fun i => bsign (y i))| := by
          apply Finset.sum_congr rfl; intro y _; rw [abs_mul, abs_of_nonneg (hw_nn y)]
    _ ≤ ∑ y : α → Bool, w y * B :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbool y) (hw_nn y)
    _ = B := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- The set of coordinates occurring an odd number of times in `f : Fin d → Fin s`. -/
private def oddSupp {s d : ℕ} (f : Fin d → Fin s) : Finset (Fin s) :=
  univ.filter (fun u => Odd (univ.filter (fun k : Fin d => f k = u)).card)

private lemma oddSupp_card_le {s d : ℕ} (f : Fin d → Fin s) : (oddSupp f).card ≤ d := by
  have hsum : (∑ u : Fin s, (univ.filter (fun k : Fin d => f k = u)).card) = d := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin d)))
      (t := (univ : Finset (Fin s))) (f := f) (fun _ _ => mem_univ _)
    simpa using h.symm
  calc (oddSupp f).card
      = ∑ _u ∈ oddSupp f, 1 := by simp
    _ ≤ ∑ u ∈ oddSupp f, (univ.filter (fun k : Fin d => f k = u)).card := by
          apply Finset.sum_le_sum
          intro u hu
          rw [oddSupp, mem_filter] at hu
          obtain ⟨m, hm⟩ := hu.2
          omega
    _ ≤ ∑ u : Fin s, (univ.filter (fun k : Fin d => f k = u)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = d := hsum

private lemma oddSupp_ne_empty_of_odd {s d : ℕ} (hd : Odd d) (f : Fin d → Fin s) :
    oddSupp f ≠ ∅ := by
  intro hemp
  have heven : ∀ u : Fin s, Even (univ.filter (fun k : Fin d => f k = u)).card := by
    intro u
    have hnot : u ∉ oddSupp f := by rw [hemp]; simp
    rw [oddSupp, mem_filter] at hnot
    exact Nat.not_odd_iff_even.mp (fun h => hnot ⟨mem_univ u, h⟩)
  have hsum_even : Even (∑ u : Fin s, (univ.filter (fun k : Fin d => f k = u)).card) := by
    have h2 : ∀ u : Fin s, 2 ∣ (univ.filter (fun k : Fin d => f k = u)).card := fun u =>
      even_iff_two_dvd.mp (heven u)
    exact even_iff_two_dvd.mpr (Finset.dvd_sum fun u _ => h2 u)
  have hsum : (∑ u : Fin s, (univ.filter (fun k : Fin d => f k = u)).card) = d := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin d)))
      (t := (univ : Finset (Fin s))) (f := f) (fun _ _ => mem_univ _)
    simpa using h.symm
  rw [hsum] at hsum_even
  exact (Nat.not_odd_iff_even.mpr hsum_even) hd

private lemma prod_bsign_eq_oddSupp {s d : ℕ} (f : Fin d → Fin s) (y : Fin s → Bool) :
    (∏ k : Fin d, bsign (y (f k))) = ∏ u ∈ oddSupp f, bsign (y u) := by
  have hfib : (∏ k : Fin d, bsign (y (f k))) =
      ∏ u : Fin s, (bsign (y u)) ^ (univ.filter (fun k : Fin d => f k = u)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := (univ : Finset (Fin s)))
      (g := f) (fun _ _ => mem_univ _)]
    apply Finset.prod_congr rfl
    intro u _
    have hcongr : (∏ k ∈ univ.filter (fun k : Fin d => f k = u), bsign (y (f k))) =
        ∏ _k ∈ univ.filter (fun k : Fin d => f k = u), bsign (y u) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]
    rw [hcongr, Finset.prod_const]
  rw [hfib, ← Finset.prod_filter_mul_prod_filter_not univ
    (fun u : Fin s => Odd (univ.filter (fun k : Fin d => f k = u)).card)]
  have hodd : (∏ u ∈ oddSupp f, (bsign (y u)) ^ (univ.filter (fun k : Fin d => f k = u)).card) =
      ∏ u ∈ oddSupp f, bsign (y u) := by
    apply Finset.prod_congr rfl
    intro u hu
    obtain ⟨m, hm⟩ := (mem_filter.mp hu).2
    rw [hm, pow_succ, pow_mul, bsign_sq, one_pow, one_mul]
  have heven : (∏ u ∈ univ.filter (fun u : Fin s => ¬Odd (univ.filter (fun k : Fin d => f k = u)).card),
      (bsign (y u)) ^ (univ.filter (fun k : Fin d => f k = u)).card) = 1 := by
    apply Finset.prod_eq_one
    intro u hu
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp (mem_filter.mp hu).2
    rw [hm, ← two_mul, pow_mul, bsign_sq, one_pow]
  change (∏ u ∈ oddSupp f, _) * _ = _
  rw [hodd, heven, mul_one]

/-- Multilinearization of `(∑ u : Fin s, z u) ^ d` on `{-1, 1}^s`. -/
private def mlPow (s d : ℕ) (S : Finset (Fin s)) : ℝ :=
  (((univ : Finset (Fin d → Fin s)).filter (fun f => oddSupp f = S)).card : ℝ)

private lemma evalML_mlPow (s d : ℕ) (y : Fin s → Bool) :
    evalML (mlPow s d) (fun u => bsign (y u)) = (∑ u : Fin s, bsign (y u)) ^ d := by
  have hpow : (∑ u : Fin s, bsign (y u)) ^ d =
      ∑ f : Fin d → Fin s, ∏ k : Fin d, bsign (y (f k)) := by
    simpa [Fintype.piFinset_univ] using (Finset.sum_pow' (s := (univ : Finset (Fin s)))
      (f := fun u => bsign (y u)) d)
  rw [hpow]
  simp_rw [prod_bsign_eq_oddSupp]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Finset (Fin s))))
    (g := oddSupp) (fun _ _ => mem_univ _)]
  unfold evalML mlPow
  apply Finset.sum_congr rfl
  intro S _
  have hcongr : (∑ f ∈ univ.filter (fun f : Fin d → Fin s => oddSupp f = S),
      ∏ u ∈ oddSupp f, bsign (y u)) =
      ∑ _f ∈ univ.filter (fun f : Fin d → Fin s => oddSupp f = S),
      ∏ u ∈ S, bsign (y u) := by
    apply Finset.sum_congr rfl
    intro f hf; rw [(mem_filter.mp hf).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma mlPow_eq_zero_of_gt {s d : ℕ} {S : Finset (Fin s)} (hS : d < S.card) :
    mlPow s d S = 0 := by
  unfold mlPow
  have hemp : (univ : Finset (Fin d → Fin s)).filter (fun f => oddSupp f = S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _ heq
    have := oddSupp_card_le f
    rw [heq] at this
    omega
  rw [hemp]; simp

private lemma mlPow_empty_of_odd {s d : ℕ} (hd : Odd d) : mlPow s d ∅ = 0 := by
  unfold mlPow
  have hemp : (univ : Finset (Fin d → Fin s)).filter (fun f => oddSupp f = ∅) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _ heq
    exact oddSupp_ne_empty_of_odd hd f heq
  rw [hemp]; simp

/-- Variance of `∑ u : Fin s, bsign (y u)` under `b`-biased independent signs. -/
private lemma biased_sum_variance (s : ℕ) (b : ℝ) :
    unifAvg (fun y : Fin s → Bool =>
      prodDensity b y * ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2) =
    (s : ℝ) * (1 - b ^ 2) := by
  have hrew : ∀ y : Fin s → Bool,
      ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2 =
      ∑ u : Fin s, ∑ v : Fin s, (bsign (y u) - b) * (bsign (y v) - b) := by
    intro y
    have h1 : (∑ u : Fin s, bsign (y u)) - (s : ℝ) * b = ∑ u : Fin s, (bsign (y u) - b) := by
      rw [Finset.sum_sub_distrib]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
  simp_rw [hrew]
  have hlin : ∀ (F : Fin s → (Fin s → Bool) → ℝ),
      unifAvg (fun y => ∑ a : Fin s, F a y) = ∑ a : Fin s, unifAvg (F a) := by
    intro F
    unfold unifAvg
    rw [Finset.sum_comm]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have h1 : unifAvg (fun y : Fin s → Bool =>
      prodDensity b y * ∑ u : Fin s, ∑ v : Fin s, (bsign (y u) - b) * (bsign (y v) - b)) =
      ∑ u : Fin s, ∑ v : Fin s,
        unifAvg (fun y => prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b))) := by
    have hstep1 : unifAvg (fun y : Fin s → Bool =>
        prodDensity b y * ∑ u : Fin s, ∑ v : Fin s, (bsign (y u) - b) * (bsign (y v) - b)) =
        unifAvg (fun y : Fin s → Bool => ∑ u : Fin s, ∑ v : Fin s,
          prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b))) := by
      congr 1; funext y; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    rw [hstep1]
    refine (hlin (fun u y => ∑ v : Fin s,
      prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b)))).trans ?_
    apply Finset.sum_congr rfl
    intro u _
    exact hlin (fun v y =>
      prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b)))
  refine h1.trans ?_
  have hpair : ∀ u v : Fin s,
      unifAvg (fun y => prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b))) =
      if u = v then 1 - b ^ 2 else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
      have hprod : ∀ y : Fin s → Bool,
          prodDensity b y * ((bsign (y u) - b) * (bsign (y u) - b)) =
          ∏ i : Fin s, (if i = u then (1 + b * bsign (y i)) * (bsign (y i) - b) ^ 2
            else 1 + b * bsign (y i)) := by
        intro y
        unfold prodDensity
        rw [← Finset.mul_prod_erase _ _ (mem_univ u)]
        symm
        rw [← Finset.mul_prod_erase _ _ (mem_univ u), ite_eq_left rfl]
        have hrest : (∏ i ∈ (univ : Finset (Fin s)).erase u,
            if i = u then (1 + b * bsign (y i)) * (bsign (y i) - b) ^ 2 else 1 + b * bsign (y i)) =
            ∏ i ∈ (univ : Finset (Fin s)).erase u, (1 + b * bsign (y i)) := by
          apply Finset.prod_congr rfl
          intro i hi; rw [ite_eq_right (mem_erase.mp hi).1]
        rw [hrest, sq]; ring
      have havg : unifAvg (fun y : Fin s → Bool => prodDensity b y * ((bsign (y u) - b) * (bsign (y u) - b))) =
          ∏ i : Fin s, (((if i = u then (1 + b * bsign true) * (bsign true - b) ^ 2 else 1 + b * bsign true) +
            (if i = u then (1 + b * bsign false) * (bsign false - b) ^ 2 else 1 + b * bsign false)) / 2) := by
        simpa only [hprod] using unifAvg_prod (g := fun i z =>
          if i = u then (1 + b * bsign z) * (bsign z - b) ^ 2 else 1 + b * bsign z)
      rw [havg]
      have hfac : ∀ i : Fin s,
          (((if i = u then (1 + b * bsign true) * (bsign true - b) ^ 2 else 1 + b * bsign true) +
            (if i = u then (1 + b * bsign false) * (bsign false - b) ^ 2 else 1 + b * bsign false)) / 2) =
          if i = u then 1 - b ^ 2 else 1 := by
        intro i
        by_cases hi : i = u
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]; unfold bsign; norm_num; ring
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]; unfold bsign; norm_num; ring
      simp_rw [hfac]
      rw [Finset.prod_ite_eq', ite_eq_left (mem_univ u)]
    · rw [ite_eq_right huv]
      have hprod : ∀ y : Fin s → Bool,
          prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b)) =
          ∏ i : Fin s, (if i = u then (1 + b * bsign (y i)) * (bsign (y i) - b)
            else if i = v then (1 + b * bsign (y i)) * (bsign (y i) - b)
            else 1 + b * bsign (y i)) := by
        intro y
        unfold prodDensity
        have hve : v ∈ (univ : Finset (Fin s)).erase u := mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩
        rw [← Finset.mul_prod_erase _ _ (mem_univ u), ← Finset.mul_prod_erase _ _ hve]
        symm
        rw [← Finset.mul_prod_erase _ _ (mem_univ u), ite_eq_left rfl,
          ← Finset.mul_prod_erase _ _ hve, ite_eq_right (Ne.symm huv), ite_eq_left rfl]
        have hrest : (∏ i ∈ ((univ : Finset (Fin s)).erase u).erase v,
            if i = u then (1 + b * bsign (y i)) * (bsign (y i) - b)
            else if i = v then (1 + b * bsign (y i)) * (bsign (y i) - b)
            else 1 + b * bsign (y i)) =
            ∏ i ∈ ((univ : Finset (Fin s)).erase u).erase v, (1 + b * bsign (y i)) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [ite_eq_right (mem_erase.mp (mem_erase.mp hi).2).1, ite_eq_right (mem_erase.mp hi).1]
        rw [hrest]; ring
      have havg : unifAvg (fun y : Fin s → Bool => prodDensity b y * ((bsign (y u) - b) * (bsign (y v) - b))) =
          ∏ i : Fin s, (((if i = u then (1 + b * bsign true) * (bsign true - b)
              else if i = v then (1 + b * bsign true) * (bsign true - b) else 1 + b * bsign true) +
            (if i = u then (1 + b * bsign false) * (bsign false - b)
              else if i = v then (1 + b * bsign false) * (bsign false - b) else 1 + b * bsign false)) / 2) := by
        simpa only [hprod] using unifAvg_prod (g := fun i z =>
          if i = u then (1 + b * bsign z) * (bsign z - b)
          else if i = v then (1 + b * bsign z) * (bsign z - b) else 1 + b * bsign z)
      rw [havg]
      apply Finset.prod_eq_zero (mem_univ u)
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold bsign; norm_num; ring
  simp_rw [hpair]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The odd Taylor-sine block multilinear polynomial on `s = ⌈4 / b²⌉` coordinates for `0 < b ≤ 1/8`. -/
private lemma exists_sparse_block {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    let s : ℕ := Nat.ceil (4 / b ^ 2)
    ∃ h : Finset (Fin s) → ℝ,
      h ∅ = 0 ∧
      (∀ S, h S ≠ 0 → (S.card : ℝ) ≤ 4 * b * (s : ℝ)) ∧
      (∀ x : Fin s → ℝ, (∀ u, |x u| ≤ 1) → |evalML h x| ≤ 1) ∧
      (1 / 2 : ℝ) ≤ unifAvg (fun y => prodDensity b y * evalML h (fun u => bsign (y u))) ∧
      unifAvg (fun y => prodDensity b y * evalML h (fun u => bsign (y u))) ≤ 1 := by
  intro s
  let m_tay : ℕ := Nat.ceil (2 * Real.pi / b)
  have hs_ge : 4 / b ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_pos : (0 : ℝ) < s := by
    have : (0 : ℝ) < 4 / b ^ 2 := by positivity
    linarith
  have hm_ge : 2 * Real.pi / b ≤ (m_tay : ℝ) := Nat.le_ceil _
  have hm_lt : (m_tay : ℝ) < 2 * Real.pi / b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  let h : Finset (Fin s) → ℝ := fun S =>
    (16 / 17 : ℝ) * ∑ k ∈ range m_tay,
      ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
        (Real.pi / (2 * (s : ℝ) * b)) ^ (2 * k + 1) * mlPow s (2 * k + 1) S
  have heval_bool : ∀ y : Fin s → Bool,
      evalML h (fun u => bsign (y u)) =
        (16 / 17 : ℝ) * ∑ k ∈ range m_tay,
          (-1 : ℝ) ^ k * (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) ^ (2 * k + 1) /
            ((2 * k + 1).factorial : ℝ) := by
    intro y
    unfold evalML
    dsimp only [h]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hinner : (∑ S : Finset (Fin s),
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          ((Real.pi / (2 * ((s : ℝ) * b))) ^ (2 * k + 1) * mlPow s (2 * k + 1) S) *
          ∏ u ∈ S, bsign (y u)) =
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          (Real.pi / (2 * (s : ℝ) * b)) ^ (2 * k + 1) *
          evalML (mlPow s (2 * k + 1)) (fun u => bsign (y u)) := by
      unfold evalML
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _; ring
    rw [hinner, evalML_mlPow, mul_assoc, ← mul_pow]
    have hmul : Real.pi / (2 * (s : ℝ) * b) * ∑ u : Fin s, bsign (y u) =
        Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * ((s : ℝ) * b)) := by ring
    rw [hmul, div_mul_eq_mul_div]
  -- Taylor remainder on every Boolean point `y` is at most `1 / 16`.
  have htaylor : ∀ y : Fin s → Bool,
      |Real.sin (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) -
        ∑ k ∈ range m_tay,
          (-1 : ℝ) ^ k * (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) ^ (2 * k + 1) /
            ((2 * k + 1).factorial : ℝ)| ≤ 1 / 16 := by
    intro y
    let U : ℝ := Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)
    have hU : |U| ≤ Real.pi / (2 * b) := by
      dsimp only [U]
      have hsum_le : |∑ u : Fin s, bsign (y u)| ≤ (s : ℝ) := by
        calc |∑ u : Fin s, bsign (y u)|
            ≤ ∑ u : Fin s, |bsign (y u)| := Finset.abs_sum_le_sum_abs _ _
          _ = (s : ℝ) := by simp [abs_bsign]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * (s : ℝ) * b)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.pi * |∑ u : Fin s, bsign (y u)| ≤ Real.pi * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le Real.pi_pos.le
      nlinarith
    have hrem := (sin_cos_taylor_remainder m_tay).2 U
    have hfac := div_three_pow_le_factorial (2 * m_tay + 1)
    have hD_ge : 4 * Real.pi / b ≤ ((2 * m_tay + 1 : ℕ) : ℝ) := by
      have h42 : 4 * Real.pi / b = 2 * (2 * Real.pi / b) := by ring
      push_cast; linarith
    have hD_ge3 : 3 ≤ 2 * m_tay + 1 := by
      have : (1 : ℝ) ≤ (m_tay : ℝ) := by
        have h48 : (48 : ℝ) < 2 * Real.pi / b := by
          rw [lt_div_iff₀ hb0]; nlinarith
        linarith
      have : 1 ≤ m_tay := by exact_mod_cast this
      omega
    have hratio : 3 * |U| / ((2 * m_tay + 1 : ℕ) : ℝ) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 3 * |U| * 8 ≤ 12 * Real.pi / b := by
        have := mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 24)
        have h24 : 24 * (Real.pi / (2 * b)) = 12 * Real.pi / b := by ring
        linarith
      have h12 : 12 * Real.pi / b = 3 * (4 * Real.pi / b) := by ring
      linarith
    have hbound : |U| ^ (2 * m_tay + 1) / ((2 * m_tay + 1).factorial : ℝ) ≤ (3 / 8 : ℝ) ^ (2 * m_tay + 1) := by
      have hpow_le : (3 * |U| / ((2 * m_tay + 1 : ℕ) : ℝ)) ^ (2 * m_tay + 1) ≤
          (3 / 8 : ℝ) ^ (2 * m_tay + 1) :=
        pow_le_pow_left₀ (by positivity) hratio _
      calc |U| ^ (2 * m_tay + 1) / ((2 * m_tay + 1).factorial : ℝ)
          ≤ |U| ^ (2 * m_tay + 1) / (((2 * m_tay + 1 : ℕ) : ℝ) / 3) ^ (2 * m_tay + 1) := by
            gcongr
        _ = (3 * |U| / ((2 * m_tay + 1 : ℕ) : ℝ)) ^ (2 * m_tay + 1) := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (3 / 8 : ℝ) ^ (2 * m_tay + 1) := hpow_le
    have h38 : (3 / 8 : ℝ) ^ (2 * m_tay + 1) ≤ 1 / 16 := by
      calc (3 / 8 : ℝ) ^ (2 * m_tay + 1)
          ≤ (3 / 8 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD_ge3
        _ ≤ 1 / 16 := by norm_num
    exact hrem.trans (hbound.trans h38)
  have hbool_le : ∀ y : Fin s → Bool, |evalML h (fun u => bsign (y u))| ≤ 1 := by
    intro y
    rw [heval_bool y, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 17)]
    have ht := htaylor y
    have hsin := Real.abs_sin_le_one (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b))
    have htri := abs_sub_abs_le_abs_sub
      (∑ k ∈ range m_tay, (-1 : ℝ) ^ k *
        (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ))
      (Real.sin (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)))
    rw [abs_sub_comm] at htri
    linarith
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h ∅ = 0`
    dsimp only [h]
    have hzero : ∀ k ∈ range m_tay,
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          (Real.pi / (2 * (s : ℝ) * b)) ^ (2 * k + 1) * mlPow s (2 * k + 1) ∅ = 0 := by
      intro k _
      rw [mlPow_empty_of_odd ⟨k, rfl⟩, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · -- Degree bound: `S.card ≤ 4 * b * s`
    intro S hS
    by_contra hgt
    push Not at hgt
    apply hS
    dsimp only [h]
    have hzero : ∀ k ∈ range m_tay,
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          (Real.pi / (2 * (s : ℝ) * b)) ^ (2 * k + 1) * mlPow s (2 * k + 1) S = 0 := by
      intro k hk
      rw [mem_range] at hk
      have hle : ((2 * k + 1 : ℕ) : ℝ) < (S.card : ℝ) := by
        have h4bs : 16 / b ≤ 4 * b * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ 4 * b)
          have hsimp : 4 * b * (4 / b ^ 2) = 16 / b := by field_simp; ring
          linarith
        have h2m : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * (m_tay : ℝ) := by
          have : 2 * k + 1 ≤ 2 * m_tay := by omega
          exact_mod_cast this
        have h16 : 2 * (m_tay : ℝ) ≤ 16 / b := by
          have h1 : 2 * (2 * Real.pi / b + 1) ≤ 16 / b := by
            rw [le_div_iff₀ hb0]
            have h2 : 2 * (2 * Real.pi / b + 1) * b = 4 * Real.pi + 2 * b := by field_simp; ring
            linarith
          linarith
        linarith
      have hlt : 2 * k + 1 < S.card := by exact_mod_cast hle
      rw [mlPow_eq_zero_of_gt hlt, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · -- Real-cube bound `|evalML h x| ≤ 1`
    intro x hx
    exact abs_evalML_le_of_bool hbool_le hx
  · -- Biased expectation `≥ 1 / 2`
    have hsin_ge : ∀ y : Fin s → Bool,
        1 - (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b) - Real.pi / 2) ^ 2 / 2 ≤
        Real.sin (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) := by
      intro y
      have hsc : Real.sin (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b)) =
          Real.cos (Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b) - Real.pi / 2) := by
        rw [Real.cos_sub_pi_div_two]
      rw [hsc]
      exact Real.one_sub_sq_div_two_le_cos
    have hpt : ∀ y : Fin s → Bool,
        (16 / 17 : ℝ) * (15 / 16 - (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 *
          ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2) ≤
        evalML h (fun u => bsign (y u)) := by
      intro y
      rw [heval_bool y]
      have ht := (abs_le.mp (htaylor y)).2
      have hsg := hsin_ge y
      have hdiff : Real.pi * (∑ u : Fin s, bsign (y u)) / (2 * (s : ℝ) * b) - Real.pi / 2 =
          (Real.pi / (2 * (s : ℝ) * b)) * ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) := by
        field_simp [hs_pos.ne', hb0.ne']
      rw [hdiff, mul_pow] at hsg
      linarith
    have havg := unifAvg_mono (fun y =>
      mul_le_mul_of_nonneg_left (hpt y) (prodDensity_nonneg (β := b) (abs_le.mpr ⟨by linarith, by linarith⟩) y))
    have hlhs : unifAvg (fun y : Fin s → Bool =>
        prodDensity b y * ((16 / 17 : ℝ) * (15 / 16 - (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 *
          ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2))) =
        (16 / 17 : ℝ) * (15 / 16 - (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 * ((s : ℝ) * (1 - b ^ 2))) := by
      have hrew : ∀ y : Fin s → Bool,
          prodDensity b y * ((16 / 17 : ℝ) * (15 / 16 - (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 *
            ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2)) =
          (16 / 17 : ℝ) * (15 / 16) * prodDensity b y -
          (16 / 17 : ℝ) * ((Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2) *
            (prodDensity b y * ((∑ u : Fin s, bsign (y u)) - (s : ℝ) * b) ^ 2) := fun y => by ring
      simp_rw [hrew]
      rw [unifAvg_sub, unifAvg_const_mul, unifAvg_const_mul, unifAvg_prodDensity, biased_sum_variance]
      ring
    rw [hlhs] at havg
    have hvar : (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 * ((s : ℝ) * (1 - b ^ 2)) ≤ 5 / 16 := by
      have h1 : (Real.pi / (2 * (s : ℝ) * b)) ^ 2 / 2 * ((s : ℝ) * (1 - b ^ 2)) =
          (Real.pi ^ 2 / (8 * (s : ℝ) * b ^ 2)) * (1 - b ^ 2) := by
        field_simp [hs_pos.ne', hb0.ne']; ring
      rw [h1]
      have hsb : 4 ≤ (s : ℝ) * b ^ 2 := by
        have := mul_le_mul_of_nonneg_right hs_ge (by positivity : 0 ≤ b ^ 2)
        have hsimp : 4 / b ^ 2 * b ^ 2 = 4 := by field_simp [hb0.ne']
        linarith
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      have hfrac : Real.pi ^ 2 / (8 * (s : ℝ) * b ^ 2) ≤ 10 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h1b : 1 - b ^ 2 ≤ 1 := by nlinarith
      have h1b_nn : 0 ≤ 1 - b ^ 2 := by nlinarith
      nlinarith
    linarith
  · -- Biased expectation `≤ 1`
    calc unifAvg (fun y => prodDensity b y * evalML h (fun u => bsign (y u)))
        ≤ unifAvg (prodDensity b) := by
          apply unifAvg_mono
          intro y
          have hnn := prodDensity_nonneg (β := b) (abs_le.mpr ⟨by linarith, by linarith⟩) y
          have hle := (abs_le.mp (hbool_le y)).2
          nlinarith
      _ = 1 := unifAvg_prodDensity b

/-! ## Section 5: Weighted degree, tensor-product model, and Theorem 1''' -/

/-- The sign plateau `P = [-1, -1/3] ∪ [1/3, 1]`. -/
def IsPlateau (x : ℝ) : Prop :=
  1 / 3 ≤ |x| ∧ |x| ≤ 1

/-- Sign function on `ℝ`, agreeing with `sgn` on the sign plateau `P`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Weighted degree of a multivariate real polynomial with respect to coordinate weights `w`. -/
noncomputable def wdeg {ι : Type*} (w : ι → ℝ) (p : MvPolynomial ι ℝ) : ℝ :=
  if h : p.support.Nonempty then
    p.support.sup' h (fun m => ∑ i ∈ m.support, (m i : ℝ) * w i)
  else 0

/-- Evaluation of a global multilinear polynomial on classes `I g`. -/
def evalMulti {G : Type*} {I : G → Type*} [Fintype G] [DecidableEq G] [∀ g, Fintype (I g)]
    (c : (∀ g, Finset (I g)) → ℝ) (x : ∀ g, I g → ℝ) : ℝ :=
  ∑ S : ∀ g, Finset (I g), c S * ∏ g : G, ∏ i ∈ S g, x g i

/-- Action of a tensor product `A = ⊗_g A_g` of classwise linear maps on a multilinear polynomial. -/
noncomputable def tensorApply {G : Type*} {I : G → Type*} [Fintype G] [DecidableEq G]
    [∀ g, Fintype (I g)]
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ)
    (c : (∀ g, Finset (I g)) → ℝ) : MvPolynomial (Σ g, I g) ℝ :=
  ∑ S : ∀ g, Finset (I g),
    MvPolynomial.C (c S) * ∏ g : G, MvPolynomial.rename (Sigma.mk g) (A g (S g))

private lemma wdeg_nonneg {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : MvPolynomial ι ℝ) :
    0 ≤ wdeg w p := by
  unfold wdeg
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have hnn : 0 ≤ ∑ i ∈ m.support, (m i : ℝ) * w i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
    exact hnn.trans (Finset.le_sup' (f := fun m : ι →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w i) hm)
  · exact le_rfl

private lemma le_wdeg_of_mem_support {ι : Type*} {w : ι → ℝ} {p : MvPolynomial ι ℝ}
    {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    (∑ i ∈ m.support, (m i : ℝ) * w i) ≤ wdeg w p := by
  unfold wdeg
  rw [dite_eq_left ⟨m, hm⟩]
  exact Finset.le_sup' (f := fun m : ι →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w i) hm

private lemma wdeg_smul_weights {ι : Type*} {w : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (p : MvPolynomial ι ℝ) :
    wdeg (fun i => c * w i) p = c * wdeg w p := by
  unfold wdeg
  split_ifs with h
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun m hm => ?_
      have h1 : (∑ i ∈ m.support, (m i : ℝ) * (c * w i)) =
          c * ∑ i ∈ m.support, (m i : ℝ) * w i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun m : ι →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w i) hm) hc
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support
        (fun m : ι →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w i) h
      have hsup : p.support.sup' h (fun m => ∑ i ∈ m.support, (m i : ℝ) * w i) ≤
          ∑ i ∈ m.support, (m i : ℝ) * w i :=
        Finset.sup'_le _ _ hmax
      have h1 : c * ∑ i ∈ m.support, (m i : ℝ) * w i =
          ∑ i ∈ m.support, (m i : ℝ) * (c * w i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      calc c * p.support.sup' h (fun m => ∑ i ∈ m.support, (m i : ℝ) * w i)
          ≤ c * ∑ i ∈ m.support, (m i : ℝ) * w i := mul_le_mul_of_nonneg_left hsup hc
        _ = ∑ i ∈ m.support, (m i : ℝ) * (c * w i) := h1
        _ ≤ _ := Finset.le_sup' (f := fun m : ι →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * (c * w i)) hm
  · ring

/-- Monomials in `rename (Sigma.mk a) p` are supported only on class `a`. -/
private lemma support_rename_mk_subset {G : Type*} {I : G → Type*} (a : G)
    (p : MvPolynomial (I a) ℝ) :
    ∀ m ∈ (MvPolynomial.rename (Sigma.mk a) p).support, ∀ x ∈ m.support, x.1 = a := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro m hm x hx
    rw [MvPolynomial.rename_C] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have h1 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at h1
      exact h1 rfl
    subst hm0; simp at hx
  | add p q ihp ihq =>
    intro m hm x hx
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hp | hq
    · exact ihp m hp x hx
    · exact ihq m hq x hx
  | mul_X p i ihp =>
    intro m hm x hx
    rw [map_mul, MvPolynomial.rename_X] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rw [Finset.mem_add] at hmul
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmul
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · exact ihp m₁ hm₁ x hx1
    · have hm2_eq : m₂ = Finsupp.single ⟨a, i⟩ 1 := by
        have h1 := MvPolynomial.mem_support_iff.mp hm₂
        by_contra hne
        rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)] at h1
        exact h1 rfl
      subst hm2_eq
      have hxeq : x = ⟨a, i⟩ := Finset.mem_singleton.mp (Finsupp.support_single_subset hx2)
      rw [hxeq]

/-- Monomials in `∏ g ∈ s, rename (Sigma.mk g) (q g)` are supported only on `s`. -/
private lemma support_prod_rename_subset {G : Type*} [DecidableEq G] {I : G → Type*}
    (q : ∀ g, MvPolynomial (I g) ℝ) (s : Finset G) :
    ∀ m ∈ (∏ g ∈ s, MvPolynomial.rename (Sigma.mk g) (q g)).support,
      ∀ x ∈ m.support, x.1 ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm x hx
    simp only [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      have h1 : (1 : MvPolynomial (Σ g, I g) ℝ).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      by_contra hne
      rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)] at h1
      exact h1 rfl
    subst hm0
    simp at hx
  | @insert a s has ih =>
    intro m hm x hx
    rw [Finset.prod_insert has] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rw [Finset.mem_add] at hmul
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmul
    have hx_or : x ∈ m₁.support ∨ x ∈ m₂.support :=
      Finset.mem_union.mp (Finsupp.support_add hx)
    rcases hx_or with hx1 | hx2
    · exact Finset.mem_insert.mpr (Or.inl (support_rename_mk_subset a (q a) m₁ hm₁ x hx1))
    · exact Finset.mem_insert.mpr (Or.inr (ih m₂ hm₂ x hx2))

/-- Applying a finite sum of `Finsupp`s to a point. -/
private lemma finsupp_sum_apply_eq {α β : Type*} [DecidableEq α] {f : α → β →₀ ℕ}
    (s : Finset α) (x : β) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has]

/-- On disjoint variable sets `I g`, the coefficient of `∑ g ∈ s, mapDomain (Sigma.mk g) (m g)` in
`∏ g ∈ s, rename (Sigma.mk g) (q g)` is the exact product `∏ g ∈ s, coeff (m g) (q g)`. -/
private lemma coeff_prod_rename {G : Type*} [DecidableEq G] {I : G → Type*}
    (q : ∀ g, MvPolynomial (I g) ℝ) (m : ∀ g, I g →₀ ℕ) (s : Finset G) :
    (∏ g ∈ s, MvPolynomial.rename (Sigma.mk g) (q g)).coeff
      (∑ g ∈ s, Finsupp.mapDomain (Sigma.mk g) (m g)) =
    ∏ g ∈ s, (q g).coeff (m g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, Finset.prod_insert has]
    rw [MvPolynomial.coeff_mul]
    let m₁ : (Σ g, I g) →₀ ℕ := Finsupp.mapDomain (Sigma.mk a) (m a)
    let m₂ : (Σ g, I g) →₀ ℕ := ∑ g ∈ s, Finsupp.mapDomain (Sigma.mk g) (m g)
    have hmem : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) := by
      rw [Finset.mem_antidiagonal]
    rw [Finset.sum_eq_single (m₁, m₂)]
    · rw [ih]
      congr 1
      exact MvPolynomial.coeff_rename_mapDomain (Sigma.mk a)
        (fun _ _ h => by simpa using h) (q a) (m a)
    · rintro ⟨p₁, p₂⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : (MvPolynomial.rename (Sigma.mk a) (q a)).coeff p₁ = 0
      · rw [h1, zero_mul]
      by_cases h2 : (∏ g ∈ s, MvPolynomial.rename (Sigma.mk g) (q g)).coeff p₂ = 0
      · rw [h2, mul_zero]
      exfalso
      apply hne
      have hp1_supp : ∀ x ∈ p₁.support, x.1 = a :=
        support_rename_mk_subset a (q a) p₁ (MvPolynomial.mem_support_iff.mpr h1)
      have hp2_supp : ∀ x ∈ p₂.support, x.1 ∈ s :=
        support_prod_rename_subset q s p₂ (MvPolynomial.mem_support_iff.mpr h2)
      have hm1_supp : ∀ x ∈ m₁.support, x.1 = a := by
        intro x hx
        have := Finsupp.mapDomain_support hx
        rw [Finset.mem_image] at this
        obtain ⟨i, _, hi⟩ := this
        rw [← hi]
      have hm2_supp : ∀ x ∈ m₂.support, x.1 ∈ s := by
        intro x hx
        have hnz : m₂ x ≠ 0 := Finsupp.mem_support_iff.mp hx
        dsimp only [m₂] at hnz
        rw [finsupp_sum_apply_eq] at hnz
        have hex : ∃ g ∈ s, (Finsupp.mapDomain (Sigma.mk g) (m g)) x ≠ 0 := by
          by_contra hall; push Not at hall; exact hnz (Finset.sum_eq_zero hall)
        obtain ⟨g, hg, hgx⟩ := hex
        have := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hgx)
        rw [Finset.mem_image] at this
        obtain ⟨i, _, hi⟩ := this
        rw [← hi]; exact hg
      have heq1 : p₁ = m₁ := by
        ext x
        have hsum : p₁ x + p₂ x = m₁ x + m₂ x := by
          have := DFunLike.congr_fun hp x
          simpa only [Finsupp.coe_add, Pi.add_apply] using this
        by_cases hxa : x.1 = a
        · have hp2_0 : p₂ x = 0 := by
            by_contra hnz
            exact has (hxa ▸ hp2_supp x (Finsupp.mem_support_iff.mpr hnz))
          have hm2_0 : m₂ x = 0 := by
            by_contra hnz
            exact has (hxa ▸ hm2_supp x (Finsupp.mem_support_iff.mpr hnz))
          omega
        · have hp1_0 : p₁ x = 0 := by
            by_contra hnz
            exact hxa (hp1_supp x (Finsupp.mem_support_iff.mpr hnz))
          have hm1_0 : m₁ x = 0 := by
            by_contra hnz
            exact hxa (hm1_supp x (Finsupp.mem_support_iff.mpr hnz))
          omega
      have heq2 : p₂ = m₂ := by
        ext x
        have hsum : p₁ x + p₂ x = m₁ x + m₂ x := by
          have := DFunLike.congr_fun hp x
          simpa only [Finsupp.coe_add, Pi.add_apply] using this
        have h1x : p₁ x = m₁ x := DFunLike.congr_fun heq1 x
        omega
      exact Prod.ext heq1 heq2
    · intro hnot; exact False.elim (hnot hmem)

/-- The weighted degree of a product of nonzero polynomials on disjoint variable classes is at least
the sum of their weighted degrees. -/
private lemma sum_wdeg_le_wdeg_prod_rename {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} (w : ∀ g, I g → ℝ) (q : ∀ g, MvPolynomial (I g) ℝ)
    (hq : ∀ g, q g ≠ 0) :
    (∑ g : G, wdeg (w g) (q g)) ≤
      wdeg (Sigma.uncurry w) (∏ g : G, MvPolynomial.rename (Sigma.mk g) (q g)) := by
  classical
  have hmax : ∀ g : G, ∃ m ∈ (q g).support,
      wdeg (w g) (q g) = ∑ i ∈ m.support, (m i : ℝ) * w g i := by
    intro g
    have hne : (q g).support.Nonempty := MvPolynomial.support_nonempty.mpr (hq g)
    obtain ⟨m, hm, hle⟩ := Finset.exists_max_image (q g).support
      (fun m : I g →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w g i) hne
    refine ⟨m, hm, ?_⟩
    unfold wdeg
    rw [dite_eq_left hne]
    exact le_antisymm (Finset.sup'_le _ _ hle)
      (Finset.le_sup' (f := fun m : I g →₀ ℕ => ∑ i ∈ m.support, (m i : ℝ) * w g i) hm)
  choose m hm_mem hm_eq using hmax
  let m0 : (Σ g, I g) →₀ ℕ := ∑ g : G, Finsupp.mapDomain (Sigma.mk g) (m g)
  have hm0_mem : m0 ∈ (∏ g : G, MvPolynomial.rename (Sigma.mk g) (q g)).support := by
    rw [MvPolynomial.mem_support_iff, coeff_prod_rename]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => MvPolynomial.mem_support_iff.mp (hm_mem g)
  have hwt : ∑ g : G, ∑ i ∈ (m g).support, (m g i : ℝ) * w g i =
      ∑ x ∈ m0.support, (m0 x : ℝ) * Sigma.uncurry w x := by
    have hm0_val : ∀ (g : G) (i : I g), m0 ⟨g, i⟩ = m g i := by
      intro g i
      dsimp only [m0]
      rw [finsupp_sum_apply_eq, Finset.sum_eq_single g]
      · rw [Finsupp.mapDomain, Finsupp.sum_apply]
        by_cases hi : i ∈ (m g).support
        · rw [Finsupp.sum, Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            rw [Finsupp.single_eq_of_ne (fun h => hne (eq_of_heq (Sigma.mk.inj h).2).symm)]
          · intro hnot; exact False.elim (hnot hi)
        · have h0 : m g i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [h0, Finsupp.sum]
          apply Finset.sum_eq_zero
          intro j hj
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Finsupp.single_eq_of_ne (fun h => hne (eq_of_heq (Sigma.mk.inj h).2).symm)]
      · intro g' _ hne
        by_contra hnz
        have hmem' := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
        rw [Finset.mem_image] at hmem'
        obtain ⟨j, _, hj⟩ := hmem'
        exact hne (congrArg Sigma.fst hj)
      · intro hnot; exact False.elim (hnot (mem_univ g))
    have hsupp_eq : m0.support = univ.biUnion (fun g : G => (m g).support.image (Sigma.mk g)) := by
      ext ⟨g, i⟩
      simp only [Finsupp.mem_support_iff, hm0_val g i, Finset.mem_biUnion, mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro h; exact ⟨g, i, h, rfl⟩
      · rintro ⟨g', j, hj, heq⟩
        cases heq; exact hj
    rw [hsupp_eq, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hm0_val g i]; rfl
    · intro g₁ _ g₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨i₁, _, rfl⟩ := hx1
      obtain ⟨i₂, _, h2⟩ := hx2
      exact hne (congrArg Sigma.fst h2).symm
  calc ∑ g : G, wdeg (w g) (q g)
      = ∑ g : G, ∑ i ∈ (m g).support, (m g i : ℝ) * w g i := by
          apply Finset.sum_congr rfl; intro g _; exact hm_eq g
    _ = ∑ x ∈ m0.support, (m0 x : ℝ) * Sigma.uncurry w x := hwt
    _ ≤ wdeg (Sigma.uncurry w) (∏ g : G, MvPolynomial.rename (Sigma.mk g) (q g)) :=
          le_wdeg_of_mem_support hm0_mem

/-- If a moment-test linear functional does not annihilate `p` at support `S ⊆ U`, then every
coordinate of `S` has exponent at least `r` in some monomial of `p`, so `wdeg w p ≥ r * w(S)`. -/
private lemma moment_nonzero_implies_wdeg_ge {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {r : ℕ} {b : ℝ} (D : MomentDist r b)
    {U S : Finset α} (hSU : S ⊆ U) {p : MvPolynomial α ℝ}
    (hne : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
      ((∏ i ∈ S.attach, D.Z (ω ⟨i.1, hSU i.2⟩)) *
        MvPolynomial.eval (fun a => if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1) p)) ≠ 0) :
    (r : ℝ) * (∑ i ∈ S, w i) ≤ wdeg w p := by
  classical
  have hexp : ∀ ω : U → D.Ω,
      MvPolynomial.eval (fun a => if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1) p =
      ∑ m ∈ p.support, p.coeff m *
        ∏ i : U, (D.X (ω i)) ^ (m i.val) := by
    intro ω
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset α) (fun a => a ∈ U)]
    have hone : (∏ a ∈ (univ : Finset α).filter (fun a => a ∉ U),
        (if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1) ^ m a) = 1 := by
      apply Finset.prod_eq_one
      intro a ha
      rw [dite_eq_right (mem_filter.mp ha).2, one_pow]
    rw [hone, mul_one]
    symm
    refine Finset.prod_bij (fun (i : U) _ => i.val) ?_ ?_ ?_ ?_
    · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.2⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, (mem_filter.mp ha).2⟩, mem_univ _, rfl⟩
    · intro i _; rw [dite_eq_left i.2]
  have hsum_eq : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
      ((∏ i ∈ S.attach, D.Z (ω ⟨i.1, hSU i.2⟩)) *
        MvPolynomial.eval (fun a => if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1) p)) =
      ∑ m ∈ p.support, p.coeff m *
        ∏ i : U, ∑ x : D.Ω, D.prob x *
          ((if i.val ∈ S then D.Z x else 1) * (D.X x) ^ (m i.val)) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    have hfactor : ∀ ω : U → D.Ω,
        (∏ i : U, D.prob (ω i)) *
          ((∏ i ∈ S.attach, D.Z (ω ⟨i.1, hSU i.2⟩)) * (p.coeff m * ∏ i : U, (D.X (ω i)) ^ m i.val)) =
        p.coeff m *
          ∏ i : U, (D.prob (ω i) * ((if i.val ∈ S then D.Z (ω i) else 1) * (D.X (ω i)) ^ m i.val)) := by
      intro ω
      have hZ : (∏ i ∈ S.attach, D.Z (ω ⟨i.1, hSU i.2⟩)) = ∏ i : U, (if i.val ∈ S then D.Z (ω i) else 1) := by
        symm
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun (i : U) hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_attach _ _
        · intro i₁ _ i₂ _ h; exact Subtype.ext (by simpa using h)
        · intro ⟨a, ha⟩ _; exact ⟨⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
        · intro i _; rfl
      rw [hZ]
      simp_rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum (fun (i : U) (x : D.Ω) =>
      D.prob x * ((if i.val ∈ S then D.Z x else 1) * (D.X x) ^ m i.val))).symm
  rw [hsum_eq] at hne
  have hex : ∃ m ∈ p.support, p.coeff m *
      ∏ i : U, ∑ x : D.Ω, D.prob x *
        ((if i.val ∈ S then D.Z x else 1) * (D.X x) ^ m i.val) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  obtain ⟨m, hm, hmne⟩ := hex
  have hprod_ne : ∏ i : U, ∑ x : D.Ω, D.prob x *
      ((if i.val ∈ S then D.Z x else 1) * (D.X x) ^ m i.val) ≠ 0 :=
    right_ne_zero_of_mul hmne
  have hge_r : ∀ a ∈ S, r ≤ m a := by
    intro a ha
    have hfac := Finset.prod_ne_zero_iff.mp hprod_ne ⟨a, hSU ha⟩ (mem_univ _)
    simp only [ha, ↓reduceIte] at hfac
    by_contra hlt
    push Not at hlt
    exact hfac (D.moments_zero (m a) hlt)
  calc (r : ℝ) * (∑ a ∈ S, w a)
      = ∑ a ∈ S, (r : ℝ) * w a := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ S, (m a : ℝ) * w a := by
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hge_r a ha)) (hw a)
    _ ≤ ∑ a ∈ m.support, (m a : ℝ) * w a := by
          have hsub : S.filter (fun a => m a ≠ 0) ⊆ m.support := by
            intro a ha; exact Finsupp.mem_support_iff.mpr (mem_filter.mp ha).2
          have hS_eq : ∑ a ∈ S, (m a : ℝ) * w a =
              ∑ a ∈ S.filter (fun a => m a ≠ 0), (m a : ℝ) * w a := by
            rw [← Finset.sum_filter_add_sum_filter_not S (fun a => m a ≠ 0)]
            have h0 : ∑ a ∈ S.filter (fun a => ¬m a ≠ 0), (m a : ℝ) * w a = 0 := by
              apply Finset.sum_eq_zero
              intro a ha
              have hm0 : m a = 0 := not_not.mp (mem_filter.mp ha).2
              simp [hm0]
            rw [h0, add_zero]
          rw [hS_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun a _ _ => mul_nonneg (Nat.cast_nonneg _) (hw a))
    _ ≤ wdeg w p := le_wdeg_of_mem_support hm

/-- Per-class sparse witness: given a local plateau-approximating linear map `c0 • A_g` on `I`
and a moment distribution `D` of order `r` and bias `b ∈ (0, 1/8]`, there exists a subset `S ⊆ U`
with `b^2 * |U| / 640 - 2 ≤ |S| ≤ 4 * b * |U|` and `wdeg w (A_g S) ≥ r * w(S)`. -/
private lemma sparse_class_witness {I : Type*} [Fintype I] [DecidableEq I]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (U : Finset I) {r : ℕ} {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8)
    (D : MomentDist r b)
    (Ag : Finset I → MvPolynomial I ℝ) {c0 : ℝ}
    (hlocal : ∀ c : Finset I → ℝ,
      (∀ S, c S ≠ 0 → S ⊆ U ∧ (S.card : ℝ) ≤ 4 * b * (U.card : ℝ)) →
      (∀ x : I → ℝ, (∀ i, |x i| ≤ 1) → |evalML c x| ≤ 1) →
      ∀ x : I → ℝ, (∀ i, IsPlateau (x i)) →
        |c0 * MvPolynomial.eval x (∑ S : Finset I, MvPolynomial.C (c S) * Ag S) -
          evalML c (fun i => realSign (x i))| ≤ 1 / 32) :
    ∃ S : Finset I, S ⊆ U ∧ (S.card : ℝ) ≤ 4 * b * (U.card : ℝ) ∧
      b ^ 2 * (U.card : ℝ) / 640 - 2 ≤ (S.card : ℝ) ∧
      (r : ℝ) * (∑ i ∈ S, w i) ≤ wdeg w (Ag S) := by
  classical
  let N : ℕ := U.card
  let s : ℕ := Nat.ceil (4 / b ^ 2)
  have hs_ge : 4 / b ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < 4 / b ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs_le5 : (s : ℝ) ≤ 5 / b ^ 2 := by
    have h1 : (1 : ℝ) ≤ 1 / b ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hb0)]; nlinarith
    have : 4 / b ^ 2 + 1 / b ^ 2 = 5 / b ^ 2 := by ring
    linarith
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
    exact_mod_cast this
  let m : ℕ := N / s
  by_cases hm_small : m < 129
  · -- Empty set `S = ∅` already satisfies the lower bound when `N / s < 129`.
    refine ⟨∅, Finset.empty_subset U, by simp; positivity, ?_, by simp [wdeg_nonneg hw]⟩
    have hN_lt : N < 129 * s := by
      have := Nat.lt_mul_of_div_lt hm_small hs_pos
      linarith
    have hN_real : (N : ℝ) < 129 * (s : ℝ) := by exact_mod_cast hN_lt
    have hN_b : b ^ 2 * (N : ℝ) < 129 * 5 := by
      have h1 : b ^ 2 * (s : ℝ) ≤ 5 := by
        have := mul_le_mul_of_nonneg_left hs_le5 (sq_nonneg b)
        have hsimp : b ^ 2 * (5 / b ^ 2) = 5 := by field_simp [hb0.ne']
        linarith
      nlinarith [sq_pos_of_pos hb0]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · push Not at hm_small
    obtain ⟨h, hh0, hh_deg, hh_cube, hβ_lo, hβ_hi⟩ := exists_sparse_block hb0 hb8
    let β : ℝ := unifAvg (fun y => prodDensity b y * evalML h (fun u => bsign (y u)))
    -- Embed `Fin m × Fin s` injectively into `U`.
    have hms_le : m * s ≤ N := Nat.div_mul_le_self N s
    let eU : Fin N ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let emb : Fin m → Fin s → I := fun j u =>
      (eU ⟨j.val * s + u.val, by
        have hj : j.val + 1 ≤ m := j.isLt
        have hu : u.val < s := u.isLt
        have : j.val * s + u.val < (j.val + 1) * s := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right s hj) hms_le)⟩).val
    have hemb_mem : ∀ j u, emb j u ∈ U := fun j u => (eU _).2
    have hemb_inj : Function.Injective (fun p : Fin m × Fin s => emb p.1 p.2) := by
      rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ hEq
      have hsub := Subtype.ext hEq
      have hfin := eU.injective hsub
      have hval : j₁.val * s + u₁.val = j₂.val * s + u₂.val := congrArg Fin.val hfin
      have hj : j₁.val = j₂.val := by
        have h1 : (j₁.val * s + u₁.val) / s = j₁.val := by
          rw [mul_comm j₁.val s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt u₁.isLt, add_zero]
        have h2 : (j₂.val * s + u₂.val) / s = j₂.val := by
          rw [mul_comm j₂.val s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt u₂.isLt, add_zero]
        rw [← h1, ← h2, hval]
      have hu : u₁.val = u₂.val := by
        rw [hj] at hval; omega
      exact Prod.ext (Fin.ext hj) (Fin.ext hu)
    -- Block slice of `S : Finset I` at block `j : Fin m`.
    let blkImg : Fin m → Finset I := fun j => univ.image (emb j)
    let blkSlice : Fin m → Finset I → Finset (Fin s) := fun j S =>
      univ.filter (fun u : Fin s => emb j u ∈ S)
    let blkSupp : Finset (Fin m) → Finset I := fun J => J.biUnion blkImg
    -- Coefficient of `S` in `∏ j ∈ J, h_j`.
    let blkProd : Finset (Fin m) → Finset I → ℝ := fun J S =>
      if S ⊆ blkSupp J then ∏ j ∈ J, h (blkSlice j S) else 0
    have hblkProd_eval : ∀ (J : Finset (Fin m)) (x : I → ℝ),
        evalML (blkProd J) x = ∏ j ∈ J, evalML h (fun u => x (emb j u)) := by
      intro J x
      unfold evalML
      -- Expand RHS via `Fintype.prod_sum` (on `J → Finset (Fin s)`).
      rw [Finset.prod_sum]
      -- Each `F : (j ∈ J) → Finset (Fin s)` maps bijectively to `S ⊆ blkSupp J`.
      let toSet : (∀ j ∈ J, Finset (Fin s)) → Finset I := fun F =>
        J.attach.biUnion (fun j => (F j.1 j.2).image (emb j.1))
      have htoSet_sub : ∀ F, toSet F ⊆ blkSupp J := by
        intro F a ha
        rw [Finset.mem_biUnion] at ha
        obtain ⟨⟨j, hj⟩, _, haj⟩ := ha
        rw [Finset.mem_image] at haj
        obtain ⟨u, _, rfl⟩ := haj
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨u, mem_univ u, rfl⟩⟩
      have htoSet_slice : ∀ (F : ∀ j ∈ J, Finset (Fin s)) (j : Fin m) (hj : j ∈ J),
          blkSlice j (toSet F) = F j hj := by
        intro F j hj
        ext u
        simp only [blkSlice, mem_filter, mem_univ, true_and, toSet, Finset.mem_biUnion,
          Finset.mem_attach, Finset.mem_image]
        constructor
        · rintro ⟨⟨j', hj'⟩, v, hv, heq⟩
          have hpair := hemb_inj (a₁ := (j', v)) (a₂ := (j, u)) heq
          have hj_eq : j' = j := congrArg Prod.fst hpair
          have hv_eq : v = u := congrArg Prod.snd hpair
          subst hj_eq; subst hv_eq; exact hv
        · intro hu
          exact ⟨⟨j, hj⟩, u, hu, rfl⟩
      have htoSet_prod : ∀ (F : ∀ j ∈ J, Finset (Fin s)),
          (∏ i ∈ toSet F, x i) = ∏ j ∈ J.attach, ∏ u ∈ F j.1 j.2, x (emb j.1 u) := by
        intro F
        dsimp only [toSet]
        rw [Finset.prod_biUnion]
        · apply Finset.prod_congr rfl
          intro j _
          exact Finset.prod_image (fun u₁ _ u₂ _ heq =>
            congrArg Prod.snd (hemb_inj (a₁ := (j.1, u₁)) (a₂ := (j.1, u₂)) heq))
        · intro j₁ _ j₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rw [Finset.mem_image] at ha1 ha2
          obtain ⟨u₁, _, rfl⟩ := ha1
          obtain ⟨u₂, _, heq⟩ := ha2
          exact hne (Subtype.ext (congrArg Prod.fst (hemb_inj (a₁ := (j₂.1, u₂)) (a₂ := (j₁.1, u₁)) heq)).symm)
      -- Restrict LHS sum to `S ⊆ blkSupp J`.
      have hlhs : (∑ S : Finset I, blkProd J S * ∏ i ∈ S, x i) =
          ∑ S ∈ (blkSupp J).powerset, (∏ j ∈ J, h (blkSlice j S)) * ∏ i ∈ S, x i := by
        rw [← Finset.sum_subset (Finset.subset_univ ((blkSupp J).powerset))]
        · apply Finset.sum_congr rfl
          intro S hS
          dsimp only [blkProd]
          rw [ite_eq_left (Finset.mem_powerset.mp hS)]
        · intro S _ hnot
          dsimp only [blkProd]
          rw [ite_eq_right (fun hsub => hnot (Finset.mem_powerset.mpr hsub)), zero_mul]
      rw [hlhs]
      symm
      refine Finset.sum_bij (fun F _ => toSet F) ?_ ?_ ?_ ?_
      · intro F _; exact Finset.mem_powerset.mpr (htoSet_sub F)
      · intro F₁ _ F₂ _ hEq
        funext j hj
        rw [← htoSet_slice F₁ j hj, ← htoSet_slice F₂ j hj, hEq]
      · intro S hS
        have hSsub := Finset.mem_powerset.mp hS
        refine ⟨fun j _ => blkSlice j S, Finset.mem_pi.mpr (fun _ _ => mem_univ _), ?_⟩
        ext a
        simp only [toSet, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
          blkSlice, mem_filter, mem_univ]
        constructor
        · rintro ⟨⟨j, _⟩, u, hu, rfl⟩; exact hu
        · intro ha
          have hmem := hSsub ha
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨j, hj, haj⟩ := hmem
          rw [Finset.mem_image] at haj
          obtain ⟨u, _, rfl⟩ := haj
          exact ⟨⟨j, hj⟩, u, ha, rfl⟩
      · intro F _
        rw [htoSet_prod F, ← Finset.prod_attach J (fun j => h (blkSlice j (toSet F))),
          ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro ⟨j, hj⟩ _
        rw [htoSet_slice F j hj]
    -- Properties of nonzero terms of `blkProd J`:
    have hblkProd_props : ∀ (J : Finset (Fin m)) (S : Finset I), blkProd J S ≠ 0 →
        S ⊆ U ∧ J.card ≤ S.card ∧ (S.card : ℝ) ≤ 4 * b * (N : ℝ) := by
      intro J S hne
      dsimp only [blkProd] at hne
      have hsub : S ⊆ blkSupp J := by
        by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
      rw [ite_eq_left hsub] at hne
      have hS_U : S ⊆ U := by
        intro a ha
        have hmem := hsub ha
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨j, _, haj⟩ := hmem
        rw [Finset.mem_image] at haj
        obtain ⟨u, _, rfl⟩ := haj
        exact hemb_mem j u
      have hS_eq : S = J.biUnion (fun j => (blkSlice j S).image (emb j)) := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_image, blkSlice, mem_filter, mem_univ, true_and]
        constructor
        · intro ha
          have hmem := hsub ha
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨j, hj, haj⟩ := hmem
          rw [Finset.mem_image] at haj
          obtain ⟨u, _, rfl⟩ := haj
          exact ⟨j, hj, u, ha, rfl⟩
        · rintro ⟨_, _, _, ha, rfl⟩; exact ha
      have hS_card : S.card = ∑ j ∈ J, (blkSlice j S).card := by
        conv_lhs => rw [hS_eq]
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro j _
          exact Finset.card_image_of_injective _ (fun u₁ u₂ heq =>
            congrArg Prod.snd (hemb_inj (a₁ := (j, u₁)) (a₂ := (j, u₂)) heq))
        · intro j₁ _ j₂ _ hne'
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rw [Finset.mem_image] at ha1 ha2
          obtain ⟨u₁, _, rfl⟩ := ha1
          obtain ⟨u₂, _, heq⟩ := ha2
          exact hne' (congrArg Prod.fst (hemb_inj (a₁ := (j₂, u₂)) (a₂ := (j₁, u₁)) heq)).symm
      have hge1 : ∀ j ∈ J, 1 ≤ (blkSlice j S).card := by
        intro j hj
        have hhj : h (blkSlice j S) ≠ 0 := Finset.prod_ne_zero_iff.mp hne j hj
        have hne_emp : blkSlice j S ≠ ∅ := fun hemp => hhj (by rw [hemp]; exact hh0)
        exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne_emp)
      have hcard_lo : J.card ≤ S.card := by
        rw [hS_card]
        calc J.card = ∑ _j ∈ J, 1 := by simp
          _ ≤ ∑ j ∈ J, (blkSlice j S).card := Finset.sum_le_sum hge1
      have hcard_hi : (S.card : ℝ) ≤ 4 * b * (N : ℝ) := by
        rw [hS_card, Nat.cast_sum]
        calc ∑ j ∈ J, ((blkSlice j S).card : ℝ)
            ≤ ∑ _j ∈ J, (4 * b * (s : ℝ)) := by
              apply Finset.sum_le_sum
              intro j hj
              exact hh_deg _ (Finset.prod_ne_zero_iff.mp hne j hj)
          _ = (J.card : ℝ) * (4 * b * (s : ℝ)) := by simp
          _ ≤ (m : ℝ) * (4 * b * (s : ℝ)) := by
              have hJm : J.card ≤ m := by
                simpa using Finset.card_le_univ J
              gcongr
          _ = 4 * b * ((m * s : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 4 * b * (N : ℝ) := by gcongr
      exact ⟨hS_U, hcard_lo, hcard_hi⟩
    -- Define the linear functional `nu` on `c : Finset I → ℝ` (supported on subsets of `U`).
    let Xext : (U → D.Ω) → I → ℝ := fun ω a => if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1
    let Zmul : (U → D.Ω) → Finset I → ℝ := fun ω S =>
      if hS : S ⊆ U then ∏ i ∈ S.attach, D.Z (ω ⟨i.1, hS i.2⟩) else 0
    let nu : (Finset I → ℝ) → ℝ := fun c =>
      ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
        (c0 * MvPolynomial.eval (Xext ω)
          (∑ S : Finset I, MvPolynomial.C (c S * Zmul ω S) * Ag S))
    -- Define the signed density `f : (Fin m → Bool) → ℝ` with `fHat f J = nu (blkProd J)`.
    let f : (Fin m → Bool) → ℝ := fun y => ∑ J : Finset (Fin m), nu (blkProd J) * walsh J y
    have hfHat : ∀ J : Finset (Fin m), fHat f J = nu (blkProd J) := by
      intro J
      unfold fHat
      dsimp only [f]
      simp_rw [Finset.sum_mul]
      have hlin : ∀ (F : Finset (Fin m) → (Fin m → Bool) → ℝ),
          unifAvg (fun y => ∑ K : Finset (Fin m), F K y) = ∑ K : Finset (Fin m), unifAvg (F K) := by
        intro F; unfold unifAvg; rw [Finset.sum_comm]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hlin]
      have hterm : ∀ K : Finset (Fin m),
          unifAvg (fun y => nu (blkProd K) * walsh K y * walsh J y) =
          if K = J then nu (blkProd K) else 0 := by
        intro K
        have h1 : (fun y => nu (blkProd K) * walsh K y * walsh J y) =
            fun y => nu (blkProd K) * walsh (symmDiff K J) y := by
          funext y; rw [mul_assoc, walsh_mul]
        rw [h1, unifAvg_const_mul, unifAvg_walsh]
        by_cases hKJ : K = J
        · subst hKJ; simp
        · have hsd : symmDiff K J ≠ ∅ := fun h => hKJ (symmDiff_eq_bot.mp h)
          rw [ite_eq_right hsd, ite_eq_right hKJ, mul_zero]
      simp_rw [hterm]
      simp
    -- Show `unifAvg (fun y => |f y - prodDensity β y|) ≤ 1 / 32`.
    have hclose : unifAvg (fun y => |f y - prodDensity β y|) ≤ 1 / 32 := by
      let p : (Fin m → Bool) → ℝ := fun y => if 0 ≤ f y - prodDensity β y then 1 else -1
      have hp_abs : ∀ y, |p y| ≤ 1 := fun y => by dsimp only [p]; split_ifs <;> norm_num
      have habs_eq : unifAvg (fun y => |f y - prodDensity β y|) =
          unifAvg (fun y => f y * p y) - unifAvg (fun y => prodDensity β y * p y) := by
        rw [← unifAvg_sub]
        congr 1; funext y; dsimp only [p]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      rw [habs_eq]
      -- Compose `p` with `h_1, ..., h_m`: `compC S = ∑ J, fHat p J * blkProd J S`.
      let compC : Finset I → ℝ := fun S => ∑ J : Finset (Fin m), fHat p J * blkProd J S
      have hcomp_eval : ∀ x : I → ℝ,
          evalML compC x =
          ∑ J : Finset (Fin m), fHat p J * ∏ j ∈ J, evalML h (fun u => x (emb j u)) := by
        intro x
        change ∑ S : Finset I, compC S * ∏ i ∈ S, x i = _
        dsimp only [compC]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J _
        rw [← hblkProd_eval J x]
        change ∑ S : Finset I, fHat p J * blkProd J S * ∏ i ∈ S, x i =
          fHat p J * ∑ S : Finset I, blkProd J S * ∏ i ∈ S, x i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _; ring
      have hcomp_supp : ∀ S, compC S ≠ 0 → S ⊆ U ∧ (S.card : ℝ) ≤ 4 * b * (N : ℝ) := by
        intro S hS
        have hex : ∃ J : Finset (Fin m), fHat p J * blkProd J S ≠ 0 := by
          by_contra hall; push Not at hall; exact hS (Finset.sum_eq_zero fun J _ => hall J)
        obtain ⟨J, hJ⟩ := hex
        have ⟨h1, _, h3⟩ := hblkProd_props J S (right_ne_zero_of_mul hJ)
        exact ⟨h1, h3⟩
      have hcomp_cube : ∀ x : I → ℝ, (∀ i, |x i| ≤ 1) → |evalML compC x| ≤ 1 := by
        intro x hx
        rw [hcomp_eval x]
        let z : Fin m → ℝ := fun j => evalML h (fun u => x (emb j u))
        have hz : ∀ j, |z j| ≤ 1 := fun j => hh_cube _ (fun u => hx (emb j u))
        change |evalML (fHat p) z| ≤ 1
        refine abs_evalML_le_of_bool (fun y => ?_) hz
        have hfy : evalML (fHat p) (fun j => bsign (y j)) = p y := by
          unfold evalML
          exact (fourier_expansion p y).symm
        rw [hfy]; exact hp_abs y
      -- Identity 1: `unifAvg (f * p) = nu compC`.
      have hfp_eq : unifAvg (fun y => f y * p y) = nu compC := by
        have h1 : unifAvg (fun y => f y * p y) = ∑ J : Finset (Fin m), nu (blkProd J) * fHat p J := by
          dsimp only [f]
          simp_rw [Finset.sum_mul]
          have hlin : ∀ (F : Finset (Fin m) → (Fin m → Bool) → ℝ),
              unifAvg (fun y => ∑ K : Finset (Fin m), F K y) = ∑ K : Finset (Fin m), unifAvg (F K) := by
            intro F; unfold unifAvg; rw [Finset.sum_comm]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
          rw [hlin]
          apply Finset.sum_congr rfl
          intro J _
          have h2 : (fun y => nu (blkProd J) * walsh J y * p y) =
              fun y => nu (blkProd J) * (p y * walsh J y) := by funext y; ring
          rw [h2, unifAvg_const_mul]; rfl
        refine h1.trans ?_
        dsimp only [nu, compC]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ω _
        have hpoly : (∑ S : Finset I, MvPolynomial.C (∑ J : Finset (Fin m), fHat p J * blkProd J S * Zmul ω S) * Ag S) =
            ∑ J : Finset (Fin m), MvPolynomial.C (fHat p J) *
              ∑ S : Finset I, MvPolynomial.C (blkProd J S * Zmul ω S) * Ag S := by
          have hterm_S : ∀ S : Finset I,
              MvPolynomial.C (∑ J : Finset (Fin m), fHat p J * blkProd J S * Zmul ω S) * Ag S =
              ∑ J : Finset (Fin m), MvPolynomial.C (fHat p J) * (MvPolynomial.C (blkProd J S * Zmul ω S) * Ag S) := by
            intro S
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro J _
            rw [← mul_assoc, ← map_mul]
            congr 2; ring
          simp_rw [hterm_S]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro J _
          rw [← Finset.mul_sum]
        rw [hpoly, map_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J _
        rw [map_mul, MvPolynomial.eval_C]
        ring
      -- Identity 2: `unifAvg (prodDensity β * p) = E_ω[evalML compC (Z_ω ⊙ sgn X_ω)]`.
      have hbp_eq : unifAvg (fun y => prodDensity β y * p y) =
          ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
            evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1) := by
        -- Both sides equal `∑ J, fHat p J * β ^ J.card`.
        have hlhs_β : unifAvg (fun y => prodDensity β y * p y) =
            ∑ J : Finset (Fin m), fHat p J * β ^ J.card := by
          have h1 : ∀ y : Fin m → Bool, prodDensity β y * p y =
              ∑ J : Finset (Fin m), fHat p J * (prodDensity β y * walsh J y) := by
            intro y
            conv_lhs => rw [fourier_expansion p y]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro J _; ring
          simp_rw [h1]
          have hlin : ∀ (F : Finset (Fin m) → (Fin m → Bool) → ℝ),
              unifAvg (fun y => ∑ K : Finset (Fin m), F K y) = ∑ K : Finset (Fin m), unifAvg (F K) := by
            intro F; unfold unifAvg; rw [Finset.sum_comm]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
          rw [hlin]
          apply Finset.sum_congr rfl
          intro J _
          rw [unifAvg_const_mul]
          congr 1
          have hprod : (fun y : Fin m → Bool => prodDensity β y * walsh J y) =
              fun y => ∏ j : Fin m, ((1 + β * bsign (y j)) * (if j ∈ J then bsign (y j) else 1)) := by
            funext y; unfold prodDensity walsh
            rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
          rw [hprod, unifAvg_prod (g := fun j z => (1 + β * bsign z) * (if j ∈ J then bsign z else 1))]
          have hfac : ∀ j : Fin m,
              (((1 + β * bsign true) * (if j ∈ J then bsign true else 1) +
                (1 + β * bsign false) * (if j ∈ J then bsign false else 1)) / 2) =
              if j ∈ J then β else 1 := by
            intro j
            by_cases hj : j ∈ J
            · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]; unfold bsign; norm_num; ring
            · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]; unfold bsign; norm_num; ring
          simp_rw [hfac]
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        have hrhs_β : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
            evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1)) =
            ∑ J : Finset (Fin m), fHat p J * β ^ J.card := by
          simp_rw [hcomp_eval, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro J _
          have hpull : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
              (fHat p J * ∏ j ∈ J, evalML h (fun u =>
                if hi : emb j u ∈ U then D.Z (ω ⟨emb j u, hi⟩) * realSign (D.X (ω ⟨emb j u, hi⟩)) else 1))) =
              fHat p J * ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
                evalML (blkProd J) (fun i =>
                  if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω _
            rw [hblkProd_eval J]; ring
          rw [hpull]
          congr 1
          -- Expectation of `∏ i ∈ S, Z_i * realSign(X_i)` is `b ^ S.card`!
          have hmon_b : ∀ S : Finset I, S ⊆ U →
              (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
                ∏ a ∈ S, (if ha : a ∈ U then D.Z (ω ⟨a, ha⟩) * realSign (D.X (ω ⟨a, ha⟩)) else 1)) =
              b ^ S.card := by
            intro S hSU
            have hrew : ∀ ω : U → D.Ω,
                (∏ i : U, D.prob (ω i)) *
                  ∏ a ∈ S, (if ha : a ∈ U then D.Z (ω ⟨a, ha⟩) * realSign (D.X (ω ⟨a, ha⟩)) else 1) =
                ∏ i : U, (D.prob (ω i) * (if i.val ∈ S then D.Z (ω i) * realSign (D.X (ω i)) else 1)) := by
              intro ω
              rw [Finset.prod_mul_distrib]
              congr 1
              symm
              rw [← Finset.prod_filter]
              refine Finset.prod_bij (fun (i : U) _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi; exact (mem_filter.mp hi).2
              · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
              · intro a ha; exact ⟨⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
              · intro i _; rw [dite_eq_left i.2]
            simp_rw [hrew]
            rw [← Fintype.prod_sum (fun (i : U) (x : D.Ω) =>
              D.prob x * (if i.val ∈ S then D.Z x * realSign (D.X x) else 1))]
            have hfac : ∀ i : U,
                (∑ x : D.Ω, D.prob x * (if i.val ∈ S then D.Z x * realSign (D.X x) else 1)) =
                if i.val ∈ S then b else 1 := by
              intro i
              by_cases hi : i.val ∈ S
              · rw [ite_eq_left hi]
                have hbias := D.bias_eq
                simpa only [hi, ↓reduceIte, realSign] using hbias
              · rw [ite_eq_right hi]
                have hps := D.prob_sum
                simpa only [hi, ↓reduceIte, mul_one] using hps
            simp_rw [hfac]
            rw [← Finset.prod_filter, Finset.prod_const]
            congr 1
            refine Finset.card_bij (fun (i : U) _ => i.val) ?_ ?_ ?_
            · intro i hi; exact (mem_filter.mp hi).2
            · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
            · intro a ha; exact ⟨⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
          -- Therefore `E_ω[evalML (blkProd J) (Z ⊙ sgn X)] = evalML (blkProd J) (const b) = (evalML h (const b))^|J| = β^|J|`!
          have hβ_eq : evalML h (fun _ => b) = β := by
            symm
            dsimp only [β]
            have h1 : ∀ y : Fin s → Bool,
                prodDensity b y * evalML h (fun u => bsign (y u)) =
                ∑ S : Finset (Fin s), h S * (prodDensity b y * walsh S y) := by
              intro y; unfold evalML; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro S _; unfold walsh; ring
            simp_rw [h1]
            have hlin : ∀ (F : Finset (Fin s) → (Fin s → Bool) → ℝ),
                unifAvg (fun y => ∑ S : Finset (Fin s), F S y) = ∑ S : Finset (Fin s), unifAvg (F S) := by
              intro F; unfold unifAvg; rw [Finset.sum_comm]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
            rw [hlin]
            unfold evalML
            apply Finset.sum_congr rfl
            intro S _
            rw [unifAvg_const_mul]
            congr 1
            have hprod : (fun y : Fin s → Bool => prodDensity b y * walsh S y) =
                fun y => ∏ u : Fin s, ((1 + b * bsign (y u)) * (if u ∈ S then bsign (y u) else 1)) := by
              funext y; unfold prodDensity walsh
              rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
            rw [hprod, unifAvg_prod (g := fun u z => (1 + b * bsign z) * (if u ∈ S then bsign z else 1))]
            have hfac : ∀ u : Fin s,
                (((1 + b * bsign true) * (if u ∈ S then bsign true else 1) +
                  (1 + b * bsign false) * (if u ∈ S then bsign false else 1)) / 2) =
                if u ∈ S then b else 1 := by
              intro u
              by_cases hu : u ∈ S
              · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left hu]; unfold bsign; norm_num; ring
              · rw [ite_eq_right hu, ite_eq_right hu, ite_eq_right hu]; unfold bsign; norm_num; ring
            simp_rw [hfac]
            rw [← Finset.prod_filter, Finset.prod_const]
            simp
          calc (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
                evalML (blkProd J) (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1))
              = ∑ S : Finset I, blkProd J S *
                  ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
                    ∏ a ∈ S, (if ha : a ∈ U then D.Z (ω ⟨a, ha⟩) * realSign (D.X (ω ⟨a, ha⟩)) else 1) := by
                unfold evalML
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro S _
                apply Finset.sum_congr rfl
                intro ω _; ring
            _ = ∑ S : Finset I, blkProd J S * ∏ _a ∈ S, b := by
                apply Finset.sum_congr rfl
                intro S _
                by_cases hS : blkProd J S = 0
                · rw [hS, zero_mul, zero_mul]
                · rw [hmon_b S (hblkProd_props J S hS).1, Finset.prod_const]
            _ = evalML (blkProd J) (fun _ => b) := rfl
            _ = ∏ _j ∈ J, evalML h (fun _ => b) := hblkProd_eval J (fun _ => b)
            _ = β ^ J.card := by rw [hβ_eq, Finset.prod_const]
        rw [hlhs_β, hrhs_β]
      -- Now apply `hlocal` pointwise at each `ω : U → D.Ω` and average!
      rw [hfp_eq, hbp_eq]
      dsimp only [nu]
      rw [← Finset.sum_sub_distrib]
      have hprob_nn : ∀ ω : U → D.Ω, 0 ≤ ∏ i : U, D.prob (ω i) := fun ω =>
        Finset.prod_nonneg fun i _ => D.prob_nonneg (ω i)
      have hprob_sum : ∑ ω : U → D.Ω, ∏ i : U, D.prob (ω i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : U) (x : D.Ω) => D.prob x)]
        simp [D.prob_sum]
      have hpt : ∀ ω : U → D.Ω,
          |(c0 * MvPolynomial.eval (Xext ω)
              (∑ S : Finset I, MvPolynomial.C (compC S * Zmul ω S) * Ag S)) -
            evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1)| ≤
          1 / 32 := by
        intro ω
        let cω : Finset I → ℝ := fun S => compC S * Zmul ω S
        have hcω_supp : ∀ S, cω S ≠ 0 → S ⊆ U ∧ (S.card : ℝ) ≤ 4 * b * (N : ℝ) :=
          fun S hS => hcomp_supp S (left_ne_zero_of_mul hS)
        have hcω_eval : ∀ x : I → ℝ,
            evalML cω x = evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * x i else x i) := by
          intro x
          unfold evalML
          apply Finset.sum_congr rfl
          intro S _
          by_cases hS : compC S = 0
          · simp [cω, hS]
          · have hSU := (hcomp_supp S hS).1
            dsimp only [cω, Zmul]
            rw [dite_eq_left hSU, mul_assoc]
            congr 1
            rw [← Finset.prod_attach S (fun a => if ha : a ∈ U then D.Z (ω ⟨a, ha⟩) * x a else x a),
              ← Finset.prod_attach S (fun a => x a), ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro ⟨a, ha⟩ _
            rw [dite_eq_left (hSU ha)]
        have hcω_cube : ∀ x : I → ℝ, (∀ i, |x i| ≤ 1) → |evalML cω x| ≤ 1 := by
          intro x hx
          rw [hcω_eval x]
          apply hcomp_cube
          intro i
          split_ifs with hi
          · rw [abs_mul]
            have hZ1 : |D.Z (ω ⟨i, hi⟩)| = 1 := by
              rcases D.Z_sign (ω ⟨i, hi⟩) with h | h <;> simp [h]
            rw [hZ1, one_mul]; exact hx i
          · exact hx i
        have hXplat : ∀ i : I, IsPlateau (Xext ω i) := by
          intro i; dsimp only [Xext]
          split_ifs with hi
          · exact D.X_plateau (ω ⟨i, hi⟩)
          · constructor <;> norm_num
        have hloc := hlocal cω hcω_supp hcω_cube (Xext ω) hXplat
        have heq_sgn : evalML cω (fun i => realSign (Xext ω i)) =
            evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1) := by
          rw [hcω_eval]
          congr 1; funext i
          dsimp only [Xext]
          split_ifs with hi
          · rfl
          · simp [realSign]
        rw [heq_sgn] at hloc
        exact hloc
      calc ∑ ω : U → D.Ω,
            ((∏ i : U, D.prob (ω i)) *
              (c0 * MvPolynomial.eval (Xext ω)
                (∑ S : Finset I, MvPolynomial.C (compC S * Zmul ω S) * Ag S)) -
             (∏ i : U, D.prob (ω i)) *
              evalML compC (fun i => if hi : i ∈ U then D.Z (ω ⟨i, hi⟩) * realSign (D.X (ω ⟨i, hi⟩)) else 1))
          ≤ ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) * (1 / 32 : ℝ) := by
            apply Finset.sum_le_sum
            intro ω _
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpt ω)) (hprob_nn ω)
        _ = 1 / 32 := by rw [← Finset.sum_mul, hprob_sum, one_mul]
    -- Apply `low_degree_fourier_lower` with `k = (m - 129) / 128`!
    let k : ℕ := (m - 129) / 128
    have hkm : 128 * (k + 1) < m := by omega
    have hexJ : ∃ J : Finset (Fin m), k < J.card ∧ fHat f J ≠ 0 := by
      by_contra hall
      push Not at hall
      have := low_degree_fourier_lower hβ_lo hβ_hi hclose hall
      omega
    obtain ⟨J, hJk, hJf⟩ := hexJ
    rw [hfHat J] at hJf
    -- Expand `nu (blkProd J) ≠ 0` to find a single `S`!
    have hnu_expand : nu (blkProd J) =
        ∑ S : Finset I, blkProd J S * (c0 *
          ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
            (Zmul ω S * MvPolynomial.eval (Xext ω) (Ag S))) := by
      dsimp only [nu]
      have h1 : ∀ ω : U → D.Ω,
          (∏ i : U, D.prob (ω i)) *
            (c0 * MvPolynomial.eval (Xext ω) (∑ S : Finset I, MvPolynomial.C (blkProd J S * Zmul ω S) * Ag S)) =
          ∑ S : Finset I, blkProd J S * (c0 * ((∏ i : U, D.prob (ω i)) *
            (Zmul ω S * MvPolynomial.eval (Xext ω) (Ag S)))) := by
        intro ω
        rw [map_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [map_mul, MvPolynomial.eval_C]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hnu_expand] at hJf
    have hexS : ∃ S : Finset I, blkProd J S * (c0 *
        ∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
          (Zmul ω S * MvPolynomial.eval (Xext ω) (Ag S))) ≠ 0 := by
      by_contra hall; push Not at hall; exact hJf (Finset.sum_eq_zero fun S _ => hall S)
    obtain ⟨S, hSne⟩ := hexS
    have hblk_ne : blkProd J S ≠ 0 := left_ne_zero_of_mul hSne
    have hmom_ne : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
        (Zmul ω S * MvPolynomial.eval (Xext ω) (Ag S))) ≠ 0 :=
      right_ne_zero_of_mul (right_ne_zero_of_mul hSne)
    obtain ⟨hSU, hJS, hS_hi⟩ := hblkProd_props J S hblk_ne
    have hmom_ne' : (∑ ω : U → D.Ω, (∏ i : U, D.prob (ω i)) *
        ((∏ i ∈ S.attach, D.Z (ω ⟨i.1, hSU i.2⟩)) *
          MvPolynomial.eval (fun a => if ha : a ∈ U then D.X (ω ⟨a, ha⟩) else 1) (Ag S))) ≠ 0 := by
      simpa only [Zmul, dite_eq_left hSU, Xext] using hmom_ne
    have hwdeg_ge := moment_nonzero_implies_wdeg_ge hw D hSU hmom_ne'
    refine ⟨S, hSU, hS_hi, ?_, hwdeg_ge⟩
    -- Lower bound on `S.card`: `S.card ≥ J.card ≥ k + 1 ≥ m / 128 - 1 ≥ b^2 * N / 640 - 2`.
    have hS_m : (m : ℝ) / 128 - 1 ≤ (S.card : ℝ) := by
      have hm_le : m ≤ 128 * (S.card + 1) := by omega
      have : (m : ℝ) ≤ 128 * ((S.card : ℝ) + 1) := by exact_mod_cast hm_le
      linarith
    have hm_N : (N : ℝ) / (s : ℝ) - 1 ≤ (m : ℝ) := by
      have hdiv : N < (m + 1) * s := by
        have := Nat.lt_div_mul_add (a := N) hs_pos
        dsimp only [m]
        linarith
      have hdivR : (N : ℝ) < ((m : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hdiv
      have hsposR : (0 : ℝ) < s := by exact_mod_cast hs_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hsposR]
      linarith
    have hNs : b ^ 2 * (N : ℝ) / 640 ≤ (N : ℝ) / (128 * (s : ℝ)) := by
      have hsposR : (0 : ℝ) < s := by exact_mod_cast hs_pos
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : b ^ 2 * (s : ℝ) ≤ 5 := by
        have := mul_le_mul_of_nonneg_left hs_le5 (sq_nonneg b)
        have hsimp : b ^ 2 * (5 / b ^ 2) = 5 := by field_simp [hb0.ne']
        linarith
      nlinarith
    have hdiv128 : ((N : ℝ) / (s : ℝ) - 1) / 128 = (N : ℝ) / (128 * (s : ℝ)) - 1 / 128 := by ring
    linarith

/-- Restricting a global tensor product `A = ⊗_g A_g` to class `g` by fixing all other classes
at the plateau point `1` yields a local linear map `c0 • A g` inheriting the plateau approximation
guarantee on all admissible class-`g` multilinear polynomials. -/
private lemma local_approx_of_tensor {G : ℕ} {I : Fin G → Type*}
    [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    {d B : ℝ} (hd : 0 < d)
    (w : ∀ g : Fin G, I g → ℝ)
    (hw : ∀ g i, d * (2 : ℝ)⁻¹ ^ (g.val + 1) < w g i ∧ w g i ≤ d * (2 : ℝ)⁻¹ ^ g.val)
    (cap : Fin G → ℕ)
    (hcap : ∀ g, cap g ≤ Fintype.card (I g) ∧ cap g ≤ 2 ^ (g.val + 1))
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ)
    (hA : ∀ (c : (∀ g, Finset (I g)) → ℝ),
      (∀ x : ∀ g, I g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1) →
      (∀ S, c S ≠ 0 → ∑ g, ∑ i ∈ S g, w g i ≤ d) →
      (∀ S, c S ≠ 0 → ∀ g, (S g).card ≤ cap g) →
      wdeg (Sigma.uncurry w) (tensorApply A c) ≤ B * d ∧
      ∀ x : ∀ g, I g → ℝ, (∀ g i, IsPlateau (x g i)) →
        |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
          evalMulti c (fun g i => realSign (x g i))| ≤ 1 / 32)
    (g : Fin G) (U : Finset (I g)) (hU_card : U.card = cap g)
    {b : ℝ} (hb8 : b ≤ 1 / 8)
    (c : Finset (I g) → ℝ)
    (hc_supp : ∀ S, c S ≠ 0 → S ⊆ U ∧ (S.card : ℝ) ≤ 4 * b * (U.card : ℝ))
    (hc_cube : ∀ x : I g → ℝ, (∀ i, |x i| ≤ 1) → |evalML c x| ≤ 1)
    (x : I g → ℝ) (hx : ∀ i, IsPlateau (x i)) :
    |(∏ g' ∈ univ.erase g, MvPolynomial.eval (fun _ : I g' => (1 : ℝ)) (A g' ∅)) *
        MvPolynomial.eval x (∑ S : Finset (I g), MvPolynomial.C (c S) * A g S) -
      evalML c (fun i => realSign (x i))| ≤ 1 / 32 := by
  let c0 : ℝ := ∏ g' ∈ univ.erase g, MvPolynomial.eval (fun _ : I g' => (1 : ℝ)) (A g' ∅)
  let liftS : Finset (I g) → (∀ g' : Fin G, Finset (I g')) := fun S g' =>
    if h : g' = g then h ▸ S else ∅
  let cGlob : (∀ g' : Fin G, Finset (I g')) → ℝ := fun S =>
    if ∀ g', g' ≠ g → S g' = ∅ then c (S g) else 0
  have hlift_ne : ∀ S g', g' ≠ g → liftS S g' = ∅ := fun S g' hne => by
    dsimp only [liftS]; rw [dite_eq_right hne]
  have hlift_eq : ∀ S, liftS S g = S := fun S => by
    dsimp only [liftS]; rw [dite_eq_left rfl]
  have hlift_inj : Function.Injective liftS := by
    intro S₁ S₂ hEq
    have := congrFun hEq g
    rwa [hlift_eq, hlift_eq] at this
  have hcGlob_eval : ∀ y : ∀ g', I g' → ℝ, evalMulti cGlob y = evalML c (y g) := by
    intro y
    unfold evalMulti evalML
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image liftS))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [cGlob]
      rw [ite_eq_left (hlift_ne S), hlift_eq]
      congr 1
      rw [Finset.prod_eq_single g]
      · rw [hlift_eq]
      · intro g' _ hne; rw [hlift_ne S g' hne]; simp
      · intro hnot; exact False.elim (hnot (mem_univ g))
    · intro S _ hnot
      dsimp only [cGlob]
      have hfalse : ¬(∀ g', g' ≠ g → S g' = ∅) := by
        intro hall
        apply hnot
        rw [Finset.mem_image]
        refine ⟨S g, mem_univ _, ?_⟩
        funext g'
        dsimp only [liftS]
        split_ifs with h
        · subst h; rfl
        · exact (hall g' h).symm
      rw [ite_eq_right hfalse, zero_mul]
  have hcGlob_wt : ∀ S, cGlob S ≠ 0 → ∑ g', ∑ i ∈ S g', w g' i ≤ d := by
    intro S hS
    dsimp only [cGlob] at hS
    have hall : ∀ g', g' ≠ g → S g' = ∅ := by
      by_contra hnot; rw [ite_eq_right hnot] at hS; exact hS rfl
    rw [ite_eq_left hall] at hS
    have hsum_eq : ∑ g', ∑ i ∈ S g', w g' i = ∑ i ∈ S g, w g i := by
      rw [Finset.sum_eq_single g]
      · intro g' _ hne; rw [hall g' hne]; simp
      · intro hnot; exact False.elim (hnot (mem_univ g))
    rw [hsum_eq]
    have ⟨_, hcard⟩ := hc_supp (S g) hS
    calc ∑ i ∈ S g, w g i
        ≤ ∑ _i ∈ S g, (d * (2 : ℝ)⁻¹ ^ g.val) :=
          Finset.sum_le_sum fun i _ => (hw g i).2
      _ = ((S g).card : ℝ) * (d * (2 : ℝ)⁻¹ ^ g.val) := by simp
      _ ≤ (4 * b * (U.card : ℝ)) * (d * (2 : ℝ)⁻¹ ^ g.val) := by gcongr
      _ ≤ (4 * (1 / 8) * ((2 ^ (g.val + 1) : ℕ) : ℝ)) * (d * (2 : ℝ)⁻¹ ^ g.val) := by
          rw [hU_card]
          have hc2 : ((cap g : ℕ) : ℝ) ≤ ((2 ^ (g.val + 1) : ℕ) : ℝ) := by
            exact_mod_cast (hcap g).2
          gcongr
      _ = d := by
          push_cast
          rw [pow_succ, inv_pow]
          have h2 : (2 : ℝ) ^ g.val ≠ 0 := by positivity
          field_simp; ring
  have hcGlob_cap : ∀ S, cGlob S ≠ 0 → ∀ g', (S g').card ≤ cap g' := by
    intro S hS g'
    dsimp only [cGlob] at hS
    have hall : ∀ g'', g'' ≠ g → S g'' = ∅ := by
      by_contra hnot; rw [ite_eq_right hnot] at hS; exact hS rfl
    rw [ite_eq_left hall] at hS
    by_cases hg' : g' = g
    · subst hg'
      exact (Finset.card_le_card (hc_supp (S g') hS).1).trans (le_of_eq hU_card)
    · rw [hall g' hg']; simp
  let xGlob : ∀ g' : Fin G, I g' → ℝ := fun g' =>
    if h : g' = g then h ▸ x else fun _ => 1
  have hxGlob_plat : ∀ g' i, IsPlateau (xGlob g' i) := by
    intro g' i; dsimp only [xGlob]
    split_ifs with h
    · subst h; exact hx i
    · constructor <;> norm_num
  have hres := (hA cGlob (fun y hy => by rw [hcGlob_eval y]; exact hc_cube (y g) (hy g))
    hcGlob_wt hcGlob_cap).2 xGlob hxGlob_plat
  have heval_eq : MvPolynomial.eval (Sigma.uncurry xGlob) (tensorApply A cGlob) =
      c0 * MvPolynomial.eval x (∑ S : Finset (I g), MvPolynomial.C (c S) * A g S) := by
    unfold tensorApply
    rw [map_sum, map_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image liftS))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [cGlob]
      rw [ite_eq_left (hlift_ne S), hlift_eq, map_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_C, map_prod, ← Finset.mul_prod_erase _ _ (mem_univ g), hlift_eq]
      have hfac_g : MvPolynomial.eval (Sigma.uncurry xGlob) (MvPolynomial.rename (Sigma.mk g) (A g S)) =
          MvPolynomial.eval x (A g S) := by
        rw [MvPolynomial.eval_rename]
        congr 2; funext i; simp [Sigma.uncurry, xGlob]
      have hfac_other : (∏ g' ∈ univ.erase g,
          MvPolynomial.eval (Sigma.uncurry xGlob) (MvPolynomial.rename (Sigma.mk g') (A g' (liftS S g')))) = c0 := by
        dsimp only [c0]
        apply Finset.prod_congr rfl
        intro g' hg'
        have hne := (mem_erase.mp hg').1
        rw [hlift_ne S g' hne, MvPolynomial.eval_rename]
        congr 2; funext i; simp [Sigma.uncurry, xGlob, hne]
      rw [hfac_g, hfac_other]; ring
    · intro S _ hnot
      dsimp only [cGlob]
      have hfalse : ¬(∀ g', g' ≠ g → S g' = ∅) := by
        intro hall; apply hnot; rw [Finset.mem_image]
        refine ⟨S g, mem_univ _, ?_⟩
        funext g'; dsimp only [liftS]
        split_ifs with h
        · subst h; rfl
        · exact (hall g' h).symm
      rw [ite_eq_right hfalse, map_zero, zero_mul, map_zero]
  have hsgn_eq : evalMulti cGlob (fun g' i => realSign (xGlob g' i)) =
      evalML c (fun i => realSign (x i)) := by
    rw [hcGlob_eval]
    congr 1; funext i; simp [xGlob]
  rw [heval_eq, hsgn_eq] at hres
  exact hres

/-- **Theorem 1''' (classwise linear rounding lower bound).**
For costs `0 < w_{g, i} ≤ d` grouped into dyadic classes `d 2^{-g-1} < w_{g, i} ≤ d 2^{-g}`,
integer caps `0 ≤ cap g ≤ min(|I_g|, 2^{g+1})`, and a tensor product `A = ⊗_g A_g` of classwise
linear maps achieving weighted degree at most `B * d` and plateau error at most `1/32` on all
admissible multilinear polynomials of real-cube norm at most `1`, we have
`1 + ∑_g 2^{-g} cap_g ≤ 2^27 (B + 1) 2^B`. -/
theorem filterLower {G : ℕ} {I : Fin G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    {d B : ℝ} (hd : 0 < d)
    (w : ∀ g : Fin G, I g → ℝ)
    (hw : ∀ g i, d * (2 : ℝ)⁻¹ ^ (g.val + 1) < w g i ∧ w g i ≤ d * (2 : ℝ)⁻¹ ^ g.val)
    (cap : Fin G → ℕ)
    (hcap : ∀ g, cap g ≤ Fintype.card (I g) ∧ cap g ≤ 2 ^ (g.val + 1))
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ)
    (hA : ∀ (c : (∀ g, Finset (I g)) → ℝ),
      (∀ x : ∀ g, I g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1) →
      (∀ S, c S ≠ 0 → ∑ g, ∑ i ∈ S g, w g i ≤ d) →
      (∀ S, c S ≠ 0 → ∀ g, (S g).card ≤ cap g) →
      wdeg (Sigma.uncurry w) (tensorApply A c) ≤ B * d ∧
      ∀ x : ∀ g, I g → ℝ, (∀ g i, IsPlateau (x g i)) →
        |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
          evalMulti c (fun g i => realSign (x g i))| ≤ 1 / 32) :
    1 + ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ) ≤
      (2 : ℝ) ^ (27 : ℕ) * (B + 1) * (2 : ℝ) ^ B := by
  -- Normalized weights `wNorm g i = w g i / d ∈ (2^{-(g+1)}, 2^{-g}]`.
  let wNorm : ∀ g : Fin G, I g → ℝ := fun g i => w g i / d
  have hw_pos : ∀ g i, 0 < w g i := fun g i => lt_trans (by positivity) (hw g i).1
  have hwNorm_bounds : ∀ g i, (2 : ℝ)⁻¹ ^ (g.val + 1) < wNorm g i ∧ wNorm g i ≤ (2 : ℝ)⁻¹ ^ g.val := by
    intro g i
    dsimp only [wNorm]
    constructor
    · rw [lt_div_iff₀ hd]; linarith [(hw g i).1]
    · rw [div_le_iff₀ hd]; linarith [(hw g i).2]
  have hwNorm_nn : ∀ g i, 0 ≤ wNorm g i := fun g i => div_nonneg (hw_pos g i).le hd.le
  -- Step 1: Test the constant polynomial `1` to obtain `0 ≤ B` and `eval 1 (A g ∅) ≠ 0`.
  let cOne : (∀ g, Finset (I g)) → ℝ := fun S => if S = (fun _ => ∅) then 1 else 0
  have hcOne_eval : ∀ x : ∀ g, I g → ℝ, evalMulti cOne x = 1 := by
    intro x; unfold evalMulti; dsimp only [cOne]
    rw [Finset.sum_eq_single (fun _ => ∅)]
    · simp
    · intro S _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  have hOne := hA cOne (fun x _ => by rw [hcOne_eval x]; norm_num)
    (fun S hS => by
      have hSe : S = fun _ => ∅ := by by_contra hne; simp [cOne, hne] at hS
      subst hSe; simp [hd.le])
    (fun S hS g => by
      have hSe : S = fun _ => ∅ := by by_contra hne; simp [cOne, hne] at hS
      subst hSe; simp)
  have hB_nn : 0 ≤ B := by
    have h0 : 0 ≤ wdeg (Sigma.uncurry w) (tensorApply A cOne) :=
      wdeg_nonneg (w := Sigma.uncurry w) (fun p => (hw_pos p.1 p.2).le) (tensorApply A cOne)
    have hBd : 0 ≤ B * d := h0.trans hOne.1
    exact nonneg_of_mul_nonneg_left hBd hd
  -- Step 2: Choose `U g ⊆ univ` of cardinality `cap g` for each class `g`.
  have hexU : ∀ g : Fin G, ∃ U : Finset (I g), U.card = cap g := by
    intro g
    obtain ⟨U, _, hU⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (I g))) (n := cap g)
      (by rw [Finset.card_univ]; exact (hcap g).1)
    exact ⟨U, hU⟩
  choose U hU_card using hexU
  -- Step 3: Apply `filterPack` from `FilterPack.lean` at `q = 1 / (B + 2)`.
  let q : ℝ := 1 / (B + 2)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  let Opt : Fin G → Type _ := fun g => { S : Finset (I g) // S ⊆ U g ∧ (∑ i ∈ S, wNorm g i) ≤ q }
  have : ∀ g, Nonempty (Opt g) := fun g => ⟨⟨∅, Finset.empty_subset _, by simp [hq_pos.le]⟩⟩
  let xOpt : ∀ g, Opt g → ℝ := fun g S => ∑ i ∈ S.val, wNorm g i
  let vOpt : ∀ g, Opt g → ℝ := fun g S => wdeg (wNorm g) (A g S.val)
  have hx_bounds : ∀ g a, 0 ≤ xOpt g a ∧ xOpt g a ≤ q := fun g a =>
    ⟨Finset.sum_nonneg fun i _ => hwNorm_nn g i, a.2.2⟩
  have hx_zero : ∀ g, ∃ a, xOpt g a = 0 := fun g =>
    ⟨⟨∅, Finset.empty_subset _, by simp [hq_pos.le]⟩, by simp [xOpt]⟩
  have hpack : ∀ s : ∀ g, Opt g, (∑ g, xOpt g (s g)) ≤ 1 → (∑ g, vOpt g (s g)) ≤ B := by
    intro s hs
    let S0 : ∀ g, Finset (I g) := fun g => (s g).val
    let cS : (∀ g, Finset (I g)) → ℝ := fun S => if S = S0 then 1 else 0
    have hcS_eval : ∀ x : ∀ g, I g → ℝ, evalMulti cS x = ∏ g, ∏ i ∈ S0 g, x g i := by
      intro x; unfold evalMulti; dsimp only [cS]
      rw [Finset.sum_eq_single S0]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (mem_univ _))
    have hcS_apply : tensorApply A cS = ∏ g : Fin G, MvPolynomial.rename (Sigma.mk g) (A g (S0 g)) := by
      unfold tensorApply; dsimp only [cS]
      rw [Finset.sum_eq_single S0]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (mem_univ _))
    have hS0_cube : ∀ x : ∀ g, I g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti cS x| ≤ 1 := by
      intro x hx; rw [hcS_eval x, Finset.abs_prod]
      have hfac : ∀ g : Fin G, |∏ i ∈ S0 g, x g i| ≤ 1 := by
        intro g; rw [Finset.abs_prod]
        calc ∏ i ∈ S0 g, |x g i| ≤ ∏ _i ∈ S0 g, (1 : ℝ) := by
              gcongr with i; exact hx g i
          _ = 1 := Finset.prod_const_one
      calc ∏ g : Fin G, |∏ i ∈ S0 g, x g i| ≤ ∏ _g : Fin G, (1 : ℝ) := by
            gcongr with g; exact hfac g
        _ = 1 := Finset.prod_const_one
    have hS0_wt : ∀ S, cS S ≠ 0 → ∑ g, ∑ i ∈ S g, w g i ≤ d := by
      intro S hS
      have hSe : S = S0 := by by_contra hne; simp [cS, hne] at hS
      subst hSe
      have h1 : (∑ g, ∑ i ∈ S0 g, w g i) / d ≤ 1 := by
        have hrew : (∑ g, ∑ i ∈ S0 g, w g i) / d = ∑ g, xOpt g (s g) := by
          dsimp only [xOpt, wNorm, S0]
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
        rw [hrew]; exact hs
      exact (div_le_one hd).mp h1
    have hS0_cap : ∀ S, cS S ≠ 0 → ∀ g, (S g).card ≤ cap g := by
      intro S hS g
      have hSe : S = S0 := by by_contra hne; simp [cS, hne] at hS
      subst hSe
      exact (Finset.card_le_card (s g).2.1).trans (le_of_eq (hU_card g))
    have hres := hA cS hS0_cube hS0_wt hS0_cap
    -- Every factor `A g (S0 g)` is nonzero by plateau approximation at `1`.
    have hAg_ne : ∀ g : Fin G, A g (S0 g) ≠ 0 := by
      have hplat := hres.2 (fun _ _ => 1) (fun _ _ => by constructor <;> norm_num)
      rw [hcS_apply, hcS_eval, map_prod] at hplat
      simp only [realSign, zero_le_one, ↓reduceIte, Finset.prod_const_one] at hplat
      have hprod_ne : (∏ g : Fin G,
          MvPolynomial.eval (Sigma.uncurry (fun (g' : Fin G) (_ : I g') => (1 : ℝ)))
            (MvPolynomial.rename (Sigma.mk g) (A g (S0 g)))) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg, abs_one] at hplat
        norm_num at hplat
      intro g h0
      apply hprod_ne
      exact Finset.prod_eq_zero (mem_univ g) (by simp [h0])
    have hsum_le := sum_wdeg_le_wdeg_prod_rename wNorm (fun g => A g (S0 g)) hAg_ne
    have hw_scale : wdeg (Sigma.uncurry wNorm) (tensorApply A cS) =
        d⁻¹ * wdeg (Sigma.uncurry w) (tensorApply A cS) := by
      have hfun : Sigma.uncurry wNorm = fun p : Σ g, I g => d⁻¹ * Sigma.uncurry w p := by
        funext ⟨g, i⟩; simp [Sigma.uncurry, wNorm, div_eq_inv_mul]
      rw [hfun]
      exact wdeg_smul_weights (inv_nonneg.mpr hd.le) _
    rw [← hcS_apply] at hsum_le
    calc ∑ g, vOpt g (s g)
        ≤ wdeg (Sigma.uncurry wNorm) (tensorApply A cS) := hsum_le
      _ = d⁻¹ * wdeg (Sigma.uncurry w) (tensorApply A cS) := hw_scale
      _ ≤ d⁻¹ * (B * d) := mul_le_mul_of_nonneg_left hres.1 (inv_nonneg.mpr hd.le)
      _ = B := by field_simp [hd.ne']
  obtain ⟨lam, hlam_nn, hpack_bd⟩ := filterPack xOpt vOpt hx_bounds hx_zero hpack
  let M_g : Fin G → ℝ := fun g => univ.sup' univ_nonempty (fun a : Opt g => vOpt g a - lam * xOpt g a)
  have hM_nn : ∀ g, 0 ≤ M_g g := by
    intro g
    let a0 : Opt g := ⟨∅, Finset.empty_subset _, by simp [hq_pos.le]⟩
    have hle : vOpt g a0 - lam * xOpt g a0 ≤ M_g g :=
      Finset.le_sup' (f := fun a : Opt g => vOpt g a - lam * xOpt g a) (mem_univ a0)
    have hv0 : 0 ≤ vOpt g a0 := wdeg_nonneg (hwNorm_nn g) _
    have hx0 : xOpt g a0 = 0 := by simp [xOpt, a0]
    rw [hx0, mul_zero, sub_zero] at hle
    linarith
  have hlam_lt : lam < B + 1 := by
    have hsum_nn : 0 ≤ ∑ g : Fin G, M_g g := Finset.sum_nonneg fun g _ => hM_nn g
    have h1 : (1 - q) * lam ≤ B := by linarith
    have h1q : 1 - q = (B + 1) / (B + 2) := by
      dsimp only [q]; field_simp [show B + 2 ≠ 0 by linarith]; ring
    rw [h1q, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h1
    nlinarith
  have hsumM_le : ∑ g : Fin G, M_g g ≤ B + 1 - lam := by
    have hqlam : q * lam < 1 := by
      dsimp only [q]; rw [one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
    linarith
  -- Step 4: Choose `b` and build the moment distribution `D`.
  let b1 : ℝ := (2 : ℝ) ^ (-lam / 2) / (64 * Real.sqrt (lam + 4))
  let b : ℝ := min b1 (q / 8)
  have hb1_pos : 0 < b1 := by
    dsimp only [b1]
    have h1 : 0 < (2 : ℝ) ^ (-lam / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < Real.sqrt (lam + 4) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hb_pos : 0 < b := lt_min hb1_pos (by linarith)
  have hb_le_b1 : b ≤ b1 := min_le_left _ _
  have hb_le_q8 : b ≤ q / 8 := min_le_right _ _
  have hb8 : b ≤ 1 / 8 := by
    have hq1 : q ≤ 1 := by dsimp only [q]; rw [div_le_one (by linarith)]; linarith
    linarith
  obtain ⟨D⟩ := exists_moment_dist hlam_nn hb_pos.le hb_le_b1
  let r : ℕ := 2 * Nat.ceil (lam / 2) + 1
  have hr_ge : lam + 1 ≤ (r : ℝ) := by
    have hceil : lam / 2 ≤ (Nat.ceil (lam / 2) : ℝ) := Nat.le_ceil _
    dsimp only [r]; push_cast; linarith
  -- Step 5: Obtain a sparse witness in each class `g`.
  have hclass : ∀ g : Fin G,
      b ^ 2 / 1280 * ((2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ)) - (2 : ℝ)⁻¹ ^ g.val ≤ M_g g := by
    intro g
    let c0 : ℝ := ∏ g' ∈ univ.erase g, MvPolynomial.eval (fun _ : I g' => (1 : ℝ)) (A g' ∅)
    have hlocal : ∀ c : Finset (I g) → ℝ,
        (∀ S, c S ≠ 0 → S ⊆ U g ∧ (S.card : ℝ) ≤ 4 * b * ((U g).card : ℝ)) →
        (∀ x : I g → ℝ, (∀ i, |x i| ≤ 1) → |evalML c x| ≤ 1) →
        ∀ x : I g → ℝ, (∀ i, IsPlateau (x i)) →
          |c0 * MvPolynomial.eval x (∑ S : Finset (I g), MvPolynomial.C (c S) * A g S) -
            evalML c (fun i => realSign (x i))| ≤ 1 / 32 :=
      fun c hc_supp hc_cube x hx =>
        local_approx_of_tensor hd w hw cap hcap A hA g (U g) (hU_card g) hb8 c hc_supp hc_cube x hx
    obtain ⟨S, hSU, hS_hi, hS_lo, hSwdeg⟩ :=
      sparse_class_witness (hwNorm_nn g) (U g) hb_pos hb8 D (A g) hlocal
    -- Verify `S ∈ Opt g`, i.e., `∑ i ∈ S, wNorm g i ≤ q`.
    have hS_wt_le : (∑ i ∈ S, wNorm g i) ≤ q := by
      calc ∑ i ∈ S, wNorm g i
          ≤ ∑ _i ∈ S, (2 : ℝ)⁻¹ ^ g.val := Finset.sum_le_sum fun i _ => (hwNorm_bounds g i).2
        _ = (S.card : ℝ) * (2 : ℝ)⁻¹ ^ g.val := by simp
        _ ≤ (4 * b * ((U g).card : ℝ)) * (2 : ℝ)⁻¹ ^ g.val := by gcongr
        _ ≤ (4 * (q / 8) * ((2 ^ (g.val + 1) : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ g.val := by
            rw [hU_card g]
            have hc2 : ((cap g : ℕ) : ℝ) ≤ ((2 ^ (g.val + 1) : ℕ) : ℝ) := by
              exact_mod_cast (hcap g).2
            gcongr
        _ = q := by
            push_cast
            rw [pow_succ, inv_pow]
            have h2 : (2 : ℝ) ^ g.val ≠ 0 := by positivity
            field_simp; ring
    let aS : Opt g := ⟨S, hSU, hS_wt_le⟩
    have hM_ge : vOpt g aS - lam * xOpt g aS ≤ M_g g :=
      Finset.le_sup' (f := fun a : Opt g => vOpt g a - lam * xOpt g a) (mem_univ aS)
    have hx_ge : (2 : ℝ)⁻¹ ^ (g.val + 1) * (S.card : ℝ) ≤ xOpt g aS := by
      calc (2 : ℝ)⁻¹ ^ (g.val + 1) * (S.card : ℝ)
          = ∑ _i ∈ S, (2 : ℝ)⁻¹ ^ (g.val + 1) := by simp [mul_comm]
        _ ≤ ∑ i ∈ S, wNorm g i := Finset.sum_le_sum fun i _ => (hwNorm_bounds g i).1.le
    have hx_nn : 0 ≤ xOpt g aS := Finset.sum_nonneg fun i _ => hwNorm_nn g i
    have hdiff_ge : xOpt g aS ≤ vOpt g aS - lam * xOpt g aS := by
      have : (lam + 1) * xOpt g aS ≤ (r : ℝ) * xOpt g aS :=
        mul_le_mul_of_nonneg_right hr_ge hx_nn
      dsimp only [vOpt, xOpt, aS] at this hSwdeg ⊢
      linarith
    have hpow_half : (2 : ℝ)⁻¹ ^ (g.val + 1) = (2 : ℝ)⁻¹ ^ g.val / 2 := by
      rw [pow_succ]; ring
    have hlo' : b ^ 2 / 1280 * ((2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ)) - (2 : ℝ)⁻¹ ^ g.val ≤
        (2 : ℝ)⁻¹ ^ (g.val + 1) * (S.card : ℝ) := by
      rw [hU_card g] at hS_lo
      rw [hpow_half]
      have hmul := mul_le_mul_of_nonneg_left hS_lo (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ g.val / 2)
      linarith
    linarith
  -- Step 6: Sum over all `g : Fin G` and bound `K`.
  have hgeom : ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 : ℝ)⁻¹ ^ k)]
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ G := by positivity
    have hdiv : ((2 : ℝ)⁻¹ ^ G - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ G) := by ring
    linarith
  have hsum_class := Finset.sum_le_sum fun g (_ : g ∈ univ) => hclass g
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_class
  have hK_step : b ^ 2 / 1280 * (∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ)) ≤ B + 3 - lam := by
    linarith
  -- Bound `1 / b^2 = max (1 / b1^2) (64 / q^2)`.
  let t : ℝ := B + 1 - lam
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have hinv_b2 : (B + 3 - lam) / b ^ 2 ≤ 81920 * (B + 1) * (2 : ℝ) ^ B := by
    have hdiv_le : (B + 3 - lam) / b ^ 2 ≤
        max ((B + 3 - lam) / b1 ^ 2) ((B + 3 - lam) / (q / 8) ^ 2) := by
      rcases le_total b1 (q / 8) with hle | hle
      · have hb_eq : b = b1 := min_eq_left hle
        rw [hb_eq]; exact le_max_left _ _
      · have hb_eq : b = q / 8 := min_eq_right hle
        rw [hb_eq]; exact le_max_right _ _
    refine hdiv_le.trans (max_le ?_ ?_)
    · -- Branch 1: `(t + 2) / b1^2 = 4096 * (t + 2) * (lam + 4) * 2^lam ≤ 81920 * (B + 1) * 2^B`.
      have hb1_sq : b1 ^ 2 = (2 : ℝ) ^ (-lam) / (4096 * (lam + 4)) := by
        dsimp only [b1]
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        have : -lam / 2 * (2 : ℕ) = -lam := by push_cast; ring
        rw [this]; norm_num
      have hdiv1 : (B + 3 - lam) / b1 ^ 2 = 4096 * (t + 2) * (lam + 4) * (2 : ℝ) ^ lam := by
        rw [hb1_sq, div_div_eq_mul_div, Real.rpow_neg (by norm_num), div_inv_eq_mul]
        dsimp only [t]; ring
      rw [hdiv1]
      have h2lam : (2 : ℝ) ^ lam = (2 : ℝ) ^ (B + 1) * (2 : ℝ) ^ (-t) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; dsimp only [t]; ring
      have h2B1 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      rw [h2lam, h2B1]
      have ht2 := add_two_mul_two_rpow_neg_le ht_nn
      have hlam4 : lam + 4 ≤ 5 * (B + 1) := by linarith
      have h2B_pos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
      calc 4096 * (t + 2) * (lam + 4) * (2 * (2 : ℝ) ^ B * (2 : ℝ) ^ (-t))
          = 8192 * ((t + 2) * (2 : ℝ) ^ (-t)) * (lam + 4) * (2 : ℝ) ^ B := by ring
        _ ≤ 8192 * 2 * (5 * (B + 1)) * (2 : ℝ) ^ B := by
            gcongr
        _ = 81920 * (B + 1) * (2 : ℝ) ^ B := by ring
    · -- Branch 2: `(B + 3 - lam) / (q / 8)^2 = 64 * (B + 3 - lam) * (B + 2)^2 ≤ 81920 * (B + 1) * 2^B`.
      have hdiv2 : (B + 3 - lam) / (q / 8) ^ 2 = 64 * (B + 3 - lam) * (B + 2) ^ 2 := by
        dsimp only [q]
        have hB2 : B + 2 ≠ 0 := by linarith
        field_simp; ring
      rw [hdiv2]
      have h1 : B + 3 - lam ≤ 3 * (B + 1) := by linarith
      have h2 : (B + 2) ^ 2 ≤ 4 * (B + 1) ^ 2 := by nlinarith
      have h3 := sq_add_one_le_five_mul_two_rpow hB_nn
      have h2B_pos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
      calc 64 * (B + 3 - lam) * (B + 2) ^ 2
          ≤ 64 * (3 * (B + 1)) * (4 * (B + 1) ^ 2) := by gcongr
        _ = 768 * (B + 1) * (B + 1) ^ 2 := by ring
        _ ≤ 768 * (B + 1) * (5 * (2 : ℝ) ^ B) := by gcongr
        _ = 3840 * (B + 1) * (2 : ℝ) ^ B := by ring
        _ ≤ 81920 * (B + 1) * (2 : ℝ) ^ B := by nlinarith
  have hsum_bd : ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ) ≤
      1280 * (81920 * (B + 1) * (2 : ℝ) ^ B) := by
    have hmul := mul_le_mul_of_nonneg_left hK_step (by positivity : 0 ≤ 1280 / b ^ 2)
    have hsimp : 1280 / b ^ 2 * (b ^ 2 / 1280 * ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ)) =
        ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * (cap g : ℝ) := by
      field_simp [hb_pos.ne']
    rw [hsimp] at hmul
    have hrhs : 1280 / b ^ 2 * (B + 3 - lam) = 1280 * ((B + 3 - lam) / b ^ 2) := by ring
    rw [hrhs] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hinv_b2 (by norm_num))
  have h2B_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := Real.one_le_rpow (by norm_num) hB_nn
  have hB1 : (1 : ℝ) ≤ (B + 1) * (2 : ℝ) ^ B := by nlinarith
  norm_num at hsum_bd ⊢
  linarith

/-- Dyadic corollary of Theorem 1''': for `G` classes of `2^g` variables each of cost `d 2^{-g}`
(`0 ≤ g < G`) with full caps `2^g`, any tensor product `A = ⊗_g A_g` of classwise linear maps
achieving plateau error at most `1/32` and weighted degree at most `B * d` satisfies
`G + 1 ≤ 2^27 (B + 1) 2^B` (so `B = Ω(log (2 + G))`). -/
theorem filterLower_dyadic {G : ℕ} {d B : ℝ} (hd : 0 < d)
    (A : ∀ g : Fin G, Finset (Fin (2 ^ g.val)) → MvPolynomial (Fin (2 ^ g.val)) ℝ)
    (hA : ∀ (c : (∀ g : Fin G, Finset (Fin (2 ^ g.val))) → ℝ),
      (∀ x : ∀ g : Fin G, Fin (2 ^ g.val) → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1) →
      (∀ S, c S ≠ 0 → ∑ g : Fin G, ((S g).card : ℝ) * (d * (2 : ℝ)⁻¹ ^ g.val) ≤ d) →
      wdeg (Sigma.uncurry (fun (g : Fin G) (_ : Fin (2 ^ g.val)) => d * (2 : ℝ)⁻¹ ^ g.val))
        (tensorApply A c) ≤ B * d ∧
      ∀ x : ∀ g : Fin G, Fin (2 ^ g.val) → ℝ, (∀ g i, IsPlateau (x g i)) →
        |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
          evalMulti c (fun g i => realSign (x g i))| ≤ 1 / 32) :
    (G : ℝ) + 1 ≤ (2 : ℝ) ^ (27 : ℕ) * (B + 1) * (2 : ℝ) ^ B := by
  have hmain := filterLower (G := G) (I := fun g : Fin G => Fin (2 ^ g.val)) hd
    (fun g _ => d * (2 : ℝ)⁻¹ ^ g.val)
    (fun g _ => ⟨by
      rw [pow_succ]
      have hpos : 0 < d * (2 : ℝ)⁻¹ ^ g.val := by positivity
      linarith, le_rfl⟩)
    (fun g => 2 ^ g.val)
    (fun g => ⟨by simp, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g.val)⟩)
    A
    (fun c hc_cube hc_wt _ => hA c hc_cube (fun S hS => by
      simpa [Finset.sum_const, nsmul_eq_mul] using hc_wt S hS))
  have hK : 1 + ∑ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * ((2 ^ g.val : ℕ) : ℝ) = (G : ℝ) + 1 := by
    have hterm : ∀ g : Fin G, (2 : ℝ)⁻¹ ^ g.val * ((2 ^ g.val : ℕ) : ℝ) = 1 := by
      intro g
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    simp_rw [hterm]
    simp [add_comm]
  linarith

#check filterLower
#print axioms filterLower
#check filterLower_dyadic
#print axioms filterLower_dyadic

end PartialComposition
