module

public import LookupSharp

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators

noncomputable section

variable {p : ℕ} {I : Type*}

/-- One step of the residue walk whose increment is a Bernoulli bit of mean `θ`. -/
def tiltStep (θ : ℝ) (f : ZMod p → ℝ) (s : ZMod p) : ℝ := (1 - θ) * f s + θ * f (s + 1)

/-- The full forward difference. -/
def tiltGradient (f : ZMod p → ℝ) (s : ZMod p) : ℝ := f (s + 1) - f s

def lookupBit (b : Bool) : ℝ := if b then 1 else 0

theorem lookupSign_eq_bit (b : Bool) : lookupSign b = 2 * lookupBit b - 1 := by
  cases b <;> norm_num [lookupSign, lookupBit]

theorem tiltStep_split (θ : ℝ) (f : ZMod p → ℝ) (s : ZMod p) (b : Bool) :
    f (s + if b then 1 else 0) = tiltStep θ f s + (lookupBit b - θ) * tiltGradient f s := by
  cases b <;> simp [tiltStep, lookupBit, tiltGradient] <;> ring

/-- Reveal the bits in list order, centring each at `θ`. -/
theorem tiltTelescope (θ : ℝ) (f : ZMod p → ℝ) (s : ZMod p) (z : I → Bool) (L : List I) :
    f (s + lookupSum z L) = (tiltStep θ)^[L.length] f s +
      ∑ j : Fin L.length, (lookupBit (z (L.get j)) - θ) *
        tiltGradient ((tiltStep θ)^[L.length - (j.val + 1)] f)
          (s + lookupSum z (L.take j.val)) := by
  induction L generalizing s with
  | nil => simp [lookupSum]
  | cons a L ih =>
    have h (K : List I) : s + lookupSum z (a :: K) =
        s + (if z a then 1 else 0) + lookupSum z K := by simp [lookupSum, add_assoc]
    rw [h, ih, tiltStep_split θ ((tiltStep θ)^[L.length] f) s (z a)]
    erw [Fin.sum_univ_succ (n := L.length)]
    simp [lookupSum, Function.iterate_succ_apply', add_assoc]

private theorem abs_comb4 {a b c d x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : |a * x + b * y + c * z + d * w| ≤ a * |x| + b * |y| + c * |z| + d * |w| := by
  have h1 := abs_add_le (a * x + b * y + c * z) (d * w)
  have h2 := abs_add_le (a * x + b * y) (c * z)
  have h3 := abs_add_le (a * x) (b * y)
  rw [abs_mul, abs_of_nonneg hd] at h1
  rw [abs_mul, abs_of_nonneg hc] at h2
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h3
  linarith

theorem tiltStep_osc_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ZMod p → ℝ) {A : ℝ}
    (h : ∀ x y, |f x - f y| ≤ A) (t : ℕ) (x y : ZMod p) :
    |(tiltStep θ)^[t] f x - (tiltStep θ)^[t] f y| ≤ A := by
  induction t generalizing x y with
  | zero => exact h x y
  | succ t ih =>
    rw [Function.iterate_succ_apply', tiltStep, tiltStep]
    have e : (1 - θ) * (tiltStep θ)^[t] f x + θ * (tiltStep θ)^[t] f (x + 1) -
        ((1 - θ) * (tiltStep θ)^[t] f y + θ * (tiltStep θ)^[t] f (y + 1)) =
        (1 - θ) * ((tiltStep θ)^[t] f x - (tiltStep θ)^[t] f y) +
          θ * ((tiltStep θ)^[t] f (x + 1) - (tiltStep θ)^[t] f (y + 1)) + 0 * 0 + 0 * 0 := by
      ring
    rw [e]
    refine (abs_comb4 (sub_nonneg.mpr h1) h0 le_rfl le_rfl).trans ?_
    have a1 := mul_le_mul_of_nonneg_left (ih x y) (sub_nonneg.mpr h1)
    have a2 := mul_le_mul_of_nonneg_left (ih (x + 1) (y + 1)) h0
    simp only [abs_zero, mul_zero, add_zero]
    linarith

/-- The independent coupling closes one unit of separation with probability
`θ (1 - θ)`; every other pairing costs at most the original oscillation. -/
private theorem tiltStep_near {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ZMod p → ℝ) {A : ℝ}
    (h : ∀ x y, |f x - f y| ≤ A) (n k : ℕ) (hk : k ≤ n) (x : ZMod p) :
    |(tiltStep θ)^[n] f x - (tiltStep θ)^[n] f (x + k)| ≤ (1 - (θ * (1 - θ)) ^ n) * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h 0 0)
  have hc0 : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hc1 : θ * (1 - θ) ≤ 1 := by nlinarith
  induction n generalizing k x with
  | zero => simp [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc0 hc1)) hA
    | succ k =>
      have hy : x + ((k + 1 : ℕ) : ZMod p) = x + 1 + k := by push_cast; abel
      rw [hy, Function.iterate_succ_apply', tiltStep, tiltStep]
      have d1 := ih k (Nat.le_of_succ_le_succ hk) (x + 1)
      have d2 := tiltStep_osc_le h0 h1 f h n x (x + 1 + k)
      have d3 := tiltStep_osc_le h0 h1 f h n (x + 1) (x + 1 + k + 1)
      have d4 := tiltStep_osc_le h0 h1 f h n x (x + 1 + k + 1)
      have e : (1 - θ) * (tiltStep θ)^[n] f x + θ * (tiltStep θ)^[n] f (x + 1) -
          ((1 - θ) * (tiltStep θ)^[n] f (x + 1 + k) +
            θ * (tiltStep θ)^[n] f (x + 1 + k + 1)) =
          θ * (1 - θ) * ((tiltStep θ)^[n] f (x + 1) - (tiltStep θ)^[n] f (x + 1 + k)) +
          (1 - θ) ^ 2 * ((tiltStep θ)^[n] f x - (tiltStep θ)^[n] f (x + 1 + k)) +
          θ ^ 2 * ((tiltStep θ)^[n] f (x + 1) - (tiltStep θ)^[n] f (x + 1 + k + 1)) +
          θ * (1 - θ) * ((tiltStep θ)^[n] f x - (tiltStep θ)^[n] f (x + 1 + k + 1)) := by
        ring
      rw [e]
      refine (abs_comb4 hc0 (sq_nonneg _) (sq_nonneg _) hc0).trans ?_
      have a1 := mul_le_mul_of_nonneg_left d1 hc0
      have a2 := mul_le_mul_of_nonneg_left d2 (sq_nonneg (1 - θ))
      have a3 := mul_le_mul_of_nonneg_left d3 (sq_nonneg θ)
      have a4 := mul_le_mul_of_nonneg_left d4 hc0
      have e2 : θ * (1 - θ) * ((1 - (θ * (1 - θ)) ^ n) * A) + (1 - θ) ^ 2 * A + θ ^ 2 * A +
          θ * (1 - θ) * A = (1 - (θ * (1 - θ)) ^ (n + 1)) * A := by ring
      linarith

variable [NeZero p]

theorem tiltStep_osc_decay {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ZMod p → ℝ) {A : ℝ}
    (h : ∀ x y, |f x - f y| ≤ A) (t : ℕ) (x y : ZMod p) :
    |(tiltStep θ)^[t] f x - (tiltStep θ)^[t] f y| ≤
      (1 - (θ * (1 - θ)) ^ p) ^ (t / p) * A := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  induction t using Nat.strong_induction_on generalizing x y with
  | ind t ih =>
    rcases lt_or_ge t p with ht | ht
    · simpa [Nat.div_eq_of_lt ht] using tiltStep_osc_le h0 h1 f h t x y
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h₁ := tiltStep_near h0 h1 ((tiltStep θ)^[m] f) (ih m (by omega)) p (y - x).val
      (ZMod.val_lt _).le x
    rw [ZMod.natCast_zmod_val, add_comm x (y - x), sub_add_cancel] at h₁
    rw [Function.iterate_add_apply, Nat.add_div_left m hp, pow_succ', mul_assoc]
    exact h₁

/-- Uniform contraction on tables of density between `1/4` and `3/4`. -/
def tiltDecay (p t : ℕ) : ℝ := (1 - (3 / 16 : ℝ) ^ p) ^ (t / p)

/-- Uniform bound for the sum of all gradient norms. -/
def tiltCap (p : ℕ) : ℝ := p * (16 / 3 : ℝ) ^ p

omit [NeZero p] in
theorem tiltBase_nonneg (p : ℕ) : 0 ≤ 1 - (3 / 16 : ℝ) ^ p :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

omit [NeZero p] in
theorem tiltBase_lt_one (p : ℕ) : 1 - (3 / 16 : ℝ) ^ p < 1 :=
  sub_lt_self _ (by positivity)

omit [NeZero p] in
theorem tiltDecay_nonneg (p t : ℕ) : 0 ≤ tiltDecay p t := pow_nonneg (tiltBase_nonneg p) _

omit [NeZero p] in
theorem tiltDecay_le_one (p t : ℕ) : tiltDecay p t ≤ 1 :=
  pow_le_one₀ (tiltBase_nonneg p) (tiltBase_lt_one p).le

omit [NeZero p] in
theorem tiltDecay_anti (p : ℕ) {t t' : ℕ} (h : t ≤ t') : tiltDecay p t' ≤ tiltDecay p t :=
  pow_le_pow_of_le_one (tiltBase_nonneg p) (tiltBase_lt_one p).le (Nat.div_le_div_right h)

omit [NeZero p] in
theorem tiltCap_nonneg (p : ℕ) : 0 ≤ tiltCap p := by unfold tiltCap; positivity

theorem tiltStep_good_decay {θ : ℝ} (h0 : 1 / 4 ≤ θ) (h1 : θ ≤ 3 / 4) (f : ZMod p → ℝ)
    {A : ℝ} (h : ∀ x y, |f x - f y| ≤ A) (t : ℕ) (x y : ZMod p) :
    |(tiltStep θ)^[t] f x - (tiltStep θ)^[t] f y| ≤ tiltDecay p t * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h 0 0)
  have hc : (3 / 16 : ℝ) ≤ θ * (1 - θ) := by nlinarith
  have hc1 : θ * (1 - θ) ≤ 1 := by nlinarith
  refine (tiltStep_osc_decay (by linarith) (by linarith) f h t x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ hA
  apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith) hc1))
  exact sub_le_sub_left (pow_le_pow_left₀ (by norm_num) hc p) 1

theorem tiltStep_mean (θ : ℝ) (f : ZMod p → ℝ) (t : ℕ) :
    (𝔼 x, (tiltStep θ)^[t] f x) = 𝔼 x, f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := Fintype.expect_equiv (Equiv.addRight (1 : ZMod p))
      (fun x => (tiltStep θ)^[t] f (x + 1)) ((tiltStep θ)^[t] f) (fun _ => rfl)
    simp only [Function.iterate_succ_apply', tiltStep, Finset.expect_add_distrib,
      ← Finset.mul_expect, h, ih]
    ring

/-- Convergence to the residue average for a function bounded by one. -/
theorem tiltStep_sub_mean_le {θ : ℝ} (h0 : 1 / 4 ≤ θ) (h1 : θ ≤ 3 / 4) (f : ZMod p → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (t : ℕ) (x : ZMod p) :
    |(tiltStep θ)^[t] f x - 𝔼 y, f y| ≤ tiltDecay p t * 2 := by
  have hosc : ∀ x y, |f x - f y| ≤ 2 := fun x y =>
    (abs_sub _ _).trans (by linarith [hf x, hf y])
  rw [← tiltStep_mean θ f t, ← Fintype.expect_const (ι := ZMod p) ((tiltStep θ)^[t] f x),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun y _ => tiltStep_good_decay h0 h1 f hosc t x y)

theorem tiltGradient_le {θ : ℝ} (h0 : 1 / 4 ≤ θ) (h1 : θ ≤ 3 / 4) (f : ZMod p → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (t : ℕ) (x : ZMod p) :
    |tiltGradient ((tiltStep θ)^[t] f) x| ≤ tiltDecay p t * 2 := by
  have hosc : ∀ x y, |f x - f y| ≤ 2 := fun x y =>
    (abs_sub _ _).trans (by linarith [hf x, hf y])
  exact tiltStep_good_decay h0 h1 f hosc t (x + 1) x

theorem tiltDecay_sum_le (p : ℕ) [NeZero p] (t : ℕ) :
    ∑ j ∈ Finset.range t, tiltDecay p j ≤ tiltCap p := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := tiltDecay p)
    (Finset.range_mono (Nat.le_add_left t p)) (fun j _ _ => tiltDecay_nonneg p j)
  have hbase : ∑ j ∈ Finset.range p, tiltDecay p j = p := by
    calc
      _ = ∑ _j ∈ Finset.range p, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
        simp [tiltDecay, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]
      _ = p := by simp
  have hshift (j : ℕ) : tiltDecay p (p + j) =
      (1 - (3 / 16 : ℝ) ^ p) * tiltDecay p j := by
    rw [tiltDecay, Nat.add_div_left j hp, pow_succ', tiltDecay]
  rw [Finset.sum_range_add, hbase] at h
  simp only [hshift, ← Finset.mul_sum] at h
  have hinv : (3 / 16 : ℝ) ^ p * (16 / 3 : ℝ) ^ p = 1 := by
    rw [← mul_pow]; norm_num
  have hS : (∑ j ∈ Finset.range t, tiltDecay p j) * (3 / 16 : ℝ) ^ p ≤ p := by linarith
  calc ∑ j ∈ Finset.range t, tiltDecay p j
      = (∑ j ∈ Finset.range t, tiltDecay p j) * (3 / 16 : ℝ) ^ p * (16 / 3 : ℝ) ^ p := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ p * (16 / 3 : ℝ) ^ p := mul_le_mul_of_nonneg_right hS (by positivity)

end

end PrimeLookup
