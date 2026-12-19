module
public import Waves
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real
open scoped Topology

private lemma cosine_series {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => 1 / (k : ℝ)^2 * cos (2 * π * k * x))
      (π^2 * (x^2 - x + 6⁻¹)) := by
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hB := bernoulliFun_two x
  unfold bernoulliFun at hB
  simp only [Nat.mul_one, hB] at hc
  have he : (-1 : ℝ)^(1+1) * (2*π)^2 / 2 / (↑(Nat.factorial 2) : ℝ) = π^2 := by
    norm_num [Nat.factorial]
    ring
  rw [he] at hc
  exact hc

/-- The degree-two Bernoulli Fourier series, subtracted from its value at zero.
The term at `k = 0` is zero, by the convention for division in `ℝ`. -/
private lemma quadratic_series {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => 4 / (π^2 * (k : ℝ)^2) * (1 - cos (freq k * y))) (2*y - y^2) := by
  have hy' : y / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs := (hasSum_zeta_two.sub (cosine_series hy')).mul_left (4 / π^2)
  have he : (4 / π^2) * (π^2 / 6 - π^2 * ((y/2)^2 - y/2 + 6⁻¹)) = 2*y - y^2 := by
    field_simp
    ring
  rw [he] at hs
  apply hs.congr_fun
  intro k
  rw [show 2 * π * k * (y / 2) = freq k * y by unfold freq; ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Each fixed-horizon expectation is a finite linear combination. -/
private lemma expect_series (p : Source) (n : ℕ) (f : Word → ℕ → ℝ) (g : Word → ℝ)
    (h : ∀ xs, HasSum (f xs) (g xs)) :
    HasSum (fun k => expect p n (fun xs => f xs k)) (expect p n g) := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [expect, mean]
    exact hasSum_sum fun x _ => (ih (fun xs => f (x :: xs)) (fun xs => g (x :: xs))
      (fun xs => h (x :: xs))).mul_left (mass p x)

private lemma potential_series (p : Source) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑' k : ℕ, 4 / (π^2 * (k : ℝ)^2) * (1 - mode p k h n)) =
      expect p n (fun xs => Buffer.potential h (Buffer.level p h 0 xs)) / h^2 := by
  have hs := expect_series p n
    (fun xs k => 4 / (π^2 * (k : ℝ)^2) * (1 - wave k h (Buffer.level p h 0 xs)))
    (fun xs => (h^2)⁻¹ * Buffer.potential h (Buffer.level p h 0 xs)) (by
      intro xs
      obtain ⟨hl, hu⟩ := Buffer.level_mem p (h := h) (c := 0) ⟨le_rfl, hh.le⟩ xs
      have hy : Buffer.level p h 0 xs / h ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hl hh.le, (div_le_one hh).mpr hu⟩
      have he : (h^2)⁻¹ * Buffer.potential h (Buffer.level p h 0 xs) =
          2 * (Buffer.level p h 0 xs / h) - (Buffer.level p h 0 xs / h)^2 := by
        unfold Buffer.potential
        field_simp
      rw [he]
      exact quadratic_series hy)
  have hsub (x : ℝ) : 1 - x = 1 + (-1) * x := by ring
  simp only [hsub, expect_mul, expect_add, expect_const] at hs
  simp only [hsub, mode]
  conv_rhs => rw [div_eq_inv_mul]
  exact hs.tsum_eq

private lemma mode_bound (p : Source) (k n : ℕ) (h : ℝ) :
    ‖4 / (π^2 * (k : ℝ)^2) * (1 - mode p k h n)‖ ≤ (8 / π^2) * (1 / (k : ℝ)^2) := by
  have hl : -1 ≤ mode p k h n := by
    rw [← expect_const p n (-1)]
    exact expect_mono p n fun _ => neg_one_le_cos _
  have hu : mode p k h n ≤ 1 := by
    rw [← expect_const p n 1]
    exact expect_mono p n fun _ => cos_le_one _
  have ha : 0 ≤ 4 / (π^2 * (k : ℝ)^2) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr hu))]
  calc
    _ ≤ 4 / (π^2 * (k : ℝ)^2) * 2 := mul_le_mul_of_nonneg_left (by linarith) ha
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- The uniform summable bound on the modes permits the horizon and the
Fourier sum to pass to the limit together. -/
theorem spectral_limit (p : Source) (b : ℕ → ℝ) {c : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hm : ∀ k : ℕ, Tendsto (fun n => mode p k (b n) n) atTop (𝓝 (heat p c k))) :
    Tendsto (fun n => expect p n (fun xs => Buffer.potential (b n) (Buffer.level p (b n) 0 xs)) /
      (b n)^2) atTop (𝓝 (spectral p c)) := by
  let f (n k : ℕ) := 4 / (π^2 * (k : ℝ)^2) * (1 - mode p k (b n) n)
  have hs : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (spectral p c)) := by
    apply tendsto_tsum_of_dominated_convergence (f := f)
      (hasSum_zeta_two.summable.mul_left (8 / π^2))
    · intro k
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hm k))
    · exact Eventually.of_forall fun n k => mode_bound p k n (b n)
  exact hs.congr' (hb.mono fun n hn => potential_series p n hn)

end
end CriticalMemory
