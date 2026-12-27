import EntGenBasic

/-!
# Slice spectra and the two entropy facts (proof of Theorem 8, Step 4)

For a subspace `U` of the cube (in the paper `U = W^⊥`), the slice of `f` through `z` is
`slice f U z t = f (inc U t + z)`, a function on `Cube (dim U)` (the slice `z + U` in intrinsic
coordinates). Its frequencies are the classes `γ = tr (inc U) ξ`, i.e. the cosets of
`perp U` (`= W`).

* `walsh_slice`: the coefficient of the slice at `γ` is `± ∑_{ξ ∈ γ} f̂(ξ) χ_ξ(z)`.
* `slice_law_translate`, `slice_entropy_translate`: the slice spectrum `p_e` does not depend on the
  base point of the slice.
* `slice_law_avg`: the average of `p_e` over the slices is the class distribution `p_W`.
* `entropy_chain`: `H(p) ≤ H(p_W) + dim W` (classes of size `2^{dim W}`).
* `entropy_mixture`: `H(p_W) ≤ 𝔼_e H(p_e) + dim W`.
* `entropy_slices`: `H(p) ≤ 2 dim W + 𝔼_z H(p_{slice of z})`.
-/

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section

variable {n : ℕ}

/-- The slice of `f` through `z` in direction `U`, in intrinsic coordinates. -/
def slice (f : Cube n → ℝ) (U : Space n) (z : Cube n) (t : Cube (dim U)) : ℝ :=
  f (inc U t + z)

/-- The class distribution `p_W(γ) = ∑_{ξ ∈ γ} p(ξ)`. -/
def classLaw (f : Cube n → ℝ) (U : Space n) (γ : Cube (dim U)) : ℝ :=
  ∑ ξ ∈ univ.filter (fun ξ => tr (inc U) ξ = γ), spectralLaw f ξ

/-- The coefficient of `ξ` in the slice coefficient at `γ`. -/
def sliceCoef (f : Cube n → ℝ) (U : Space n) (γ : Cube (dim U)) (ξ : Cube n) : ℝ :=
  if tr (inc U) ξ = γ then walsh f ξ / 2 ^ n else 0

lemma walsh_slice (f : Cube n → ℝ) (U : Space n) (z : Cube n) (γ : Cube (dim U)) :
    walsh (slice f U z) γ = 2 ^ dim U * ∑ ξ, sliceCoef f U γ ξ * chi ξ z := by
  have e1 : ∀ t, slice f U z t = ∑ ξ, walsh f ξ / 2 ^ n * chi ξ z * chi (tr (inc U) ξ) t := by
    intro t
    have inv := walsh_inversion f (inc U t + z)
    unfold slice
    have h2 : ∀ ξ, walsh f ξ / 2 ^ n * chi ξ z * chi (tr (inc U) ξ) t =
        walsh f ξ * chi ξ (inc U t + z) / 2 ^ n := fun ξ => by
      rw [chi_add_right, chi_inc]; ring
    simp_rw [h2]
    rw [← sum_div, inv]
    field_simp
  unfold walsh
  simp_rw [e1, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  have h3 : ∀ t, walsh f ξ / 2 ^ n * chi ξ z * chi (tr (inc U) ξ) t * chi γ t =
      walsh f ξ / 2 ^ n * chi ξ z * chi (tr (inc U) ξ + γ) t := fun t => by
    rw [chi_add_left]; ring
  simp_rw [h3]
  rw [← mul_sum, sum_chi]
  simp only [cube_add_eq_zero]
  unfold sliceCoef
  split_ifs <;> ring

lemma slice_sign {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) (z : Cube n) :
    ∀ t, slice f U z t = 1 ∨ slice f U z t = -1 := fun _ => bit _

lemma slice_law {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) (z : Cube n)
    (γ : Cube (dim U)) :
    spectralLaw (slice f U z) γ = (∑ ξ, sliceCoef f U γ ξ * chi ξ z) ^ 2 := by
  rw [sign_law (slice_sign bit U z), walsh_slice]
  congr 1
  field_simp

lemma slice_shift (f : Cube n → ℝ) (U : Space n) (z : Cube n) (t0 : Cube (dim U)) :
    slice f U (z + inc U t0) = fun t => slice f U z (t + t0) := by
  funext t
  unfold slice
  rw [map_add]
  congr 1
  abel

lemma slice_law_translate (f : Cube n → ℝ) (U : Space n) (z : Cube n) (t0 : Cube (dim U)) :
    spectralLaw (slice f U (z + inc U t0)) = spectralLaw (slice f U z) := by
  rw [slice_shift, spectralLaw_translate]

lemma slice_entropy_translate (f : Cube n → ℝ) (U : Space n) (z : Cube n)
    (t0 : Cube (dim U)) :
    spectralEntropy (slice f U (z + inc U t0)) = spectralEntropy (slice f U z) := by
  rw [slice_shift, spectralEntropy_translate]

lemma classLaw_nonneg (f : Cube n → ℝ) (U : Space n) (γ : Cube (dim U)) : 0 ≤ classLaw f U γ :=
  sum_nonneg fun ξ _ => law_nonneg f ξ

/-- The average of the slice spectra is the class distribution. -/
lemma slice_law_avg {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n)
    (γ : Cube (dim U)) :
    ∑ z, spectralLaw (slice f U z) γ = 2 ^ n * classLaw f U γ := by
  simp_rw [slice_law bit]
  rw [parseval]
  congr 1
  unfold classLaw
  rw [sum_filter]
  refine sum_congr rfl fun ξ _ => ?_
  unfold sliceCoef
  split_ifs
  · rw [sign_law bit]
  · simp

lemma sum_cube_inc_le (U : Space n) (F : Cube n → ℝ) (hF : ∀ z, 0 ≤ F z) (z : Cube n) :
    ∑ t : Cube (dim U), F (z + inc U t) ≤ ∑ x, F x := by
  classical
  have inj : Function.Injective (fun t : Cube (dim U) => z + inc U t) :=
    fun a b h => inc_inj U (add_left_cancel h)
  rw [← sum_image (s := univ) (fun a _ b _ h => inj h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hF x)

lemma two_pow_split (U : Space n) : (2 : ℝ) ^ n = 2 ^ dim U * 2 ^ dim (perp U) := by
  rw [← pow_add, dim_perp U]

/-- A slice spectrum is at most `2^{dim W}` times the class distribution. -/
lemma slice_law_le {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) (z : Cube n)
    (γ : Cube (dim U)) :
    spectralLaw (slice f U z) γ ≤ 2 ^ dim (perp U) * classLaw f U γ := by
  have h : ∑ t : Cube (dim U), spectralLaw (slice f U (z + inc U t)) γ ≤
      ∑ x, spectralLaw (slice f U x) γ :=
    sum_cube_inc_le U (fun z' => spectralLaw (slice f U z') γ) (fun z' => law_nonneg _ _) z
  rw [sum_congr rfl fun t _ => by rw [slice_law_translate]] at h
  rw [sum_const, card_univ, nsmul_eq_mul, card_cube, slice_law_avg bit, two_pow_split U] at h
  have hp : (0 : ℝ) < 2 ^ dim U := by positivity
  nlinarith

lemma sum_tr (U : Space n) (G : Cube (dim U) → ℝ) :
    ∑ ξ, G (tr (inc U) ξ) = 2 ^ dim (perp U) * ∑ γ, G γ := by
  rw [← sum_fiberwise' univ (tr (inc U)) G, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_const, tr_fiber_card, nsmul_eq_mul]
  push_cast; ring

lemma classLaw_sum {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) :
    ∑ γ, classLaw f U γ = 1 := by
  unfold classLaw
  rw [sum_fiberwise univ (tr (inc U)) (spectralLaw f), sign_law_sum bit]

/-- **Chain rule.** `H(p) ≤ H(p_W) + dim W`. -/
theorem entropy_chain {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) :
    spectralEntropy f ≤ dim (perp U) + ∑ γ, classLaw f U γ * logb 2 (1 / classLaw f U γ) := by
  classical
  set k := dim (perp U)
  set p := spectralLaw f
  set pW := classLaw f U
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hle : ∀ ξ, p ξ ≤ pW (tr (inc U) ξ) := fun ξ =>
    single_le_sum (f := spectralLaw f) (fun ξ' _ => law_nonneg f ξ')
      (mem_filter.mpr ⟨mem_univ ξ, rfl⟩)
  let I := univ.filter fun ξ => 0 < p ξ
  have off : ∀ ξ ∉ I, p ξ = 0 := fun ξ hξ => by
    simp only [I, mem_filter, mem_univ, true_and, not_lt] at hξ
    exact le_antisymm hξ (law_nonneg f ξ)
  have toI : ∀ F : Cube n → ℝ, ∑ ξ ∈ I, p ξ * F ξ = ∑ ξ, p ξ * F ξ := fun F =>
    sum_subset (subset_univ I) (fun ξ _ hξ => by rw [off ξ hξ, zero_mul])
  let q : Cube n → ℝ := fun ξ => pW (tr (inc U) ξ) / 2 ^ k
  have hq : ∀ ξ ∈ I, 0 < q ξ := fun ξ hξ =>
    div_pos (lt_of_lt_of_le (mem_filter.mp hξ).2 (hle ξ)) hk
  have hp1 : ∑ ξ ∈ I, p ξ = 1 := by
    have := toI (fun _ => 1); simp only [mul_one] at this; rw [this]; exact sign_law_sum bit
  have hq1 : ∑ ξ ∈ I, q ξ ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun ξ _ _ => div_nonneg (classLaw_nonneg f U _) hk.le)).trans (le_of_eq ?_)
    rw [← sum_div, sum_tr U pW, classLaw_sum bit]
    field_simp
    rfl
  have g := gibbs I p q (fun ξ _ => law_nonneg f ξ) hq hp1 hq1
  have e : ∀ ξ ∈ I, p ξ * logb 2 (1 / q ξ) = p ξ * k + p ξ * logb 2 (1 / pW (tr (inc U) ξ)) := by
    intro ξ hξ
    have hpw : 0 < pW (tr (inc U) ξ) := lt_of_lt_of_le (mem_filter.mp hξ).2 (hle ξ)
    simp only [q]
    rw [one_div_div, logb_div hk.ne' hpw.ne', logb_pow, logb_self_eq_one (by norm_num),
      one_div, logb_inv]
    ring
  rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, hp1, one_mul,
    toI (fun ξ => logb 2 (1 / pW (tr (inc U) ξ))), toI (fun ξ => logb 2 (1 / p ξ))] at g
  have e2 : ∑ ξ, p ξ * logb 2 (1 / pW (tr (inc U) ξ)) = ∑ γ, pW γ * logb 2 (1 / pW γ) := by
    rw [← sum_fiberwise univ (tr (inc U)) (fun ξ => p ξ * logb 2 (1 / pW (tr (inc U) ξ)))]
    refine sum_congr rfl fun γ _ => ?_
    rw [sum_congr rfl fun ξ hξ => by rw [(mem_filter.mp hξ).2], ← sum_mul]
    rfl
  rw [e2] at g
  unfold spectralEntropy
  exact g

/-- **Mixture inequality.** `H(p_W) ≤ 𝔼_z H(p_{slice of z}) + dim W`. -/
theorem entropy_mixture {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) :
    ∑ γ, classLaw f U γ * logb 2 (1 / classLaw f U γ) ≤
      dim (perp U) + (∑ z, spectralEntropy (slice f U z)) / 2 ^ n := by
  set k := dim (perp U)
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have pt : ∀ z γ, spectralLaw (slice f U z) γ * logb 2 (1 / classLaw f U γ) ≤
      spectralLaw (slice f U z) γ * (k + logb 2 (1 / spectralLaw (slice f U z) γ)) := by
    intro z γ
    rcases (law_nonneg (slice f U z) γ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      have hle := slice_law_le bit U z γ
      have hpw : 0 < classLaw f U γ := by
        by_contra hc
        have : classLaw f U γ = 0 := le_antisymm (not_lt.mp hc) (classLaw_nonneg f U γ)
        rw [this, mul_zero] at hle
        linarith
      have : logb 2 (1 / classLaw f U γ) ≤ logb 2 (2 ^ k / spectralLaw (slice f U z) γ) := by
        apply logb_le_logb_of_le (by norm_num) (by positivity)
        rw [div_le_div_iff₀ hpw hpos]; linarith
      refine this.trans (le_of_eq ?_)
      rw [logb_div hk.ne' hpos.ne', logb_pow, logb_self_eq_one (by norm_num), one_div,
        logb_inv]
      ring
  have h1 : ∀ γ, classLaw f U γ * logb 2 (1 / classLaw f U γ) ≤
      (∑ z, spectralLaw (slice f U z) γ * (k + logb 2 (1 / spectralLaw (slice f U z) γ))) /
        2 ^ n := by
    intro γ
    rw [le_div_iff₀ hn]
    have e : classLaw f U γ * logb 2 (1 / classLaw f U γ) * 2 ^ n =
        ∑ z, spectralLaw (slice f U z) γ * logb 2 (1 / classLaw f U γ) := by
      rw [← sum_mul, slice_law_avg bit]; ring
    rw [e]
    exact sum_le_sum fun z _ => pt z γ
  refine (sum_le_sum fun γ _ => h1 γ).trans (le_of_eq ?_)
  rw [← sum_div, sum_comm]
  have e2 : ∀ z, ∑ γ, spectralLaw (slice f U z) γ *
      (k + logb 2 (1 / spectralLaw (slice f U z) γ)) = k + spectralEntropy (slice f U z) := by
    intro z
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, sign_law_sum (slice_sign bit U z), one_mul]
    rfl
  simp_rw [e2]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube, add_div]
  field_simp

/-- **The two entropy facts combined.** `H(p) ≤ 2 dim W + 𝔼_z H(p_{slice of z})`. -/
theorem entropy_slices {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) (U : Space n) :
    spectralEntropy f ≤ 2 * dim (perp U) + (∑ z, spectralEntropy (slice f U z)) / 2 ^ n := by
  have h1 := entropy_chain bit U
  have h2 := entropy_mixture bit U
  linarith

end
end AffineCoverRank.Flats
