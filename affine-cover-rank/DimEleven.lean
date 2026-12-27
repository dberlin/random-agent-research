import DimTen

/-!
# Theorem 11: dimension of the span of the Walsh support of an arbitrary sign

`theorem_eleven`: for an arbitrary sign `f`, arbitrary `X, Y` with representation floor `δ > 0`,
`r` the rank of the table and `μ = f̂(0)`:
`dim span S ≤ 3 · 96^(1/3) · (r/δ²) · (1 - μ²)^(1/3)`.
-/

namespace AffineCoverRank.Dim
open Finset TwoShift
noncomputable section
variable {n : ℕ}

/-- Counting step: positive weights with `∑_{w ≤ u} w² ≤ C u³` for all `u > 0` and
`∑ w² ≤ E` number at most `2 C t + E / t²`, for every `t > 0`. -/
theorem count_two {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {C E : ℝ} (hC : 0 ≤ C) (I : Finset ι)
    (hpos : ∀ i ∈ I, 0 < w i)
    (hG : ∀ u, 0 < u → ∑ i ∈ I.filter (fun i => w i ≤ u), w i ^ 2 ≤ C * u ^ 3)
    (hE : ∑ i ∈ I, w i ^ 2 ≤ E) {t : ℝ} (ht : 0 < t) :
    (I.card : ℝ) ≤ 2 * C * t + E / t ^ 2 := by
  have h1 := layer_two w hC I hpos hG ht
  rw [sum_filter] at h1
  have t2 : 0 < t ^ 2 := by positivity
  have h2 : ∑ i ∈ I, w i ^ 2 / t ^ 2 ≤ E / t ^ 2 := by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right hE t2.le
  calc (I.card : ℝ) = ∑ _i ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, ((if w i ≤ t then 1 - w i ^ 2 / t ^ 2 else 0) + w i ^ 2 / t ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with hle
      · linarith
      · rw [zero_add, le_div_iff₀ t2, one_mul]
        exact pow_le_pow_left₀ ht.le (not_le.mp hle).le 2
    _ = ∑ i ∈ I, (if w i ≤ t then 1 - w i ^ 2 / t ^ 2 else 0) + ∑ i ∈ I, w i ^ 2 / t ^ 2 :=
      sum_add_distrib
    _ ≤ 2 * C * t + E / t ^ 2 := add_le_add h1 h2

/-- Parseval for a sign: the squared normalized coefficients sum to one. -/
lemma sum_coeff_sq {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ u, coeff f u ^ 2 = 1 := by
  have N : (0 : ℝ) < 2 ^ n := by positivity
  have e (x : Cube n) : f x ^ 2 = 1 := by rcases sign x with h | h <;> simp [h]
  have total : ∑ u, walsh f u ^ 2 = (2 ^ n : ℝ) ^ 2 := by
    rw [parseval_walsh]
    simp only [e, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one, sq]
  simp only [coeff, div_pow]
  rw [← sum_div, total, div_self (by positivity)]

/-- **Theorem 11.** -/
theorem theorem_eleven (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      3 * (96 : ℝ) ^ ((1 : ℝ) / 3) * (((tbl f X Y).rank : ℝ) / δ ^ 2) *
        (1 - (walsh f 0 / 2 ^ n) ^ 2) ^ ((1 : ℝ) / 3) := by
  obtain ⟨B, b, hBT, hcard, hdual, orth, -⟩ := greedy_dual f
  rw [← hcard]
  set A : ℝ := ((tbl f X Y).rank : ℝ) / δ ^ 2 with hAdef
  set E : ℝ := 1 - (walsh f 0 / 2 ^ n) ^ 2 with hE
  have hA : 1 ≤ A := one_le_price sign hδ floor
  let w : Cube n → ℝ := fun a => |coeff f a|
  have wpos : ∀ a ∈ B, 0 < w a := fun a ha => coeff_pos_of_mem (hBT ha)
  have wsq (a : Cube n) : w a ^ 2 = coeff f a ^ 2 := sq_abs _
  -- Parseval
  have zero_not : (0 : Cube n) ∉ B := by
    intro h0
    have := hdual 0 h0 0 h0
    rw [zero_dot] at this
    simp at this
  have pars : ∑ a ∈ B, w a ^ 2 ≤ E := by
    have h1 : ∑ a ∈ B, w a ^ 2 ≤ ∑ a ∈ univ.erase (0 : Cube n), w a ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => mem_erase.mpr
        ⟨fun e => zero_not (e ▸ ha), mem_univ _⟩) (fun _ _ _ => sq_nonneg _)
    have h2 : ∑ a ∈ univ.erase (0 : Cube n), w a ^ 2 = E := by
      have := sum_erase_add univ (fun a => w a ^ 2) (mem_univ (0 : Cube n))
      simp_rw [wsq] at this ⊢
      rw [sum_coeff_sq sign] at this
      rw [hE]
      change _ + (walsh f 0 / 2 ^ n) ^ 2 = 1 at this
      linarith
    exact h1.trans h2.le
  have E0 : 0 ≤ E := (sum_nonneg fun _ _ => sq_nonneg _).trans pars
  -- constants
  set κ : ℝ := (96 : ℝ) ^ ((1 : ℝ) / 3) with hκ
  have κ0 : 0 ≤ κ := Real.rpow_nonneg (by norm_num) _
  have κ3 : κ ^ 3 = 96 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set s : ℝ := Real.sqrt (κ * A) with hs
  have κpos : 0 < κ := by
    rcases κ0.eq_or_lt with e | e
    · rw [← e] at κ3; norm_num at κ3
    · exact e
  have s2 : s ^ 2 = κ * A := Real.sq_sqrt (by positivity)
  have spos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  -- light labels
  have light (u : ℝ) (hu : 0 < u) :
      ∑ a ∈ B.filter (fun a => w a ≤ u), w a ^ 2 ≤ s ^ 3 * u ^ 3 := by
    obtain ⟨l, a', b', hd, hsum, hen⟩ := light_family hδ floor hdual orth hu.le (X := X) (Y := Y)
    have h1 := light_squares sign hd hen
    rw [hsum (fun a => coeff f a ^ 2)] at h1
    simp_rw [wsq]
    have nn : 0 ≤ ∑ a ∈ B.filter (fun a => w a ≤ u), coeff f a ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (∑ a ∈ B.filter (fun a => w a ≤ u), coeff f a ^ 2) ^ 2 ≤ (s ^ 3 * u ^ 3) ^ 2 := by
      refine h1.trans (le_of_eq ?_)
      have : (s ^ 3 * u ^ 3) ^ 2 = (s ^ 2) ^ 3 * u ^ 6 := by ring
      have e : price f X Y δ = A := rfl
      have e3 : (κ * A) ^ 3 = κ ^ 3 * A ^ 3 := by ring
      rw [this, s2, e, e3, κ3]
      ring
    exact (pow_le_pow_iff_left₀ nn (by positivity) two_ne_zero).mp h2
  have RHS0 : 0 ≤ 3 * κ * A * E ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_nonneg E0 ((1 : ℝ) / 3)
    positivity
  rcases E0.eq_or_lt with hE0 | Epos
  · have : B = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
      have h1 : 0 < ∑ a ∈ B, w a ^ 2 := sum_pos (fun a ha => by have := wpos a ha; positivity)
        ⟨a, ha⟩
      linarith
    rw [this]
    simpa using RHS0
  set ε : ℝ := E ^ ((1 : ℝ) / 3) with hε
  have εpos : 0 < ε := Real.rpow_pos_of_pos Epos _
  have ε3 : ε ^ 3 = E := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul E0]
    norm_num
  have tpos : 0 < ε / s := by positivity
  have key := count_two w (by positivity : 0 ≤ s ^ 3) B wpos light pars tpos
  refine key.trans (le_of_eq ?_)
  rw [← ε3]
  have : 3 * κ * A * ε = 3 * s ^ 2 * ε := by rw [s2]; ring
  rw [this]
  field_simp
  ring

#check @theorem_eleven
#print axioms theorem_eleven
#print axioms fourth_moment
#print axioms light_squares

end
end AffineCoverRank.Dim
