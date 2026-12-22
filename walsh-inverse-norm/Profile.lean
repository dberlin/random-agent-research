import Walsh

/-!
# Finite cores of the critical profile

* `level_recursion` (abstract form): if `U₀ ≤ 0` and `U_{k+1} ≤ c + r (U_k + b_{k+1})` with
  `r ≥ 0`, then `U_K ≤ c ∑_{j<K} r^j + ∑_{k<K} r^(K-k) b_{k+1}`.
* `crossing_count` (abstract form): for `w ≥ 2` the number of integers `1 ≤ k ≤ K` with
  `z_i ≤ k w` and `(k - 1) w < z_j` is at most `3 · 2^((w + z_j - z_i)/2)`.
* `crossing_sum` (abstract form): summed over weighted edges,
  `∑_k b_k ≤ 3 · 2^(w/2) ∑_{i,j} μ_{ij} 2^((z_j - z_i)/2)`.
* `crossing_count_one`, `crossing_sum_one`: the same with the constant `3` replaced by `1`
  (from `⌈y/w⌉ ≤ 2^(y/2)` for `y > 0`, `w ≥ 2`).
* `half_level_final`: the closing algebra of the all-`n` bound at the floor one half.
* `pairing_identity`: `1/g = a⁻¹ ∑_{j<k} (-r)^j H^j + (-r)^k H^k / g` for `g = a (1 + r H)`.
-/

namespace WalshInverseNorm

open Finset

/-- **The level recursion** (abstract form). -/
theorem level_recursion (U b : ℕ → ℝ) (r c : ℝ) (hr : 0 ≤ r) (hU0 : U 0 ≤ 0)
    (hstep : ∀ k, U (k + 1) ≤ c + r * (U k + b (k + 1))) (K : ℕ) :
    U K ≤ c * ∑ j ∈ range K, r ^ j + ∑ k ∈ range K, r ^ (K - k) * b (k + 1) := by
  induction K with
  | zero => simpa using hU0
  | succ K ih =>
    have h := hstep K
    have h2 : r * U K ≤
        r * (c * ∑ j ∈ range K, r ^ j + ∑ k ∈ range K, r ^ (K - k) * b (k + 1)) :=
      mul_le_mul_of_nonneg_left ih hr
    have e1 : c * ∑ j ∈ range (K + 1), r ^ j = c + r * (c * ∑ j ∈ range K, r ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have e2 : ∑ k ∈ range (K + 1), r ^ (K + 1 - k) * b (k + 1) =
        r * ∑ k ∈ range K, r ^ (K - k) * b (k + 1) + r * b (K + 1) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' : k < K := Finset.mem_range.mp hk
        rw [show K + 1 - k = (K - k) + 1 by omega, pow_succ]; ring
      · rw [show K + 1 - K = 1 by omega, pow_one]
    rw [e1, e2]; nlinarith

lemma lin_le_pow (y : ℝ) (hy : 0 ≤ y) : 1 + y / 2 ≤ 3 * (2:ℝ) ^ (y / 2) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 := Real.add_one_le_exp (Real.log 2 * (y / 2))
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- **Crossings of one edge** (abstract form). -/
theorem crossing_count (zi zj w : ℝ) (hw : 2 ≤ w) (K : ℕ) :
    (((Finset.Icc 1 K).filter (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj)).card : ℝ) ≤
      3 * (2:ℝ) ^ ((w + zj - zi) / 2) := by
  have hw0 : 0 < w := by linarith
  set α := zi / w with hα
  set β := 1 + zj / w with hβ
  have hsub : (Finset.Icc 1 K).filter (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj) ⊆
      Finset.Ico ⌈α⌉₊ ⌈β⌉₊ := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨_, h1, h2⟩ := hk
    rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · rw [hα, div_le_iff₀ hw0]; linarith
    · have : ((k:ℝ) - 1) < zj / w := by rw [lt_div_iff₀ hw0]; linarith
      rw [hβ]; linarith
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hrhs : 0 ≤ 3 * (2:ℝ) ^ ((w + zj - zi) / 2) := by positivity
  by_cases hle : ⌈β⌉₊ ≤ ⌈α⌉₊
  · rw [Nat.sub_eq_zero_of_le hle, Nat.le_zero] at hcard
    rw [hcard]; simpa using hrhs
  · have hlt : ⌈α⌉₊ < ⌈β⌉₊ := not_le.mp hle
    have hβpos : 0 < β := Nat.ceil_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have h1 : (⌈β⌉₊ : ℝ) < β + 1 := Nat.ceil_lt_add_one hβpos.le
    have h2 : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have hcast : ((⌈β⌉₊ - ⌈α⌉₊ : ℕ) : ℝ) = (⌈β⌉₊ : ℝ) - ⌈α⌉₊ := by
      rw [Nat.cast_sub hlt.le]
    have hone : (1:ℝ) ≤ (⌈β⌉₊ : ℝ) - ⌈α⌉₊ := by
      rw [← hcast]; exact_mod_cast Nat.sub_pos_of_lt hlt
    set y := w + zj - zi with hy
    have hdiff : β + 1 - α = 1 + y / w := by
      rw [hα, hβ, hy]; field_simp; ring
    have hypos : 0 < y := by
      have : 0 < y / w := by linarith
      exact (div_pos_iff_of_pos_right hw0).mp this
    have hc : (((Finset.Icc 1 K).filter
        (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj)).card : ℝ) ≤ 1 + y / w := by
      have : (((Finset.Icc 1 K).filter
          (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj)).card : ℝ) ≤
          ((⌈β⌉₊ - ⌈α⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [hcast] at this; linarith
    have hyw : y / w ≤ y / 2 := div_le_div_of_nonneg_left hypos.le (by norm_num) hw
    have := lin_le_pow y hypos.le
    linarith

/-- **The sum of crossing errors** (abstract form). -/
theorem crossing_sum {ι : Type*} [Fintype ι] (μ : ι → ι → ℝ) (hμ : ∀ i j, 0 ≤ μ i j)
    (Z : ι → ℝ) (w : ℝ) (hw : 2 ≤ w) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ∑ i, ∑ j,
        (if Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j then μ i j else 0) ≤
      3 * (2:ℝ) ^ (w / 2) * ∑ i, ∑ j, μ i j * (2:ℝ) ^ ((Z j - Z i) / 2) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 K)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have e : ∑ k ∈ Finset.Icc 1 K,
      (if Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j then μ i j else 0) =
      μ i j * (((Finset.Icc 1 K).filter
        (fun k : ℕ => Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j)).card : ℝ) := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  rw [e]
  have hc := crossing_count (Z i) (Z j) w hw K
  have hsplit : (2:ℝ) ^ ((w + Z j - Z i) / 2) = (2:ℝ) ^ (w / 2) * (2:ℝ) ^ ((Z j - Z i) / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hsplit] at hc
  calc μ i j * (((Finset.Icc 1 K).filter
        (fun k : ℕ => Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j)).card : ℝ)
      ≤ μ i j * (3 * ((2:ℝ) ^ (w / 2) * (2:ℝ) ^ ((Z j - Z i) / 2))) :=
        mul_le_mul_of_nonneg_left hc (hμ i j)
    _ = 3 * (2:ℝ) ^ (w / 2) * (μ i j * (2:ℝ) ^ ((Z j - Z i) / 2)) := by ring

lemma lin_le_pow_one (y : ℝ) (hy : 2 ≤ y) : 1 + y / 2 ≤ (2:ℝ) ^ (y / 2) := by
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := y / 2) (by linarith)
  norm_num at h ⊢
  linarith

/-- **Crossings of one edge, constant one** (abstract form): for `w ≥ 2` the number of integers
`1 ≤ k ≤ K` with `z_i ≤ k w` and `(k - 1) w < z_j` is at most `2^((w + z_j - z_i)/2)`. -/
theorem crossing_count_one (zi zj w : ℝ) (hw : 2 ≤ w) (K : ℕ) :
    (((Finset.Icc 1 K).filter (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj)).card : ℝ) ≤
      (2:ℝ) ^ ((w + zj - zi) / 2) := by
  have hw0 : 0 < w := by linarith
  set α := zi / w with hα
  set β := 1 + zj / w with hβ
  have hsub : (Finset.Icc 1 K).filter (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj) ⊆
      Finset.Ico ⌈α⌉₊ ⌈β⌉₊ := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨_, h1, h2⟩ := hk
    rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · rw [hα, div_le_iff₀ hw0]; linarith
    · have : ((k:ℝ) - 1) < zj / w := by rw [lt_div_iff₀ hw0]; linarith
      rw [hβ]; linarith
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hrhs : 0 ≤ (2:ℝ) ^ ((w + zj - zi) / 2) := by positivity
  by_cases hle : ⌈β⌉₊ ≤ ⌈α⌉₊
  · rw [Nat.sub_eq_zero_of_le hle, Nat.le_zero] at hcard
    rw [hcard]; simpa using hrhs
  · have hlt : ⌈α⌉₊ < ⌈β⌉₊ := not_le.mp hle
    have hβpos : 0 < β := Nat.ceil_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have h1 : (⌈β⌉₊ : ℝ) < β + 1 := Nat.ceil_lt_add_one hβpos.le
    have h2 : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have hcast : ((⌈β⌉₊ - ⌈α⌉₊ : ℕ) : ℝ) = (⌈β⌉₊ : ℝ) - ⌈α⌉₊ := by
      rw [Nat.cast_sub hlt.le]
    set y := w + zj - zi with hy
    have hdiff : β + 1 - α = 1 + y / w := by
      rw [hα, hβ, hy]; field_simp; ring
    have hypos : 0 < y := by
      have hone : (1:ℝ) ≤ (⌈β⌉₊ : ℝ) - ⌈α⌉₊ := by
        rw [← hcast]; exact_mod_cast Nat.sub_pos_of_lt hlt
      have : 0 < y / w := by linarith
      exact (div_pos_iff_of_pos_right hw0).mp this
    set N := ⌈β⌉₊ - ⌈α⌉₊ with hN
    have hNlt : (N : ℝ) < 1 + y / w := by rw [hN, hcast]; linarith
    have hc : (((Finset.Icc 1 K).filter
        (fun k : ℕ => zi ≤ k * w ∧ ((k:ℝ) - 1) * w < zj)).card : ℝ) ≤ N := by
      exact_mod_cast hcard
    refine hc.trans ?_
    by_cases hyw : y ≤ w
    · -- then `N < 2`, so `N ≤ 1 ≤ 2^(y/2)`
      have hN2 : (N : ℝ) < 2 := by
        have : y / w ≤ 1 := (div_le_one hw0).mpr hyw
        linarith
      have hN1 : N ≤ 1 := by
        have : N < 2 := by exact_mod_cast hN2
        omega
      have : (1:ℝ) ≤ (2:ℝ) ^ (y / 2) := Real.one_le_rpow (by norm_num) (by linarith)
      calc (N : ℝ) ≤ 1 := by exact_mod_cast hN1
        _ ≤ _ := this
    · have hy2 : 2 ≤ y := by linarith
      have hyw' : y / w ≤ y / 2 := div_le_div_of_nonneg_left hypos.le (by norm_num) hw
      have := lin_le_pow_one y hy2
      linarith

/-- **The sum of crossing errors, constant one** (abstract form). -/
theorem crossing_sum_one {ι : Type*} [Fintype ι] (μ : ι → ι → ℝ) (hμ : ∀ i j, 0 ≤ μ i j)
    (Z : ι → ℝ) (w : ℝ) (hw : 2 ≤ w) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ∑ i, ∑ j,
        (if Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j then μ i j else 0) ≤
      (2:ℝ) ^ (w / 2) * ∑ i, ∑ j, μ i j * (2:ℝ) ^ ((Z j - Z i) / 2) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 K)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have e : ∑ k ∈ Finset.Icc 1 K,
      (if Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j then μ i j else 0) =
      μ i j * (((Finset.Icc 1 K).filter
        (fun k : ℕ => Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j)).card : ℝ) := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  rw [e]
  have hc := crossing_count_one (Z i) (Z j) w hw K
  have hsplit : (2:ℝ) ^ ((w + Z j - Z i) / 2) = (2:ℝ) ^ (w / 2) * (2:ℝ) ^ ((Z j - Z i) / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hsplit] at hc
  calc μ i j * (((Finset.Icc 1 K).filter
        (fun k : ℕ => Z i ≤ k * w ∧ ((k:ℝ) - 1) * w < Z j)).card : ℝ)
      ≤ μ i j * ((2:ℝ) ^ (w / 2) * (2:ℝ) ^ ((Z j - Z i) / 2)) :=
        mul_le_mul_of_nonneg_left hc (hμ i j)
    _ = (2:ℝ) ^ (w / 2) * (μ i j * (2:ℝ) ^ ((Z j - Z i) / 2)) := by ring

/-- **The final step of the all-`n` bound at the floor one half** (abstract form): if `L > 0`,
`U_0 ≤ 0`, `U_{k+1} ≤ 2/L + U_k + b_{k+1}`, `∑_{k<K} b_{k+1} ≤ 2^(1 + w/2)/L` and
`U_K ≥ 1 - ε` with `ε < 1`, then `L ≤ (2K + 2^(1 + w/2)) / (1 - ε)`. -/
theorem half_level_final (U b : ℕ → ℝ) (L w ε : ℝ) (K : ℕ) (hL : 0 < L) (hU0 : U 0 ≤ 0)
    (hstep : ∀ k, U (k + 1) ≤ 2 / L + 1 * (U k + b (k + 1)))
    (hb : ∑ k ∈ range K, b (k + 1) ≤ (2:ℝ) ^ (1 + w / 2) / L)
    (hε : ε < 1) (hUK : 1 - ε ≤ U K) :
    L ≤ (2 * K + (2:ℝ) ^ (1 + w / 2)) / (1 - ε) := by
  have h := level_recursion U b 1 (2 / L) zero_le_one hU0 hstep K
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at h
  have h1 : U K ≤ (2 * K + (2:ℝ) ^ (1 + w / 2)) / L := by
    rw [add_div]
    calc U K ≤ 2 / L * K + ∑ k ∈ range K, b (k + 1) := h
      _ ≤ 2 / L * K + (2:ℝ) ^ (1 + w / 2) / L := by linarith
      _ = 2 * K / L + (2:ℝ) ^ (1 + w / 2) / L := by ring
  have hpos : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ hpos]
  have h2 : 1 - ε ≤ (2 * K + (2:ℝ) ^ (1 + w / 2)) / L := hUK.trans h1
  rw [le_div_iff₀ hL] at h2
  linarith

/-- **The finite pairing identity** (pointwise). -/
theorem pairing_identity (a r h : ℝ) (hg : a * (1 + r * h) ≠ 0) (k : ℕ) :
    1 / (a * (1 + r * h)) =
      1 / a * ∑ j ∈ range k, (-r) ^ j * h ^ j + (-r) ^ k * h ^ k / (a * (1 + r * h)) := by
  have h1 : 1 + r * h ≠ 0 := right_ne_zero_of_mul hg
  have e : ∑ j ∈ range k, (-r) ^ j * h ^ j = ∑ j ∈ range k, (-r * h) ^ j :=
    Finset.sum_congr rfl (fun j _ => (mul_pow _ _ _).symm)
  have g := geom_sum_mul (-r * h) k
  rw [e, ← mul_pow]
  have key : (∑ j ∈ range k, (-r * h) ^ j) * (1 + r * h) = 1 - (-r * h) ^ k := by
    linear_combination -g
  calc 1 / (a * (1 + r * h))
      = ((∑ j ∈ range k, (-r * h) ^ j) * (1 + r * h) + (-r * h) ^ k) / (a * (1 + r * h)) := by
        rw [key]; ring
    _ = _ := by rw [add_div, mul_div_mul_right _ _ h1]; ring

/-- **The finite pairing identity** for functions on the cube: if `g = a (1 + r H)` has no zeros,
then `1/g = a⁻¹ ∑_{j<k} (-r)^j H^j + (-r)^k H^k / g`. -/
theorem pairing_identity_fun {d : ℕ} (g H : Cube d → ℝ) (a r : ℝ)
    (hg : ∀ x, g x = a * (1 + r * H x)) (hg0 : ∀ x, g x ≠ 0) (k : ℕ) :
    (fun x => 1 / g x) =
      fun x => 1 / a * ∑ j ∈ range k, (-r) ^ j * H x ^ j + (-r) ^ k * H x ^ k / g x := by
  funext x
  have h0 := hg0 x
  rw [hg x] at h0 ⊢
  exact pairing_identity a r (H x) h0 k

end WalshInverseNorm
