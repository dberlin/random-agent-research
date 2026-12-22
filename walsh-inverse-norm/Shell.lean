import Dual

/-!
# Below one half: the shell functional

* `shell_ratio`: the recurrence `(1 - x_j) u_{j+1} = (a/(1-a) + x_j (1 - 1/B)) u_j - (x_j/B) u_{j-1}`
  with `u_{-1} = 0`, `u_0 = 1`, `0 ≤ x_j ≤ η/8`, `η ≤ 1/128` and `1 - 4η ≤ a/(1-a) ≤ 1 - 3η` keeps
  `1/2 ≤ u_{j+1}/u_j ≤ 1 - η`; hence `0 < u_j ≤ (1-η)^j`. (The sequence is stored shifted:
  `U (j+1) = u_j`, `U 0 = u_{-1} = 0`.)
* `lenW`: weights depending only on the length of a description.
* `core_shell_tag`, `core_shell_none`, `shell_tags`: under the stack condition `StackRank At (2t+2)`,
  for length-only weights vanishing from length `t` on, the sum over one tag and all symbols of
  the functional is computed from the length of the frequency.
* `shell_functional`: if `g = α₀ + β₀ ∑_i h(A_i ·)` where `ĥ(0) = 0` and `ĥ(v) = κ` for `v ≠ 0`,
  and the resulting one-step expressions are bounded by `K₀`, then `|F(P g)| ≤ K₀ A(P)`;
  `shell_lower`: then `1 ≤ K₀ A(1/g)`.
* `shell_taper`: with tapered weights `(-1)^j u_j w_j`, `w_j = min(1, 2(t-j)/t)`, the one-step
  expressions are bounded by `(1 - a)(2/t)(1-η)^(⌊t/2⌋ - 1)`.
* `window_lower_core`: the combination, conditionally on the stack condition.
-/

namespace WalshInverseNorm

open Finset

/-- **The shell recurrence keeps its ratios in `[1/2, 1 - η]`.** -/
theorem shell_ratio (U x : ℕ → ℝ) (η ρa Bn : ℝ) (t : ℕ) (hη0 : 0 < η) (hη : η ≤ 1 / 128)
    (hρ1 : 1 - 4 * η ≤ ρa) (hρ2 : ρa ≤ 1 - 3 * η) (hB : 1 ≤ Bn)
    (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ j, x j ≤ η / 8) (hU0 : U 0 = 0) (hU1 : U 1 = 1)
    (hrec : ∀ j, j < t →
      (1 - x j) * U (j + 2) = (ρa + x j * (1 - 1 / Bn)) * U (j + 1) - x j / Bn * U j) :
    ∀ j, j ≤ t → 0 ≤ U j ∧ U j ≤ 2 * U (j + 1) ∧ 0 < U (j + 1) ∧ U (j + 1) ≤ (1 - η) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [hU0, hU1]
  | succ j ih =>
    intro hj
    obtain ⟨hUj, hUj2, hA, hApow⟩ := ih (by omega)
    have hjt : j < t := by omega
    have hr := hrec j hjt
    set A := U (j + 1) with hAdef
    have hxj := hx j
    have hxj0 := hx0 j
    have hBpos : 0 < Bn := by linarith
    have hBinv : 1 / Bn ≤ 1 := by rw [div_le_one hBpos]; exact hB
    have hBinv0 : 0 ≤ 1 / Bn := by positivity
    have hxB : x j / Bn ≤ x j := by
      rw [div_le_iff₀ hBpos]; nlinarith
    have hxB0 : 0 ≤ x j / Bn := by positivity
    have t1 : x j / Bn * U j ≤ x j * (2 * A) := mul_le_mul hxB hUj2 hUj (by linarith)
    have t2 : 0 ≤ x j * (1 - 1 / Bn) * A := by
      have : 0 ≤ 1 - 1 / Bn := by linarith
      positivity
    have t3 : (1 - 4 * η) * A ≤ ρa * A := mul_le_mul_of_nonneg_right hρ1 hA.le
    have t4 : ρa * A ≤ (1 - 3 * η) * A := mul_le_mul_of_nonneg_right hρ2 hA.le
    have t5 : 0 ≤ x j / Bn * U j := mul_nonneg hxB0 hUj
    have t6 : x j * (1 - 1 / Bn) * A ≤ x j * A := by
      have : x j * (1 - 1 / Bn) ≤ x j := by nlinarith
      exact mul_le_mul_of_nonneg_right this hA.le
    have h1x : 0 < 1 - x j := by linarith
    have hlow : (1 - x j) * (A / 2) ≤ (1 - x j) * U (j + 2) := by
      rw [hr]
      have : 0 ≤ (1 / 2 - 4 * η - 3 / 2 * x j) * A :=
        mul_nonneg (by linarith) hA.le
      nlinarith
    have hup : (1 - x j) * U (j + 2) ≤ (1 - x j) * ((1 - η) * A) := by
      rw [hr]
      have : 0 ≤ (2 * η - 2 * x j + η * x j) * A := mul_nonneg (by nlinarith) hA.le
      nlinarith
    have hl := le_of_mul_le_mul_left hlow h1x
    have hu := le_of_mul_le_mul_left hup h1x
    refine ⟨hA.le, by linarith, by linarith, ?_⟩
    calc U (j + 2) ≤ (1 - η) * A := hu
      _ ≤ (1 - η) * (1 - η) ^ j := mul_le_mul_of_nonneg_left hApow (by linarith)
      _ = (1 - η) ^ (j + 1) := by ring

section Shell

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b d : ℕ} {At : ι → Cube b →+ Cube d} {t : ℕ}

/-- Weights depending only on the length. -/
noncomputable def lenW (φ : ℕ → ℝ) (c : ι → Cube b) : ℝ := φ (dlen c)

lemma descF_len (hS : StackRank At (2 * t + 2)) (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0)
    (c : ι → Cube b) (hc : dlen c ≤ t + 1) : descF At t (lenW φ) (dval At c) = φ (dlen c) := by
  rcases Nat.lt_or_ge (dlen c) (t + 1) with h | h
  · exact descF_of_short hS _ c (by omega)
  · rw [descF_of_rim hS _ c (by omega), hφ _ (by omega)]

/-- **One tag, all symbols**, for a frequency with a short description. -/
theorem core_shell_tag (hS : StackRank At (2 * t + 2)) (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0)
    (c : ι → Cube b) (hc : dlen c ≤ t) (i : ι) :
    ∑ v, descF At t (lenW φ) (dval At c + At i v) =
      φ (dlen (Function.update c i 0)) +
        ((2:ℝ) ^ b - 1) * φ (dlen (Function.update c i 0) + 1) := by
  have hval : ∀ w, dval At (Function.update c i w) = dval At c + At i (c i + w) := by
    intro w; rw [dval_update, map_add]; abel
  have hj : dlen (Function.update c i 0) ≤ t := (dlen_update_zero_le c i).trans hc
  have e1 : ∑ v, descF At t (lenW φ) (dval At c + At i v) =
      ∑ w, descF At t (lenW φ) (dval At (Function.update c i w)) := by
    refine Fintype.sum_equiv (Equiv.addLeft (c i)) _ _ (fun v => ?_)
    simp only [Equiv.coe_addLeft]
    rw [hval, ← add_assoc, add_self_cube, zero_add]
  have e2 : ∀ w, descF At t (lenW φ) (dval At (Function.update c i w)) =
      φ (dlen (Function.update c i 0) + if w = 0 then 0 else 1) := by
    intro w
    rw [← dlen_update c i w]
    apply descF_len hS φ hφ
    have := dlen_update c i w; split_ifs at this <;> omega
  rw [e1]
  simp_rw [e2]
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [ite_true, add_zero]
  have e3 : ∀ w ∈ ({0}ᶜ : Finset (Cube b)),
      φ (dlen (Function.update c i 0) + if w = 0 then 0 else 1) =
        φ (dlen (Function.update c i 0) + 1) := by
    intro w hw
    rw [ite_eq_right (by simpa using hw)]
  rw [Finset.sum_congr rfl e3, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    nsmul_eq_mul]
  have hc2 : ((Fintype.card (Cube b) - 1 : ℕ) : ℝ) = (2:ℝ) ^ b - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, card_cube, Nat.cast_one]
  rw [hc2]

/-- **Frequencies without a short description** see only zero values one step away. -/
theorem core_shell_none (hS : StackRank At (2 * t + 2)) (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0)
    (ξ : Cube d) (h : ¬ ∃ c, dlen c ≤ t ∧ dval At c = ξ) (i : ι) (v : Cube b) :
    descF At t (lenW φ) (ξ + At i v) = 0 := by
  by_cases hex : ∃ c, dlen c ≤ t ∧ dval At c = ξ + At i v
  · obtain ⟨c, hc, hcv⟩ := hex
    have hlen : t ≤ dlen c := by
      by_contra hlt
      apply h
      refine ⟨Function.update c i (c i + v), ?_, ?_⟩
      · have h1 := dlen_update c i (c i + v)
        have h2 := dlen_update_zero_le c i
        split_ifs at h1 <;> omega
      · rw [dval_update, hcv, map_add]
        generalize At i v = p
        generalize At i (c i) = q
        calc ξ + p + q + (q + p) = ξ + (p + p) + (q + q) := by abel
          _ = ξ := by rw [add_self_cube, add_self_cube, add_zero, add_zero]
    rw [← hcv, descF_of_short hS _ c hc]
    simp [lenW, hφ _ hlen]
  · exact descF_of_none _ _ hex

/-- **All tags and all symbols.** -/
theorem shell_tags (hS : StackRank At (2 * t + 2)) (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0)
    (c : ι → Cube b) (hc : dlen c ≤ t) :
    ∑ i, ∑ v, descF At t (lenW φ) (dval At c + At i v) =
      ((Fintype.card ι : ℝ) - dlen c) * (φ (dlen c) + ((2:ℝ) ^ b - 1) * φ (dlen c + 1)) +
        (dlen c : ℝ) * (φ (dlen c - 1) + ((2:ℝ) ^ b - 1) * φ (dlen c)) := by
  simp_rw [core_shell_tag hS φ hφ c hc]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => c i = 0)]
  have e1 : ∀ i ∈ Finset.univ.filter (fun i => c i = 0),
      φ (dlen (Function.update c i 0)) + ((2:ℝ) ^ b - 1) * φ (dlen (Function.update c i 0) + 1) =
        φ (dlen c) + ((2:ℝ) ^ b - 1) * φ (dlen c + 1) := by
    intro i hi
    have h0 : c i = 0 := (Finset.mem_filter.mp hi).2
    have : Function.update c i 0 = c := by rw [← h0]; exact Function.update_eq_self i c
    rw [this]
  have e2 : ∀ i ∈ Finset.univ.filter (fun i => ¬ c i = 0),
      φ (dlen (Function.update c i 0)) + ((2:ℝ) ^ b - 1) * φ (dlen (Function.update c i 0) + 1) =
        φ (dlen c - 1) + ((2:ℝ) ^ b - 1) * φ (dlen c) := by
    intro i hi
    have hne : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h1 := dlen_update c i (c i)
    rw [Function.update_eq_self, ite_eq_right hne] at h1
    rw [show dlen (Function.update c i 0) = dlen c - 1 by omega,
      show dlen c - 1 + 1 = dlen c by omega]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => c i = 0)
  have hd : (Finset.univ.filter (fun i => ¬ c i = 0)).card = dlen c := rfl
  rw [hd] at hcard ⊢
  have : ((Finset.univ.filter (fun i => c i = 0)).card : ℝ) = (Fintype.card ι : ℝ) - dlen c := by
    rw [Finset.card_univ] at hcard
    rw [eq_sub_iff_add_eq]; exact_mod_cast hcard
  rw [this]

/-- **The shell functional bound**, conditionally on the stack condition. -/
theorem shell_functional (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0) (h : Cube b → ℝ) (κ : ℝ) (hh0 : wc h 0 = 0)
    (hh : ∀ v, v ≠ 0 → wc h v = κ) (α0 β0 K0 : ℝ) (hK0 : 0 ≤ K0)
    (hK : ∀ j : ℕ, j ≤ t →
      |α0 * φ j + β0 * κ * (((Fintype.card ι : ℝ) - j) * ((2:ℝ) ^ b - 1) * φ (j + 1) +
        (j:ℝ) * (((2:ℝ) ^ b - 2) * φ j + φ (j - 1)))| ≤ K0)
    (P : Cube d → ℝ) :
    |dualF At t (lenW φ) (fun z => P z * (α0 + β0 * ∑ i, h (A i z)))| ≤ K0 * wnorm P := by
  set G : Cube d → ℝ := fun a => α0 * descF At t (lenW φ) a +
    β0 * ∑ i, ∑ v, wc h v * descF At t (lenW φ) (a + At i v) with hG
  have hsplit : dualF At t (lenW φ) (fun z => P z * (α0 + β0 * ∑ i, h (A i z))) =
      ∑ a, wc P a * G a := by
    have e : (fun z => P z * (α0 + β0 * ∑ i, h (A i z))) =
        fun z => α0 * P z + β0 * ∑ i, P z * h (A i z) := by
      funext z; rw [← Finset.mul_sum]; ring
    rw [e, dualF_add, dualF_smul, dualF_smul, dualF_sum]
    simp_rw [dualF_pull A hadj]
    simp only [dualF, hG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun a _ => by ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun v _ => by ring)
  have hGb : ∀ a, |G a| ≤ K0 := by
    intro a
    have hcoef : ∀ D : Cube b → ℝ, ∑ v, wc h v * D v = κ * (∑ v, D v - D 0) := by
      intro D
      rw [Fintype.sum_eq_add_sum_compl 0, hh0, zero_mul, zero_add,
        Fintype.sum_eq_add_sum_compl 0 D, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [hh v (by simpa using hv)]
    by_cases hex : ∃ c, dlen c ≤ t ∧ dval At c = a
    · obtain ⟨c, hc, rfl⟩ := hex
      have hd0 : descF At t (lenW φ) (dval At c) = φ (dlen c) := descF_len hS φ hφ c (by omega)
      have e : G (dval At c) = α0 * φ (dlen c) + β0 * κ *
          (((Fintype.card ι : ℝ) - dlen c) * ((2:ℝ) ^ b - 1) * φ (dlen c + 1) +
            (dlen c : ℝ) * (((2:ℝ) ^ b - 2) * φ (dlen c) + φ (dlen c - 1))) := by
        simp only [hG]
        simp_rw [hcoef]
        simp only [map_zero, add_zero, hd0]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, shell_tags hS φ hφ c hc, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
      rw [e]; exact hK _ hc
    · have h0 : descF At t (lenW φ) a = 0 := descF_of_none _ _ hex
      have h1 : ∀ i v, descF At t (lenW φ) (a + At i v) = 0 :=
        fun i v => core_shell_none hS φ hφ a hex i v
      simp only [hG, h0, h1, mul_zero, Finset.sum_const_zero, add_zero, abs_zero]
      exact hK0
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [wnorm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [abs_mul, mul_comm K0]
  exact mul_le_mul_of_nonneg_left (hGb a) (abs_nonneg _)

/-- **The resulting lower bound on the reciprocal**, conditionally on the stack condition. -/
theorem shell_lower (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    (φ : ℕ → ℝ) (hφ : ∀ l, t ≤ l → φ l = 0) (hφ0 : φ 0 = 1) (h : Cube b → ℝ) (κ : ℝ)
    (hh0 : wc h 0 = 0) (hh : ∀ v, v ≠ 0 → wc h v = κ) (α0 β0 K0 : ℝ) (hK0 : 0 ≤ K0)
    (hK : ∀ j : ℕ, j ≤ t →
      |α0 * φ j + β0 * κ * (((Fintype.card ι : ℝ) - j) * ((2:ℝ) ^ b - 1) * φ (j + 1) +
        (j:ℝ) * (((2:ℝ) ^ b - 2) * φ j + φ (j - 1)))| ≤ K0)
    (hg0 : ∀ z, α0 + β0 * ∑ i, h (A i z) ≠ 0) :
    1 ≤ K0 * wnorm (fun z => 1 / (α0 + β0 * ∑ i, h (A i z))) := by
  have hW0 : lenW (ι := ι) (b := b) φ 0 = 1 := by simp [lenW, dlen_zero, hφ0]
  have h1 := dualF_const hS (lenW φ) hW0 (1 : ℝ)
  have e : (fun z => (fun z => 1 / (α0 + β0 * ∑ i, h (A i z))) z * (α0 + β0 * ∑ i, h (A i z))) =
      fun _ => (1:ℝ) := by
    funext z; field_simp [hg0 z]
  have := shell_functional A hadj hS φ hφ h κ hh0 hh α0 β0 K0 hK0 hK
    (fun z => 1 / (α0 + β0 * ∑ i, h (A i z)))
  rw [e, h1, abs_one] at this
  exact this

end Shell

/-! ### The tapered shell weights -/

/-- The taper `w_j = 1` for `2j ≤ t` and `2(t - j)/t` otherwise. -/
noncomputable def taperS (t j : ℕ) : ℝ := if 2 * j ≤ t then 1 else 2 * ((t:ℝ) - j) / t

lemma taperS_diff (t l j : ℕ) (ht : 1 ≤ t) (hl : l ≤ t) (hj : j ≤ t) (hlj : l = j + 1 ∨ j = l + 1) :
    |taperS t l - taperS t j| ≤ 2 / t ∧ (taperS t l ≠ taperS t j → t / 2 - 1 ≤ l) := by
  have htp : (0:ℝ) < t := by exact_mod_cast ht
  have hconv : ∀ y : ℝ, |y * t| ≤ 2 → |y| ≤ 2 / t := by
    intro y hy
    rw [le_div_iff₀ htp]
    rwa [abs_mul, abs_of_pos htp] at hy
  unfold taperS
  constructor
  · apply hconv
    rcases hlj with rfl | rfl
    · split_ifs with h1 h2 h2
      · simp
      · omega
      · rw [sub_mul, div_mul_cancel₀ _ htp.ne', one_mul, abs_le]
        have c1 : (2:ℝ) * j ≤ t := by exact_mod_cast h2
        have c2 : (t:ℝ) < 2 * ((j:ℝ) + 1) := by exact_mod_cast not_le.mp h1
        push_cast
        constructor <;> linarith
      · rw [sub_mul, div_mul_cancel₀ _ htp.ne', div_mul_cancel₀ _ htp.ne', abs_le]
        push_cast
        constructor <;> linarith
    · split_ifs with h1 h2 h2
      · simp
      · rw [sub_mul, div_mul_cancel₀ _ htp.ne', one_mul, abs_le]
        have c1 : (2:ℝ) * l ≤ t := by exact_mod_cast h1
        have c2 : (t:ℝ) < 2 * ((l:ℝ) + 1) := by exact_mod_cast not_le.mp h2
        push_cast
        constructor <;> linarith
      · omega
      · rw [sub_mul, div_mul_cancel₀ _ htp.ne', div_mul_cancel₀ _ htp.ne', abs_le]
        push_cast
        constructor <;> linarith
  · intro hne
    by_contra hlt
    apply hne
    have h1 : 2 * l ≤ t := by omega
    have h2 : 2 * j ≤ t := by rcases hlj with rfl | rfl <;> omega
    simp [h1, h2]

/-- One step of the tapered functional, as an identity of real numbers. -/
lemma taper_step (a x B U0 U1 U2 wm w0 wp K : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hrec : (1 - x) * U2 = (a / (1 - a) + x * (1 - 1 / B)) * U1 - x / B * U0)
    (hp : |U2 * (wp - w0)| ≤ K) (hm : |U0 * (wm - w0)| ≤ K) :
    |a * (U1 * w0) - (1 - a) * ((1 - x) * (U2 * wp)) + (1 - a) * (x * (1 - 1 / B) * (U1 * w0)) -
      (1 - a) * (x / B * (U0 * wm))| ≤ (1 - a) * K := by
  have h1a : 0 < 1 - a := by linarith
  have hBpos : 0 < B := by linarith
  have hxB : 0 ≤ x / B := by positivity
  have hxB1 : x / B ≤ x := by rw [div_le_iff₀ hBpos]; nlinarith
  have e : a * (U1 * w0) - (1 - a) * ((1 - x) * (U2 * wp)) +
      (1 - a) * (x * (1 - 1 / B) * (U1 * w0)) - (1 - a) * (x / B * (U0 * wm)) =
      -(1 - a) * ((1 - x) * (U2 * (wp - w0)) + x / B * (U0 * (wm - w0))) := by
    have hρ : (1 - a) * (a / (1 - a)) = a := by field_simp
    linear_combination (-(1 - a) * w0) * hrec + (-(U1 * w0)) * hρ
  rw [e, abs_mul, abs_neg, abs_of_pos h1a]
  refine mul_le_mul_of_nonneg_left ?_ h1a.le
  calc |(1 - x) * (U2 * (wp - w0)) + x / B * (U0 * (wm - w0))|
      ≤ (1 - x) * K + x / B * K := by
        refine (abs_add_le _ _).trans ?_
        have e1 : |(1 - x) * (U2 * (wp - w0))| = (1 - x) * |U2 * (wp - w0)| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
        have e2 : |x / B * (U0 * (wm - w0))| = x / B * |U0 * (wm - w0)| := by
          rw [abs_mul, abs_of_nonneg hxB]
        rw [e1, e2]
        have : 0 ≤ 1 - x := by linarith
        gcongr
    _ ≤ K := by nlinarith

/-- The tapered shell weights `φ_l = (-1)^l u_l w_l` for `l ≤ t` (zero beyond). -/
noncomputable def taperPhi (U : ℕ → ℝ) (t l : ℕ) : ℝ :=
  if l ≤ t then (-1) ^ l * (U (l + 1) * taperS t l) else 0

/-- **The tapered one-step bound.** Here `U (j+1) = u_j` and `x_j = j/m`. -/
theorem shell_taper (U : ℕ → ℝ) (a η B m : ℝ) (t : ℕ) (ht : 3 ≤ t) (ha0 : 0 < a) (ha1 : a < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hB : 1 ≤ B) (hm : (t:ℝ) ≤ m)
    (hU : ∀ j, j ≤ t → 0 ≤ U j ∧ 0 ≤ U (j + 1) ∧ U (j + 1) ≤ (1 - η) ^ j)
    (hrec : ∀ j, j < t → (1 - j / m) * U (j + 2) =
      (a / (1 - a) + j / m * (1 - 1 / B)) * U (j + 1) - j / m / B * U j)
    (j : ℕ) (hj : j ≤ t) :
    |a * taperPhi U t j + (1 - a) * ((1 - j / m) * taperPhi U t (j + 1) +
      j / m * (1 - 1 / B) * taperPhi U t j + j / m / B * taperPhi U t (j - 1))| ≤
      (1 - a) * (2 / t * (1 - η) ^ (t / 2 - 1)) := by
  set φ : ℕ → ℝ := taperPhi U t with hφdef
  have htp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hmpos : 0 < m := lt_of_lt_of_le htp hm
  have hK : 0 ≤ 2 / t * (1 - η) ^ (t / 2 - 1) := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  have hx0 : ∀ l : ℕ, 0 ≤ (l:ℝ) / m := fun l => by positivity
  have hx1 : ∀ l : ℕ, l ≤ t → (l:ℝ) / m ≤ 1 := by
    intro l hl; rw [div_le_one hmpos]
    exact le_trans (by exact_mod_cast hl) hm
  -- neighbour bound
  have hnb : ∀ l k : ℕ, l ≤ t → k ≤ t → (l = k + 1 ∨ k = l + 1) →
      |U (l + 1) * (taperS t l - taperS t k)| ≤ 2 / t * (1 - η) ^ (t / 2 - 1) := by
    intro l k hl hk hlk
    obtain ⟨hd, hne⟩ := taperS_diff t l k (by omega) hl hk hlk
    by_cases heq : taperS t l = taperS t k
    · rw [heq, sub_self, mul_zero, abs_zero]; exact hK
    · have hl2 := hne heq
      obtain ⟨_, hU0, hUp⟩ := hU l hl
      rw [abs_mul, abs_of_nonneg hU0]
      have hpow : (1 - η) ^ l ≤ (1 - η) ^ (t / 2 - 1) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hl2
      calc U (l + 1) * |taperS t l - taperS t k| ≤ (1 - η) ^ (t / 2 - 1) * (2 / t) :=
            mul_le_mul (hUp.trans hpow) hd (abs_nonneg _) (by
              have : 0 ≤ 1 - η := by linarith
              positivity)
        _ = 2 / t * (1 - η) ^ (t / 2 - 1) := by ring
  have hwt : taperS t t = 0 := by
    unfold taperS; rw [ite_eq_right (by omega)]; simp
  rcases Nat.lt_or_ge j t with hjt | hjt
  · -- interior shells
    have hφj : φ j = (-1) ^ j * (U (j + 1) * taperS t j) := by simp only [φ, taperPhi, ite_eq_left hj]
    have hφj1 : φ (j + 1) = -((-1) ^ j * (U (j + 2) * taperS t (j + 1))) := by
      simp only [φ, taperPhi, ite_eq_left (show j + 1 ≤ t by omega), pow_succ]; ring
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, zero_div, sub_zero, zero_mul, add_zero, pow_zero, one_mul] at hφj hφj1 ⊢
      rw [hφj, hφj1]
      have := taper_step a 0 B (U 0) (U 1) (U 2) (taperS t 0) (taperS t 0) (taperS t 1) _
        ha0 ha1 le_rfl zero_le_one hB hK (by have := hrec 0 (by omega); simpa using this)
        (by
          have := hnb 1 0 (by omega) (by omega) (Or.inl rfl)
          rw [show U 2 * (taperS t 1 - taperS t 0) = U (1 + 1) * (taperS t 1 - taperS t 0) by
            norm_num]; exact this)
        (by simp; exact hK)
      convert this using 2; ring
    · have hφjm : φ (j - 1) = -((-1) ^ j * (U j * taperS t (j - 1))) := by
        simp only [φ, taperPhi, ite_eq_left (show j - 1 ≤ t by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]; ring
      rw [hφj, hφj1, hφjm]
      have hst := taper_step a ((j:ℝ) / m) B (U j) (U (j + 1)) (U (j + 2)) (taperS t (j - 1))
        (taperS t j) (taperS t (j + 1)) _ ha0 ha1 (hx0 j) (hx1 j hj) hB hK
        (by have := hrec j hjt; rw [div_div] at this ⊢; exact this)
        (hnb (j + 1) j (by omega) hj (Or.inl rfl))
        (by
          have := hnb (j - 1) j (by omega) hj (Or.inr (by omega))
          rwa [show j - 1 + 1 = j by omega] at this)
      have e : a * ((-1) ^ j * (U (j + 1) * taperS t j)) + (1 - a) * ((1 - j / m) *
          -((-1) ^ j * (U (j + 2) * taperS t (j + 1))) + j / m * (1 - 1 / B) *
          ((-1) ^ j * (U (j + 1) * taperS t j)) + j / m / B * -((-1) ^ j * (U j *
          taperS t (j - 1)))) =
          (-1) ^ j * (a * (U (j + 1) * taperS t j) - (1 - a) * ((1 - j / m) * (U (j + 2) *
          taperS t (j + 1))) + (1 - a) * (j / m * (1 - 1 / B) * (U (j + 1) * taperS t j)) -
          (1 - a) * (j / m / B * (U j * taperS t (j - 1)))) := by ring
      rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hst
  · -- the outer shell `j = t`
    have hjt' : j = t := le_antisymm hj hjt
    subst hjt'
    have hφt : φ j = 0 := by simp only [φ, taperPhi, ite_eq_left le_rfl, hwt, mul_zero]
    have hφt1 : φ (j + 1) = 0 := by simp only [φ, taperPhi, ite_eq_right (by omega : ¬ j + 1 ≤ j)]
    have hφtm : |φ (j - 1)| ≤ 2 / j * (1 - η) ^ (j / 2 - 1) := by
      simp only [φ, taperPhi, ite_eq_left (show j - 1 ≤ j by omega)]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have := hnb (j - 1) j (by omega) le_rfl (Or.inr (by omega))
      rwa [hwt, sub_zero] at this
    rw [hφt, hφt1]
    simp only [mul_zero, add_zero, zero_add]
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - a)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_mul]
    have hc : |(j:ℝ) / m / B| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
      exact (hx1 j le_rfl).trans hB
    calc |(j:ℝ) / m / B| * |φ (j - 1)| ≤ 1 * (2 / j * (1 - η) ^ (j / 2 - 1)) :=
          mul_le_mul hc hφtm (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- **The window lower bound, conditionally on the stack condition.** Let `m = |ι|` tags carry
maps `A_i` satisfying the stack condition through `2t + 2`, let `ĥ(0) = 0` and
`ĥ(v) = 1/(2^b - 1)` for `v ≠ 0`, and let `g = a + (1 - a) m⁻¹ ∑_i h(A_i ·)` have no zeros. If
`u_j = U (j+1)` satisfies the shell recurrence with `x_j = j/m` and `0 ≤ u_j ≤ (1-η)^j`, then
`A(1/g) ≥ (t/2) (1-η)^(-(⌊t/2⌋ - 1)) / (1 - a)`, in the form below. -/
theorem window_lower_core {ι : Type*} [Fintype ι] [DecidableEq ι] {b d : ℕ}
    {At : ι → Cube b →+ Cube d} {t : ℕ} (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    (ht : 3 ≤ t) (hb : 1 ≤ b) (h : Cube b → ℝ) (hh0 : wc h 0 = 0)
    (hh : ∀ v, v ≠ 0 → wc h v = 1 / ((2:ℝ) ^ b - 1)) (U : ℕ → ℝ) (a η : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) (hη0 : 0 < η) (hη1 : η < 1) (hm : (t:ℝ) ≤ Fintype.card ι)
    (hU : ∀ j, j ≤ t → 0 ≤ U j ∧ 0 ≤ U (j + 1) ∧ U (j + 1) ≤ (1 - η) ^ j) (hU1 : U 1 = 1)
    (hrec : ∀ j, j < t → (1 - j / (Fintype.card ι : ℝ)) * U (j + 2) =
      (a / (1 - a) + j / (Fintype.card ι : ℝ) * (1 - 1 / ((2:ℝ) ^ b - 1))) * U (j + 1) -
        j / (Fintype.card ι : ℝ) / ((2:ℝ) ^ b - 1) * U j)
    (hg0 : ∀ z, a + (1 - a) / (Fintype.card ι : ℝ) * ∑ i, h (A i z) ≠ 0) :
    1 ≤ (1 - a) * (2 / t * (1 - η) ^ (t / 2 - 1)) *
      wnorm (fun z => 1 / (a + (1 - a) / (Fintype.card ι : ℝ) * ∑ i, h (A i z))) := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have htp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hmpos : 0 < m := lt_of_lt_of_le htp hm
  have h2b : (2:ℝ) ≤ 2 ^ b := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have hBn : 1 ≤ (2:ℝ) ^ b - 1 := by linarith
  have hwt : taperS t t = 0 := by unfold taperS; rw [ite_eq_right (by omega)]; simp
  have hφ : ∀ l, t ≤ l → taperPhi U t l = 0 := by
    intro l hl
    unfold taperPhi
    rcases Nat.lt_or_ge t l with h1 | h1
    · rw [ite_eq_right (by omega)]
    · have : l = t := le_antisymm h1 hl
      subst this; rw [ite_eq_left le_rfl, hwt, mul_zero, mul_zero]
  have hφ0 : taperPhi U t 0 = 1 := by
    unfold taperPhi taperS; simp [hU1]
  have hK0 : 0 ≤ (1 - a) * (2 / t * (1 - η) ^ (t / 2 - 1)) := by
    have : 0 ≤ 1 - η := by linarith
    have : 0 ≤ 1 - a := by linarith
    positivity
  refine shell_lower A hadj hS (taperPhi U t) hφ hφ0 h (1 / ((2:ℝ) ^ b - 1)) hh0 hh a
    ((1 - a) / m) _ hK0 (fun j hj => ?_) hg0
  have hT := shell_taper U a η ((2:ℝ) ^ b - 1) m t ht ha0 ha1 hη0 hη1 hBn hm hU hrec j hj
  convert hT using 2
  field_simp
  ring

end WalshInverseNorm
