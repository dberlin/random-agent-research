import Mathlib

/-!
# Rényi entropy and the analytic lemmas of Theorem 13

* `renyi q P`: Rényi entropy of order `q` in bits.
* `shannon_le_renyi`: Shannon entropy is at most Rényi entropy of order `q < 1` (Jensen).
* `nrm p x`: the `ℓ^p` norm on a finite index type, with Minkowski for finite sums
  (`nrm_sum_le`), continuity at zero (`nrm_tendsto_zero`) and the Hölder interpolation
  `‖x‖_{2/(1+θ)} ≤ ‖x‖₂^{1-θ} ‖x‖₁^θ` (`nrm_interp`).
* Numerical lemmas for the damping degree `⌈2/√β⌉`.
-/

namespace AffineCoverRank.Renyi
open Finset Real Filter Topology
noncomputable section

/-- Rényi entropy of order `q` in bits. For `q > 0` zero atoms contribute zero. -/
def renyi {κ : Type*} [Fintype κ] (q : ℝ) (P : κ → ℝ) : ℝ :=
  Real.logb 2 (∑ a, P a ^ q) / (1 - q)

section Abstract
variable {κ : Type*} [Fintype κ]

/-- **Shannon entropy is at most Rényi entropy of order below one.** -/
theorem shannon_le_renyi (P : κ → ℝ) (hP : ∀ u, 0 ≤ P u) (hs : ∑ u, P u = 1) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ u, P u * Real.logb 2 (1 / P u) ≤ renyi q P := by
  classical
  set s := univ.filter (fun u => 0 < P u) with hsdef
  have hout (u : κ) (hu : u ∉ s) : P u = 0 := by
    have : ¬ 0 < P u := by simpa [hsdef] using hu
    linarith [hP u]
  have hin (u : κ) (hu : u ∈ s) : 0 < P u := (mem_filter.mp hu).2
  have hs1 : ∑ u ∈ s, P u = 1 := by
    rw [← hs]
    exact sum_subset (subset_univ _) fun u _ hu => hout u hu
  have J := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := P)
    (p := fun u => P u ^ (q - 1)) (fun u _ => hP u) hs1
    (fun u hu => Set.mem_Ioi.mpr (rpow_pos_of_pos (hin u hu) _))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have eR : ∑ u ∈ s, P u • P u ^ (q - 1) = ∑ u, P u ^ q := by
    have h1 : ∑ u ∈ s, P u • P u ^ (q - 1) = ∑ u ∈ s, P u ^ q :=
      sum_congr rfl fun u hu => by
        rw [smul_eq_mul, Real.rpow_sub_one (hin u hu).ne', mul_div_cancel₀ _ (hin u hu).ne']
    rw [h1]
    exact sum_subset (subset_univ _) fun u _ hu => by rw [hout u hu, Real.zero_rpow hq0.ne']
  have eL : ∑ u ∈ s, P u • Real.log (P u ^ (q - 1)) =
      (1 - q) * Real.log 2 * ∑ u, P u * Real.logb 2 (1 / P u) := by
    have h1 : ∑ u, P u * Real.logb 2 (1 / P u) = ∑ u ∈ s, P u * Real.logb 2 (1 / P u) :=
      (sum_subset (subset_univ _) fun u _ hu => by rw [hout u hu, zero_mul]).symm
    rw [h1, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [smul_eq_mul, Real.log_rpow (hin u hu), Real.logb, one_div, Real.log_inv]
    field_simp
    ring
  rw [eL, eR] at J
  unfold renyi
  rw [le_div_iff₀ (by linarith), Real.logb, le_div_iff₀ hl2]
  linarith

/-- The `ℓ^p` norm on a finite index type. -/
def nrm (p : ℝ) (x : κ → ℝ) : ℝ := (∑ u, |x u| ^ p) ^ (1 / p)

lemma nrm_nonneg (p : ℝ) (x : κ → ℝ) : 0 ≤ nrm p x :=
  rpow_nonneg (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) _

lemma nrm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : κ → ℝ) :
    nrm p (fun u => x u + y u) ≤ nrm p x + nrm p y :=
  Real.Lp_add_le univ x y hp

lemma nrm_zero {p : ℝ} (hp : 0 < p) : nrm p (fun _ : κ => (0 : ℝ)) = 0 := by
  unfold nrm
  simp only [abs_zero, Real.zero_rpow hp.ne', sum_const_zero]
  rw [Real.zero_rpow (one_div_pos.mpr hp).ne']

lemma nrm_sum_le {J : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset J) (x : J → κ → ℝ) :
    nrm p (fun u => ∑ j ∈ s, x j u) ≤ ∑ j ∈ s, nrm p (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero (lt_of_lt_of_le one_pos hp)]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (nrm_add_le hp _ _).trans (add_le_add le_rfl ih)

lemma nrm_tendsto_zero {p : ℝ} (hp : 0 < p) (y : ℕ → κ → ℝ)
    (h : ∀ u, Tendsto (fun S => y S u) atTop (𝓝 0)) :
    Tendsto (fun S => nrm p (y S)) atTop (𝓝 0) := by
  unfold nrm
  have h1 : Tendsto (fun S => ∑ u, |y S u| ^ p) atTop (𝓝 0) := by
    have h2 : Tendsto (fun S => ∑ u, |y S u| ^ p) atTop (𝓝 (∑ _u : κ, (0 : ℝ))) :=
      tendsto_finsetSum _ fun u _ => by
        have ha : Tendsto (fun S => |y S u|) atTop (𝓝 0) := by simpa using (h u).abs
        exact ha.rpow_const_nhds_zero hp
    simpa using h2
  exact h1.rpow_const_nhds_zero (one_div_pos.mpr hp)

/-- **Hölder interpolation** between `ℓ²` and `ℓ¹`. -/
lemma nrm_interp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (x : κ → ℝ) :
    nrm (2 / (1 + θ)) x ≤ (∑ u, x u ^ 2) ^ ((1 - θ) / 2) * (∑ u, |x u|) ^ θ := by
  have hθ : 0 < 1 + θ := by linarith
  set α := (1 - θ) / (1 + θ) with hα
  set γ := 2 * θ / (1 + θ) with hγ
  set p := 2 / (1 + θ) with hp
  have hα0 : 0 < α := div_pos (by linarith) hθ
  have hγ0 : 0 < γ := div_pos (by linarith) hθ
  have hαγ : α + γ = 1 := by rw [hα, hγ]; field_simp; ring
  have hp0 : 0 < p := div_pos (by norm_num) hθ
  have hpe : 2 * α + γ = p := by rw [hα, hγ, hp]; field_simp; ring
  have ea : α * (1 / p) = (1 - θ) / 2 := by rw [hα, hp]; field_simp
  have eg : γ * (1 / p) = θ := by rw [hγ, hp]; field_simp
  have hH := Real.inner_le_Lp_mul_Lq univ (fun u => (x u ^ 2) ^ α) (fun u => |x u| ^ γ)
    (Real.HolderConjugate.inv_inv hα0 hγ0 hαγ)
  have e1 (u : κ) : (x u ^ 2) ^ α * |x u| ^ γ = |x u| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_add' (abs_nonneg _) (by push_cast; rw [hpe]; exact hp0.ne')]
    push_cast
    rw [hpe]
  have e2 (u : κ) : |(x u ^ 2) ^ α| ^ α⁻¹ = x u ^ 2 := by
    rw [abs_of_nonneg (rpow_nonneg (sq_nonneg _) _), ← Real.rpow_mul (sq_nonneg _),
      mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  have e3 (u : κ) : |(|x u| ^ γ)| ^ γ⁻¹ = |x u| := by
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      mul_inv_cancel₀ hγ0.ne', Real.rpow_one]
  simp_rw [e1, e2, e3] at hH
  rw [one_div, inv_inv, one_div, inv_inv] at hH
  have s2 : 0 ≤ ∑ u, x u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s1 : 0 ≤ ∑ u, |x u| := sum_nonneg fun _ _ => abs_nonneg _
  unfold nrm
  calc (∑ u, |x u| ^ p) ^ (1 / p)
      ≤ ((∑ u, x u ^ 2) ^ α * (∑ u, |x u|) ^ γ) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hH
          (one_div_pos.mpr hp0).le
    _ = _ := by
        rw [Real.mul_rpow (rpow_nonneg s2 _) (rpow_nonneg s1 _), ← Real.rpow_mul s2,
          ← Real.rpow_mul s1, ea, eg]

end Abstract

/-- Combining an `ℓ²` and an `ℓ¹` bound with a common scale `T`. -/
lemma interp_bound {θ T R K2 K1 a2 a1 : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hK2 : 0 ≤ K2) (hK1 : 0 ≤ K1) (ha2 : 0 ≤ a2) (ha1 : 0 ≤ a1)
    (b2 : a2 ≤ (T * K2) ^ 2) (b1 : a1 ≤ T * R * K1) :
    a2 ^ ((1 - θ) / 2) * a1 ^ θ ≤ T * R ^ θ * (K2 ^ (1 - θ) * K1 ^ θ) := by
  have e2 : a2 ^ ((1 - θ) / 2) ≤ T ^ (1 - θ) * K2 ^ (1 - θ) := by
    calc _ ≤ ((T * K2) ^ 2) ^ ((1 - θ) / 2) := Real.rpow_le_rpow ha2 b2 (by linarith)
      _ = (T * K2) ^ (1 - θ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hT hK2)]
        congr 1
        push_cast
        ring
      _ = _ := Real.mul_rpow hT hK2
  have e1 : a1 ^ θ ≤ T ^ θ * R ^ θ * K1 ^ θ := by
    calc _ ≤ (T * R * K1) ^ θ := Real.rpow_le_rpow ha1 b1 h0.le
      _ = _ := by rw [Real.mul_rpow (mul_nonneg hT hR) hK1, Real.mul_rpow hT hR]
  have eT : T ^ (1 - θ) * T ^ θ = T := by
    rw [← Real.rpow_add' hT (by norm_num), sub_add_cancel, Real.rpow_one]
  calc _ ≤ (T ^ (1 - θ) * K2 ^ (1 - θ)) * (T ^ θ * R ^ θ * K1 ^ θ) :=
        mul_le_mul e2 e1 (rpow_nonneg ha1 _)
          (mul_nonneg (rpow_nonneg hT _) (rpow_nonneg hK2 _))
    _ = (T ^ (1 - θ) * T ^ θ) * R ^ θ * (K2 ^ (1 - θ) * K1 ^ θ) := by ring
    _ = _ := by rw [eT]

section Numerics

lemma ceil_bounds {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    2 ≤ (⌈2 / √β⌉₊ : ℝ) * √β ∧ (⌈2 / √β⌉₊ : ℝ) * √β ≤ 3 := by
  have hs : 0 < √β := Real.sqrt_pos.mpr h0
  have hs1 : √β ≤ 1 := by nlinarith [Real.mul_self_sqrt h0.le]
  constructor
  · have h := Nat.le_ceil (2 / √β)
    calc (2 : ℝ) = 2 / √β * √β := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h hs.le
  · have h := (Nat.ceil_lt_add_one (show 0 ≤ 2 / √β by positivity)).le
    calc _ ≤ (2 / √β + 1) * √β := mul_le_mul_of_nonneg_right h hs.le
      _ = 2 + √β := by field_simp
      _ ≤ 3 := by linarith

lemma exp_small : 2 * Real.exp (-(4 : ℝ)) ≤ 1 / 16 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h32 : (32 : ℝ) ≤ Real.exp 4 := by
    rw [e]
    calc (32 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [Real.exp_neg, show (2 : ℝ) * (Real.exp 4)⁻¹ = 2 / Real.exp 4 by ring,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma sixteen_pow {h : ℕ} {θ : ℝ} (hθ : (h : ℝ) * θ ≤ 3 / 32) : ((16 : ℝ) ^ h) ^ θ ≤ 3 / 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (16 : ℝ) ^ ((h : ℝ) * θ) ≤ (16 : ℝ) ^ ((3 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
    _ ≤ 3 / 2 := by
      have e : (16 : ℝ) ^ ((3 : ℝ) / 32) = ((16 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 32) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [e]
      calc _ ≤ (((3 : ℝ) / 2) ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 3 / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma sixteenth_pow {θ : ℝ} (hθ : θ ≤ 1 / 4) : ((1 : ℝ) / 16) ^ (1 - θ) ≤ 1 / 8 := by
  calc _ ≤ ((1 : ℝ) / 16) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = (((1 : ℝ) / 2) ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) := by norm_num
    _ = ((1 : ℝ) / 2) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
    _ = 1 / 8 := by norm_num

lemma weight_le {h : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4) (hh : (h : ℝ) * θ ≤ 3 / 32) (t : ℕ) :
    (2 * ((1 : ℝ) / 16) ^ t) ^ (1 - θ) * (((16 : ℝ) ^ h) ^ (t + 1)) ^ θ ≤
      3 * ((1 : ℝ) / 4) ^ t := by
  have c := sixteen_pow hh
  have e := sixteenth_pow hθ
  have c0 : 0 ≤ ((16 : ℝ) ^ h) ^ θ := by positivity
  have e0 : 0 ≤ ((1 : ℝ) / 16) ^ (1 - θ) := by positivity
  have two : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
    calc _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_pow_comm (by norm_num),
    ← Real.rpow_pow_comm (by positivity)]
  have t0 : 0 ≤ (2 : ℝ) ^ (1 - θ) := by positivity
  have e316 : ((3 : ℝ) / 16) ^ t = (1 / 8) ^ t * (3 / 2) ^ t := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (1 - θ) * (((1 : ℝ) / 16) ^ (1 - θ)) ^ t * (((16 : ℝ) ^ h) ^ θ) ^ (t + 1)
      ≤ 2 * (1 / 8) ^ t * (3 / 2) ^ (t + 1) := by gcongr
    _ = 3 * (3 / 16) ^ t := by
        rw [e316, pow_succ]; ring
    _ ≤ 3 * (1 / 4) ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) t) (by norm_num)

lemma weight_sum (S : ℕ) : ∑ t : Fin S, 3 * ((1 : ℝ) / 4) ^ (t : ℕ) ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => 3 * ((1 : ℝ) / 4) ^ t), ← mul_sum]
  have h := mul_neg_geom_sum ((1 : ℝ) / 4) S
  have h0 : 0 ≤ ((1 : ℝ) / 4) ^ S := by positivity
  nlinarith

end Numerics

#print axioms shannon_le_renyi
#print axioms nrm_interp
end
end AffineCoverRank.Renyi
