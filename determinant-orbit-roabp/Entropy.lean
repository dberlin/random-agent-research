module

public import Mathlib

@[expose] public section

/-!
# Entropy estimates for the Pfaffian section

Real-analysis estimates used in Section `sec:pf` of the paper ("Orders and the lower bounds",
"Upper bounds"):

* (E1) binary entropy `Hb` in bits, two-sided Stirling bounds for binomial coefficients
  (`choose_le_stirling`, `stirling_le_choose`) and the crude bound `choose_le_two_pow`;
* (E2) Lipschitz estimates for `G(x,y) = x Hb(y/x)` on cones `r₁ x ≤ y ≤ r₂ x`;
* (E3) the function `E(b) = b Hb((1-b)/b)`, its closed form, monotonicity, maximum
  `E(b_*) = log₂ φ` and a quadratic drop away from `b_*`;
* (E4) certified numerics for `E(1/√2)`, `log₂ φ` and `Hb 0.1`;
* (E5) `β_n = C(⌊b₀n⌋, ⌊a₀n⌋) = Θ(2^{E(b₀)n}/√n)` and
  `max_{2k ≤ n} C(n-k,k) = Θ(φⁿ/√n)`.
-/

open Real Finset

namespace DetOrbit

/-! ## Definitions -/

/-- Binary entropy in bits. -/
noncomputable def Hb (x : ℝ) : ℝ := -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- `G(x,y) = x · Hb(y/x)` (in bits). -/
noncomputable def Gent (x y : ℝ) : ℝ := x * Hb (y / x)

/-- `G` in nats, `x log x - y log y - (x-y) log (x-y)`. -/
noncomputable def Gn (x y : ℝ) : ℝ :=
  x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y)

lemma Hb_mul_log_two (p : ℝ) :
    Hb p * Real.log 2 = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold Hb Real.logb; field_simp

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma Gent_eq {x y : ℝ} (hy : 0 < y) (hxy : y < x) : Gent x y = Gn x y / Real.log 2 := by
  have hx : 0 < x := hy.trans hxy
  rw [eq_div_iff log_two_pos'.ne', Gent, mul_assoc, Hb_mul_log_two]
  have h1 : 1 - y / x = (x - y) / x := by field_simp
  rw [h1, Real.log_div hy.ne' hx.ne', Real.log_div (sub_pos.2 hxy).ne' hx.ne']
  unfold Gn; field_simp; ring

lemma two_rpow_Gent {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    (2 : ℝ) ^ Gent x y = Real.exp (Gn x y) := by
  rw [Real.rpow_def_of_pos two_pos, Gent_eq hy hxy]
  congr 1; field_simp [log_two_pos'.ne']

lemma exp_Gn_nat {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    Real.exp (Gn ((y + z : ℕ) : ℝ) y) =
      ((y + z : ℕ) : ℝ) ^ (y + z) / ((y : ℝ) ^ y * (z : ℝ) ^ z) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hsub : ((y + z : ℕ) : ℝ) - y = z := by push_cast; ring
  unfold Gn
  rw [hsub, Real.exp_sub, Real.exp_sub]
  have e : ∀ m : ℕ, Real.exp ((m : ℝ) * Real.log m) = (m : ℝ) ^ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast h)]
  rw [e, e, e]; field_simp

/-! ## (E1) Stirling bounds for binomial coefficients -/

lemma stirlingSeq_le_one {n : ℕ} (hn : n ≠ 0) : Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simpa using this

lemma factorial_eq_stirling {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n * (√2 * √n * ((n : ℝ) ^ n / Real.exp 1 ^ n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Stirling.stirlingSeq
  rw [Real.sqrt_mul (by norm_num), div_pow]
  field_simp

/-- Exact Stirling-type decomposition of a binomial coefficient. -/
lemma choose_eq_stirling {y z : ℕ} (hy : y ≠ 0) (hz : z ≠ 0) :
    (((y + z).choose y : ℕ) : ℝ) =
      Stirling.stirlingSeq (y + z) / (√2 * Stirling.stirlingSeq y * Stirling.stirlingSeq z) *
        √(((y + z : ℕ) : ℝ) / ((y : ℝ) * z)) *
        (((y + z : ℕ) : ℝ) ^ (y + z) / ((y : ℝ) ^ y * (z : ℝ) ^ z)) := by
  have hyz : y + z ≠ 0 := by omega
  have hy' : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  have hz' : (0 : ℝ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hsy := Stirling.sqrt_pi_le_stirlingSeq hy
  have hsz := Stirling.sqrt_pi_le_stirlingSeq hz
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsy0 : 0 < Stirling.stirlingSeq y := hpi.trans_le hsy
  have hsz0 : 0 < Stirling.stirlingSeq z := hpi.trans_le hsz
  rw [Nat.cast_add_choose, factorial_eq_stirling hyz, factorial_eq_stirling hy,
    factorial_eq_stirling hz, Real.sqrt_div (by positivity), Real.sqrt_mul hy'.le]
  have hsq2 : (0 : ℝ) < √2 := by positivity
  have hsy1 : (0 : ℝ) < √(y : ℝ) := Real.sqrt_pos.2 hy'
  have hsz1 : (0 : ℝ) < √(z : ℝ) := Real.sqrt_pos.2 hz'
  have he : Real.exp 1 ^ (y + z) = Real.exp 1 ^ y * Real.exp 1 ^ z := pow_add _ _ _
  rw [he]
  field_simp

/-- The constant `c₁ = √(2π)/e²` of the lower Stirling bound. -/
noncomputable def cLow : ℝ := √(2 * π) / Real.exp 1 ^ 2
/-- The constant `c₂ = e/(2π)` of the upper Stirling bound. -/
noncomputable def cUp : ℝ := Real.exp 1 / (2 * π)

lemma cLow_pos : 0 < cLow := by unfold cLow; positivity

lemma two_rpow_Gent_nat {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    (2 : ℝ) ^ Gent x y = (x : ℝ) ^ x / ((y : ℝ) ^ y * ((x - y : ℕ) : ℝ) ^ (x - y)) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = y + z := ⟨x - y, by omega⟩
  have hz : 0 < z := by omega
  rw [two_rpow_Gent (by exact_mod_cast hy) (by exact_mod_cast hxy), exp_Gn_nat hy hz]
  simp

/-- **(E1) Upper Stirling bound.** For naturals `0 < y < x`,
`C(x,y) ≤ (e/(2π)) √(x/(y(x-y))) 2^{x Hb(y/x)}`. -/
theorem choose_le_stirling {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    ((x.choose y : ℕ) : ℝ) ≤
      cUp * √((x : ℝ) / (y * ((x : ℝ) - y))) * (2 : ℝ) ^ (x * Hb (y / x)) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = y + z := ⟨x - y, by omega⟩
  have hz : 0 < z := by omega
  have hsub : ((y + z : ℕ) : ℝ) - y = z := by push_cast; ring
  have h2 := two_rpow_Gent_nat hy hxy
  rw [Nat.add_sub_cancel_left] at h2
  rw [hsub, show ((y + z : ℕ) : ℝ) * Hb (y / ((y + z : ℕ) : ℝ)) = Gent (y + z : ℕ) y from rfl, h2,
    choose_eq_stirling hy.ne' hz.ne']
  gcongr
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsy := Stirling.sqrt_pi_le_stirlingSeq hy.ne'
  have hsz := Stirling.sqrt_pi_le_stirlingSeq hz.ne'
  have hsx := stirlingSeq_le_one (n := y + z) (by omega)
  have hsq2 : (0 : ℝ) < √2 := by positivity
  have hsy0 : 0 < Stirling.stirlingSeq y := hpi.trans_le hsy
  have hsz0 : 0 < Stirling.stirlingSeq z := hpi.trans_le hsz
  have hpp : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold cUp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Stirling.stirlingSeq (y + z) * (2 * π)
      ≤ Real.exp 1 / √2 * (2 * π) := by gcongr
    _ = Real.exp 1 * (√2 * (√π * √π)) := by
        rw [hpp]; field_simp; nlinarith [h22]
    _ ≤ Real.exp 1 * (√2 * Stirling.stirlingSeq y * Stirling.stirlingSeq z) := by
        rw [mul_assoc √2]; gcongr

/-- **(E1) Lower Stirling bound.** For naturals `0 < y < x`,
`(√(2π)/e²) √(x/(y(x-y))) 2^{x Hb(y/x)} ≤ C(x,y)`. -/
theorem stirling_le_choose {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    cLow * √((x : ℝ) / (y * ((x : ℝ) - y))) * (2 : ℝ) ^ (x * Hb (y / x)) ≤
      ((x.choose y : ℕ) : ℝ) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = y + z := ⟨x - y, by omega⟩
  have hz : 0 < z := by omega
  have hsub : ((y + z : ℕ) : ℝ) - y = z := by push_cast; ring
  have h2 := two_rpow_Gent_nat hy hxy
  rw [Nat.add_sub_cancel_left] at h2
  rw [hsub, show ((y + z : ℕ) : ℝ) * Hb (y / ((y + z : ℕ) : ℝ)) = Gent (y + z : ℕ) y from rfl, h2,
    choose_eq_stirling hy.ne' hz.ne']
  gcongr
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsx := Stirling.sqrt_pi_le_stirlingSeq (n := y + z) (by omega)
  have hsy := stirlingSeq_le_one hy.ne'
  have hsz := stirlingSeq_le_one hz.ne'
  have hsy0 : 0 < Stirling.stirlingSeq y := hpi.trans_le (Stirling.sqrt_pi_le_stirlingSeq hy.ne')
  have hsz0 : 0 < Stirling.stirlingSeq z := hpi.trans_le (Stirling.sqrt_pi_le_stirlingSeq hz.ne')
  have hsq2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  unfold cLow
  rw [div_le_div_iff₀ (by positivity) (by positivity), h2pi]
  have hyz : Stirling.stirlingSeq y * Stirling.stirlingSeq z ≤ (Real.exp 1 / √2) ^ 2 := by
    rw [sq]; gcongr
  calc √2 * √π * (√2 * Stirling.stirlingSeq y * Stirling.stirlingSeq z)
      = 2 * √π * (Stirling.stirlingSeq y * Stirling.stirlingSeq z) := by
        linear_combination (√π * Stirling.stirlingSeq y * Stirling.stirlingSeq z) * h22
    _ ≤ 2 * √π * (Real.exp 1 / √2) ^ 2 := by gcongr
    _ = √π * Real.exp 1 ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    _ ≤ Stirling.stirlingSeq (y + z) * Real.exp 1 ^ 2 := by gcongr

/-- **(E1) Crude bound** `C(x,y) ≤ 2^{x Hb(y/x)}` for naturals `0 < y < x`. -/
theorem choose_le_two_pow {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    ((x.choose y : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x * Hb (y / x)) := by
  rw [show (x : ℝ) * Hb (y / x) = Gent x y from rfl, two_rpow_Gent_nat hy hxy]
  have hx : (0 : ℝ) < x := by exact_mod_cast hy.trans hxy
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hz' : (0 : ℝ) < ((x - y : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hxy
  have hsum : (y : ℝ) / x + ((x - y : ℕ) : ℝ) / x = 1 := by
    rw [Nat.cast_sub hxy.le]; field_simp; ring
  have hexp := add_pow ((y : ℝ) / x) (((x - y : ℕ) : ℝ) / x) x
  rw [hsum, one_pow] at hexp
  have hterm : ((y : ℝ) / x) ^ y * (((x - y : ℕ) : ℝ) / x) ^ (x - y) * (x.choose y : ℝ) ≤ 1 := by
    rw [hexp]
    exact Finset.single_le_sum (f := fun m => ((y : ℝ) / x) ^ m *
      (((x - y : ℕ) : ℝ) / x) ^ (x - m) * (x.choose m : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  rw [div_pow, div_pow] at hterm
  have hxx : (x : ℝ) ^ x = (x : ℝ) ^ y * (x : ℝ) ^ (x - y) := by
    rw [← pow_add]; congr 1; omega
  rw [le_div_iff₀ (by positivity), hxx]
  have : (y : ℝ) ^ y / (x : ℝ) ^ y * (((x - y : ℕ) : ℝ) ^ (x - y) / (x : ℝ) ^ (x - y)) *
      (x.choose y : ℝ) * ((x : ℝ) ^ y * (x : ℝ) ^ (x - y)) =
      (x.choose y : ℝ) * ((y : ℝ) ^ y * ((x - y : ℕ) : ℝ) ^ (x - y)) := by
    field_simp
  have hP : (0 : ℝ) ≤ (x : ℝ) ^ y * (x : ℝ) ^ (x - y) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hterm hP]

/-! ## (E2) Lipschitz estimates for `G` -/

lemma abs_log_sub_le_log {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ K * b) (h2 : b ≤ K * a) :
    |Real.log a - Real.log b| ≤ Real.log K := by
  have hK : 0 < K := by
    by_contra h; have h' := not_lt.1 h; nlinarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log hb h2
    rw [Real.log_mul hK.ne' ha.ne'] at this; linarith
  · have := Real.log_le_log ha h1
    rw [Real.log_mul hK.ne' hb.ne'] at this; linarith

/-- General Lipschitz estimate for `Gn` on the cone `r₁ x ≤ y ≤ r₂ x`, given bounds `Λ` on the
two partial derivatives `log(x/(x-y))` and `log((x-y)/y)` on the cone. -/
theorem Gn_lipschitz {r1 r2 Λ : ℝ} (hr1 : 0 < r1) (hr2 : r2 < 1)
    (hΛ : ∀ u v : ℝ, 0 < u → r1 * u ≤ v → v ≤ r2 * u →
      |Real.log u - Real.log (u - v)| ≤ Λ ∧ |Real.log (u - v) - Real.log v| ≤ Λ)
    {x y x' y' : ℝ} (hx : 0 < x) (hy1 : r1 * x ≤ y) (hy2 : y ≤ r2 * x)
    (hx' : 0 < x') (hy1' : r1 * x' ≤ y') (hy2' : y' ≤ r2 * x') :
    |Gn x y - Gn x' y'| ≤ Λ * (|x - x'| + |y - y'|) := by
  obtain ⟨dx, hdx⟩ : ∃ d, d = x' - x := ⟨_, rfl⟩
  obtain ⟨dy, hdy⟩ : ∃ d, d = y' - y := ⟨_, rfl⟩
  have hpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < x + t * dx ∧ r1 * (x + t * dx) ≤ y + t * dy ∧
      y + t * dy ≤ r2 * (x + t * dx) := by
    intro t ⟨h0, h1⟩
    have h1' : 0 ≤ 1 - t := by linarith
    rw [hdx, hdy]
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_eq_of_le h1 with h | h
      · have : 0 < (1 - t) * x := mul_pos (by linarith) hx
        nlinarith [mul_nonneg h0 hx'.le]
      · subst h; linarith
    · nlinarith [mul_nonneg h1' (sub_nonneg.2 hy1), mul_nonneg h0 (sub_nonneg.2 hy1')]
    · nlinarith [mul_nonneg h1' (sub_nonneg.2 hy2), mul_nonneg h0 (sub_nonneg.2 hy2')]
  have hfacts : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < x + t * dx ∧ 0 < y + t * dy ∧
      0 < (x + t * dx) - (y + t * dy) := by
    intro t ht
    obtain ⟨a, b, c⟩ := hpos t ht
    refine ⟨a, by nlinarith, by nlinarith⟩
  let g : ℝ → ℝ := fun t => Gn (x + t * dx) (y + t * dy)
  let g' : ℝ → ℝ := fun t => dx * (Real.log (x + t * dx) - Real.log ((x + t * dx) - (y + t * dy)))
      + dy * (Real.log ((x + t * dx) - (y + t * dy)) - Real.log (y + t * dy))
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    obtain ⟨a, b, c⟩ := hfacts t ht
    have hX : HasDerivAt (fun t : ℝ => x + t * dx) dx t := by
      simpa using ((hasDerivAt_id t).mul_const dx).const_add x
    have hY : HasDerivAt (fun t : ℝ => y + t * dy) dy t := by
      simpa using ((hasDerivAt_id t).mul_const dy).const_add y
    have hXY : HasDerivAt (fun t : ℝ => (x + t * dx) - (y + t * dy)) (dx - dy) t := hX.sub hY
    have h1 : HasDerivAt (fun t : ℝ => (x + t * dx) * Real.log (x + t * dx))
        ((Real.log (x + t * dx) + 1) * dx) t :=
      HasDerivAt.comp (h := fun t : ℝ => x + t * dx) t (Real.hasDerivAt_mul_log a.ne') hX
    have h2 : HasDerivAt (fun t : ℝ => (y + t * dy) * Real.log (y + t * dy))
        ((Real.log (y + t * dy) + 1) * dy) t :=
      HasDerivAt.comp (h := fun t : ℝ => y + t * dy) t (Real.hasDerivAt_mul_log b.ne') hY
    have h3 : HasDerivAt (fun t : ℝ => ((x + t * dx) - (y + t * dy)) *
        Real.log ((x + t * dx) - (y + t * dy)))
        ((Real.log ((x + t * dx) - (y + t * dy)) + 1) * (dx - dy)) t :=
      HasDerivAt.comp (h := fun t : ℝ => (x + t * dx) - (y + t * dy)) t
        (Real.hasDerivAt_mul_log c.ne') hXY
    have h4 := (h1.sub h2).sub h3
    have e : (Real.log (x + t * dx) + 1) * dx - (Real.log (y + t * dy) + 1) * dy -
        (Real.log ((x + t * dx) - (y + t * dy)) + 1) * (dx - dy) = g' t := by
      simp only [g']; ring
    rw [e] at h4
    exact h4
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hcont
    (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  have hg1 : g 1 = Gn x' y' := by
    simp only [g, hdx, hdy]; congr 1 <;> ring
  have hg0 : g 0 = Gn x y := by simp [g]
  rw [hg1, hg0, sub_zero, div_one] at hgc
  obtain ⟨hc1, hc2⟩ := hΛ _ _ (hpos c (Set.Ioo_subset_Icc_self hc)).1
    (hpos c (Set.Ioo_subset_Icc_self hc)).2.1 (hpos c (Set.Ioo_subset_Icc_self hc)).2.2
  rw [abs_sub_comm, ← hgc, abs_sub_comm x, abs_sub_comm y]
  calc |g' c| ≤ |dx| * Λ + |dy| * Λ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
    _ = Λ * (|x' - x| + |y' - y|) := by rw [hdx, hdy]; ring

/-- Lipschitz estimate for `G` in bits from one for `Gn`. -/
theorem Gent_lipschitz_of {r1 r2 L : ℝ} (hr1 : 0 < r1) (hr2 : r2 < 1)
    (hΛ : ∀ u v : ℝ, 0 < u → r1 * u ≤ v → v ≤ r2 * u →
      |Real.log u - Real.log (u - v)| ≤ L * Real.log 2 ∧
        |Real.log (u - v) - Real.log v| ≤ L * Real.log 2)
    {x y x' y' : ℝ} (hx : 0 < x) (hy1 : r1 * x ≤ y) (hy2 : y ≤ r2 * x)
    (hx' : 0 < x') (hy1' : r1 * x' ≤ y') (hy2' : y' ≤ r2 * x') :
    |Gent x y - Gent x' y'| ≤ L * (|x - x'| + |y - y'|) := by
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hr1 hx) hy1
  have hy' : 0 < y' := lt_of_lt_of_le (mul_pos hr1 hx') hy1'
  have hxy : y < x := lt_of_le_of_lt hy2 (by nlinarith)
  have hxy' : y' < x' := lt_of_le_of_lt hy2' (by nlinarith)
  rw [Gent_eq hy hxy, Gent_eq hy' hxy', ← sub_div, abs_div, abs_of_pos log_two_pos',
    div_le_iff₀ log_two_pos']
  have := Gn_lipschitz hr1 hr2 hΛ hx hy1 hy2 hx' hy1' hy2'
  linarith

/-- **(E2)** On the cone `0.2 x ≤ y ≤ 0.51 x`, `G(x,y) = x Hb(y/x)` is `2`-Lipschitz for the
`ℓ¹` distance: `|G(x,y) - G(x',y')| ≤ 2 (|x-x'| + |y-y'|)`. -/
theorem Gent_lipschitz_two {x y x' y' : ℝ} (hx : 0 < x) (hy1 : 0.2 * x ≤ y) (hy2 : y ≤ 0.51 * x)
    (hx' : 0 < x') (hy1' : 0.2 * x' ≤ y') (hy2' : y' ≤ 0.51 * x') :
    |Gent x y - Gent x' y'| ≤ 2 * (|x - x'| + |y - y'|) := by
  refine Gent_lipschitz_of (by norm_num) (by norm_num) ?_ hx hy1 hy2 hx' hy1' hy2'
  intro u v hu h1 h2
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  have hv : 0 < v := by linarith
  exact ⟨abs_log_sub_le_log hu (by linarith) (by linarith) (by linarith),
    abs_log_sub_le_log (by linarith) hv (by linarith) (by linarith)⟩

/-- **(E2)** On the wider cone `0.1 x ≤ y ≤ 0.51 x`, `G` is `4`-Lipschitz. (The constant `2`
is not valid there: `∂G/∂y = log₂((x-y)/y) = log₂ 9 > 3` at `y = 0.1 x`.) -/
theorem Gent_lipschitz_four {x y x' y' : ℝ} (hx : 0 < x) (hy1 : 0.1 * x ≤ y) (hy2 : y ≤ 0.51 * x)
    (hx' : 0 < x') (hy1' : 0.1 * x' ≤ y') (hy2' : y' ≤ 0.51 * x') :
    |Gent x y - Gent x' y'| ≤ 4 * (|x - x'| + |y - y'|) := by
  refine Gent_lipschitz_of (by norm_num) (by norm_num) ?_ hx hy1 hy2 hx' hy1' hy2'
  intro u v hu h1 h2
  have h4 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  have hv : 0 < v := by linarith
  exact ⟨abs_log_sub_le_log hu (by linarith) (by linarith) (by linarith),
    abs_log_sub_le_log (by linarith) hv (by linarith) (by linarith)⟩

/-! ## (E3) The function `E(b) = b Hb((1-b)/b)` -/

/-- `E(b) = b · Hb((1-b)/b)` (bits). -/
noncomputable def Ef (b : ℝ) : ℝ := b * Hb ((1 - b) / b)

/-- `E` in nats: `b log b - (1-b) log(1-b) - (2b-1) log(2b-1)`. -/
noncomputable def En (b : ℝ) : ℝ :=
  b * Real.log b - (1 - b) * Real.log (1 - b) - (2 * b - 1) * Real.log (2 * b - 1)

/-- The golden ratio `φ = (1+√5)/2` (definitionally Mathlib's `Real.goldenRatio`). -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- `b_* = (1 + 1/√5)/2`. -/
noncomputable def bstar : ℝ := (1 + 1 / √5) / 2
/-- `a_* = 1 - b_*`. -/
noncomputable def astar : ℝ := 1 - bstar
/-- `b₀ = 1/√2`. -/
noncomputable def b0 : ℝ := 1 / √2
/-- `a₀ = 1 - b₀`. -/
noncomputable def a0 : ℝ := 1 - b0

lemma phi_eq_goldenRatio : phi = Real.goldenRatio := rfl

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_gt : 2.236 < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt5_lt : √5 < 2.237 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma bstar_eq : bstar = (5 + √5) / 10 := by
  have h := sqrt5_gt
  unfold bstar; field_simp; linear_combination (-2) * sqrt5_sq

lemma phi_pos : 0 < phi := by unfold phi; positivity

/-- `b_*` is the root of `5b² - 5b + 1` in `(1/2, 1)`. -/
theorem bstar_root : 5 * bstar ^ 2 - 5 * bstar + 1 = 0 := by
  rw [bstar_eq]; linear_combination (1/20) * sqrt5_sq

lemma bstar_gt : 0.7236 < bstar := by rw [bstar_eq]; linarith [sqrt5_gt]
lemma bstar_lt : bstar < 0.7237 := by rw [bstar_eq]; linarith [sqrt5_lt]

/-- **(E3)** `a_*/b_* = φ⁻²`. -/
theorem astar_div_bstar : astar / bstar = (phi ^ 2)⁻¹ := by
  have h := sqrt5_gt
  unfold astar; rw [bstar_eq]; unfold phi
  field_simp
  linear_combination (3 - √5) * sqrt5_sq

/-- **(E3)** `(2b_*-1)/b_* = φ⁻¹`. -/
theorem two_bstar_sub_one_div : (2 * bstar - 1) / bstar = phi⁻¹ := by
  have h := sqrt5_gt
  rw [bstar_eq]; unfold phi
  field_simp
  linear_combination 2 * sqrt5_sq

lemma Gn_one_sub (b : ℝ) : Gn b (1 - b) = En b := by
  unfold Gn En; rw [show b - (1 - b) = 2 * b - 1 by ring]

lemma Ef_eq_En {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) : Ef b = En b / Real.log 2 := by
  rw [show Ef b = Gent b (1 - b) from rfl, Gent_eq (by linarith) (by linarith), Gn_one_sub]

/-- **(E3)** Closed form `E(b) = b log₂ b - (1-b) log₂(1-b) - (2b-1) log₂(2b-1)` on `(1/2,1)`. -/
theorem Ef_formula {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) :
    Ef b = b * Real.logb 2 b - (1 - b) * Real.logb 2 (1 - b) -
      (2 * b - 1) * Real.logb 2 (2 * b - 1) := by
  rw [Ef_eq_En h1 h2]; unfold En Real.logb; ring

lemma hasDerivAt_En {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) :
    HasDerivAt En (Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1)) b := by
  have hA : HasDerivAt (fun b : ℝ => b * Real.log b) (Real.log b + 1) b :=
    Real.hasDerivAt_mul_log (by linarith)
  have hi1 : HasDerivAt (fun b : ℝ => 1 - b) (-1) b := by
    simpa using (hasDerivAt_id b).const_sub 1
  have hi2 : HasDerivAt (fun b : ℝ => 2 * b - 1) 2 b := by
    simpa using ((hasDerivAt_id b).const_mul 2).sub_const 1
  have hB : HasDerivAt (fun b : ℝ => (1 - b) * Real.log (1 - b))
      ((Real.log (1 - b) + 1) * (-1)) b :=
    HasDerivAt.comp (h := fun b : ℝ => 1 - b) b (Real.hasDerivAt_mul_log (by linarith)) hi1
  have hC : HasDerivAt (fun b : ℝ => (2 * b - 1) * Real.log (2 * b - 1))
      ((Real.log (2 * b - 1) + 1) * 2) b :=
    HasDerivAt.comp (h := fun b : ℝ => 2 * b - 1) b (Real.hasDerivAt_mul_log (by linarith)) hi2
  have h4 := (hA.sub hB).sub hC
  have e : Real.log b + 1 - (Real.log (1 - b) + 1) * (-1) - (Real.log (2 * b - 1) + 1) * 2 =
      Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) := by ring
  rw [e] at h4
  exact h4

lemma En_deriv_eq_log {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) :
    Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) =
      Real.log (b * (1 - b) / (2 * b - 1) ^ 2) := by
  rw [Real.log_div (by nlinarith) (by nlinarith), Real.log_mul (by linarith) (by linarith),
    Real.log_pow]; push_cast; ring

lemma En_deriv_lower {b : ℝ} (h1 : 1/2 < b) (h2 : b ≤ bstar) :
    2 * (bstar - b) ≤ Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) := by
  have hb1 : b < 1 := by linarith [bstar_lt]
  rw [En_deriv_eq_log h1 hb1]
  have hq : 0 < b * (1 - b) := by nlinarith
  have hr : 0 < (2 * b - 1) ^ 2 := by nlinarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  have key : b * (1 - b) - (2 * b - 1) ^ 2 - 2 * (bstar - b) * (b * (1 - b)) =
      (bstar - b) * (5 * (b - (5 - √5) / 10) - 2 * b * (1 - b)) := by
    rw [bstar_eq]; linear_combination (-1/20) * sqrt5_sq
  have hnn : 0 ≤ (bstar - b) * (5 * (b - (5 - √5) / 10) - 2 * b * (1 - b)) := by
    apply mul_nonneg (by linarith)
    nlinarith [sqrt5_gt]
  have e : 1 - (2 * b - 1) ^ 2 / (b * (1 - b)) - 2 * (bstar - b) =
      (b * (1 - b) - (2 * b - 1) ^ 2 - 2 * (bstar - b) * (b * (1 - b))) / (b * (1 - b)) := by
    field_simp
  have : 0 ≤ 1 - (2 * b - 1) ^ 2 / (b * (1 - b)) - 2 * (bstar - b) := by
    rw [e, key]; positivity
  linarith

lemma En_deriv_upper {b : ℝ} (h1 : bstar ≤ b) (h2 : b < 1) :
    Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) ≤ -(2 * (b - bstar)) := by
  have hb1 : 1/2 < b := by linarith [bstar_gt]
  rw [En_deriv_eq_log hb1 h2]
  have hq : 0 < b * (1 - b) := by nlinarith
  have hr : 0 < (2 * b - 1) ^ 2 := by nlinarith
  refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
  have key : b * (1 - b) - (2 * b - 1) ^ 2 + 2 * (b - bstar) * (2 * b - 1) ^ 2 =
      (b - bstar) * (2 * (2 * b - 1) ^ 2 - 5 * (b - (5 - √5) / 10)) := by
    rw [bstar_eq]; linear_combination (-1/20) * sqrt5_sq
  have hnn : (b - bstar) * (2 * (2 * b - 1) ^ 2 - 5 * (b - (5 - √5) / 10)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    have : b - (5 - √5) / 10 ≥ √5 / 5 := by rw [bstar_eq] at h1; linarith
    nlinarith [sqrt5_gt]
  have e : b * (1 - b) / (2 * b - 1) ^ 2 - 1 + 2 * (b - bstar) =
      (b * (1 - b) - (2 * b - 1) ^ 2 + 2 * (b - bstar) * (2 * b - 1) ^ 2) / (2 * b - 1) ^ 2 := by
    rw [eq_div_iff hr.ne', add_mul, sub_mul, div_mul_cancel₀ _ hr.ne']; ring
  have : b * (1 - b) / (2 * b - 1) ^ 2 - 1 + 2 * (b - bstar) ≤ 0 := by
    rw [e, key]; exact div_nonpos_of_nonpos_of_nonneg hnn hr.le
  linarith

lemma monotoneOn_of_hasDerivAt' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hpos x hx)

lemma antitoneOn_of_hasDerivAt' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ interior D, f' x ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hneg x hx)

lemma En_monotoneOn : MonotoneOn En (Set.Ioc (1/2) bstar) :=
  monotoneOn_of_hasDerivAt' (convex_Ioc _ _)
    (fun b hb => hasDerivAt_En hb.1 (by linarith [hb.2, bstar_lt]))
    (fun b hb => by
      rw [interior_Ioc] at hb
      linarith [En_deriv_lower hb.1 hb.2.le, hb.2])

lemma En_antitoneOn : AntitoneOn En (Set.Ico bstar 1) :=
  antitoneOn_of_hasDerivAt' (convex_Ico _ _)
    (fun b hb => hasDerivAt_En (by linarith [hb.1, bstar_gt]) hb.2)
    (fun b hb => by
      rw [interior_Ico] at hb
      linarith [En_deriv_upper hb.1.le hb.2, hb.1])

/-- `h(b) = E_nat(b) + (b - b_*)²` -/
lemma Enq_monotoneOn : MonotoneOn (fun b => En b + (b - bstar) ^ 2) (Set.Ioc (1/2) bstar) :=
  monotoneOn_of_hasDerivAt' (convex_Ioc _ _)
    (f' := fun b => Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) + 2 * (b - bstar))
    (fun b hb => by
      have hp : HasDerivAt (fun b => (b - bstar) ^ 2) (2 * (b - bstar)) b := by
        have hi : HasDerivAt (fun b : ℝ => b - bstar) 1 b := by
          simpa using (hasDerivAt_id b).sub_const bstar
        have hp0 := HasDerivAt.comp (h := fun b : ℝ => b - bstar) (h₂ := fun u : ℝ => u ^ 2) b
          (hasDerivAt_pow 2 (b - bstar)) hi
        exact hp0.congr_deriv (by norm_num)
      exact (hasDerivAt_En hb.1 (by linarith [hb.2, bstar_lt])).add hp)
    (fun b hb => by
      rw [interior_Ioc] at hb
      linarith [En_deriv_lower hb.1 hb.2.le])

lemma Enq_antitoneOn : AntitoneOn (fun b => En b + (b - bstar) ^ 2) (Set.Ico bstar 1) :=
  antitoneOn_of_hasDerivAt' (convex_Ico _ _)
    (f' := fun b => Real.log b + Real.log (1 - b) - 2 * Real.log (2 * b - 1) + 2 * (b - bstar))
    (fun b hb => by
      have hp : HasDerivAt (fun b => (b - bstar) ^ 2) (2 * (b - bstar)) b := by
        have hi : HasDerivAt (fun b : ℝ => b - bstar) 1 b := by
          simpa using (hasDerivAt_id b).sub_const bstar
        have hp0 := HasDerivAt.comp (h := fun b : ℝ => b - bstar) (h₂ := fun u : ℝ => u ^ 2) b
          (hasDerivAt_pow 2 (b - bstar)) hi
        exact hp0.congr_deriv (by norm_num)
      exact (hasDerivAt_En (by linarith [hb.1, bstar_gt]) hb.2).add hp)
    (fun b hb => by
      rw [interior_Ico] at hb
      linarith [En_deriv_upper hb.1.le hb.2])

lemma En_bstar : En bstar = Real.log phi := by
  have hb : 0 < bstar := by linarith [bstar_gt]
  have hp := phi_pos
  have e1 : 1 - bstar = bstar * (phi ^ 2)⁻¹ := by
    rw [← astar_div_bstar]; unfold astar; field_simp
  have e2 : 2 * bstar - 1 = bstar * phi⁻¹ := by
    rw [← two_bstar_sub_one_div]; field_simp
  unfold En
  rw [e1, e2, Real.log_mul hb.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_inv, Real.log_inv, Real.log_pow]
  rw [← e1, ← e2]; push_cast; ring

/-- **(E3)** `E(b_*) = log₂ φ`. -/
theorem Ef_bstar : Ef bstar = Real.logb 2 phi := by
  rw [Ef_eq_En (by linarith [bstar_gt]) (by linarith [bstar_lt]), En_bstar]; rfl

/-- **(E3)** `E` is increasing on `(1/2, b_*]`. -/
theorem Ef_monotoneOn : MonotoneOn Ef (Set.Ioc (1/2) bstar) := by
  intro a ha b hb hab
  rw [Ef_eq_En ha.1 (by linarith [ha.2, bstar_lt]), Ef_eq_En hb.1 (by linarith [hb.2, bstar_lt])]
  exact div_le_div_of_nonneg_right (En_monotoneOn ha hb hab) log_two_pos'.le

/-- **(E3)** `E` is decreasing on `[b_*, 1)`. -/
theorem Ef_antitoneOn : AntitoneOn Ef (Set.Ico bstar 1) := by
  intro a ha b hb hab
  rw [Ef_eq_En (by linarith [ha.1, bstar_gt]) ha.2, Ef_eq_En (by linarith [hb.1, bstar_gt]) hb.2]
  exact div_le_div_of_nonneg_right (En_antitoneOn ha hb hab) log_two_pos'.le

lemma En_le_quad {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) :
    En b + (b - bstar) ^ 2 ≤ Real.log phi := by
  rw [← En_bstar]
  have hb := bstar_gt; have hb' := bstar_lt
  rcases le_total b bstar with h | h
  · have := Enq_monotoneOn ⟨h1, h⟩ ⟨by linarith, le_refl _⟩ h
    simpa using this
  · have := Enq_antitoneOn ⟨le_refl _, by linarith⟩ ⟨h, h2⟩ h
    simpa using this

/-- **(E3)** Quadratic drop: `E(b) ≤ log₂ φ - (b - b_*)²/ln 2` on `(1/2, 1)`. -/
theorem Ef_le_quad {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) :
    Ef b ≤ Real.logb 2 phi - (b - bstar) ^ 2 / Real.log 2 := by
  rw [Ef_eq_En h1 h2, Real.logb, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [En_le_quad h1 h2]) log_two_pos'.le

/-- **(E3)** `E(b) ≤ log₂ φ` on `(1/2, 1)`. -/
theorem Ef_le_logb_phi {b : ℝ} (h1 : 1/2 < b) (h2 : b < 1) : Ef b ≤ Real.logb 2 phi := by
  have := Ef_le_quad h1 h2
  have : 0 ≤ (b - bstar) ^ 2 / Real.log 2 := div_nonneg (sq_nonneg _) log_two_pos'.le
  linarith

/-! ## (E4) Certified numerics -/

lemma log_one_sub_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at this
  constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]

lemma logw_lower : -0.1882264065 ≤ Real.log 0.82842712474 := by
  have h := (log_one_sub_bounds (x := 0.17157287526) (by norm_num) (by norm_num) 16).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma logw_upper : Real.log 0.82842712476 ≤ -0.1882264064 := by
  have h := (log_one_sub_bounds (x := 0.17157287524) (by norm_num) (by norm_num) 16).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma logp_lower : -0.2119353556 ≤ Real.log 0.80901699435 := by
  have h := (log_one_sub_bounds (x := 0.19098300565) (by norm_num) (by norm_num) 16).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma logp_upper : Real.log 0.809016994375 ≤ -0.2119353554 := by
  have h := (log_one_sub_bounds (x := 0.190983005625) (by norm_num) (by norm_num) 16).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log08_lower : -0.2231435514 ≤ Real.log 0.8 := by
  have h := (log_one_sub_bounds (x := 0.2) (by norm_num) (by norm_num) 16).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log09_lower : -0.1053605157 ≤ Real.log 0.9 := by
  have h := (log_one_sub_bounds (x := 0.1) (by norm_num) (by norm_num) 12).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma sqrt2_gt : 1.41421356237 < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt2_lt : √2 < 1.41421356238 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt5_gt' : 2.2360679774 < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt5_lt' : √5 < 2.2360679775 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma b0_eq : b0 = √2 / 2 := by
  have h := sqrt2_gt
  unfold b0; field_simp; rw [Real.sq_sqrt (by norm_num)]

lemma b0_gt : 0.7071 < b0 := by rw [b0_eq]; linarith [sqrt2_gt]
lemma b0_lt : b0 < 0.7072 := by rw [b0_eq]; linarith [sqrt2_lt]

lemma En_b0 : En b0 = Real.log 2 / 2 - (√2 / 2) * Real.log (2 * √2 - 2) := by
  have ht : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht1 := sqrt2_gt
  have hlogt : Real.log √2 = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), hlogt]; ring
  have e2 : 1 - √2 / 2 = (√2 / 2) * ((2 * √2 - 2) / 2) := by linear_combination (-1/2) * ht
  have e3 : 2 * (√2 / 2) - 1 = (2 * √2 - 2) / 2 := by ring
  have hw : 0 < 2 * √2 - 2 := by linarith
  have e4 : Real.log ((2 * √2 - 2) / 2) = Real.log (2 * √2 - 2) - Real.log 2 :=
    Real.log_div hw.ne' (by norm_num)
  unfold En
  rw [b0_eq, e2, e3, Real.log_mul (by positivity) (by positivity), e1, e4]
  linear_combination (3 * Real.log 2 / 4 - Real.log (2 * √2 - 2) / 2) * ht

/-- **(E4)** `0.6920171 < E(1/√2) < 0.6920173`. -/
theorem Ef_b0_bounds : 0.6920171 < Ef b0 ∧ Ef b0 < 0.6920173 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have ht1 := sqrt2_gt
  have ht2 := sqrt2_lt
  have hw1 : Real.log 0.82842712474 < Real.log (2 * √2 - 2) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hw2 : Real.log (2 * √2 - 2) < Real.log 0.82842712476 :=
    Real.log_lt_log (by linarith) (by linarith)
  have hA := logw_lower
  have hB := logw_upper
  rw [Ef_eq_En (by linarith [b0_gt]) (by linarith [b0_lt]), En_b0]
  set Lw := Real.log (2 * √2 - 2)
  have p1 : 1.41421356237 * 0.1882264064 ≤ √2 * (-Lw) :=
    mul_le_mul ht1.le (by linarith) (by norm_num) (by positivity)
  have p2 : √2 * (-Lw) ≤ 1.41421356238 * 0.1882264065 :=
    mul_le_mul ht2.le (by linarith) (by linarith) (by norm_num)
  constructor
  · rw [lt_div_iff₀ log_two_pos']; nlinarith
  · rw [div_lt_iff₀ log_two_pos']; nlinarith

lemma log_phi_eq : Real.log phi = Real.log 2 + Real.log ((1 + √5) / 4) := by
  rw [← Real.log_mul (by norm_num) (by positivity)]; unfold phi; congr 1; ring

/-- **(E4)** `0.6942418 < log₂ φ < 0.6942420`. -/
theorem logb_phi_bounds : 0.6942418 < Real.logb 2 phi ∧ Real.logb 2 phi < 0.6942420 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hs1 := sqrt5_gt'
  have hs2 := sqrt5_lt'
  have hp1 : Real.log 0.80901699435 < Real.log ((1 + √5) / 4) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hp2 : Real.log ((1 + √5) / 4) < Real.log 0.809016994375 :=
    Real.log_lt_log (by positivity) (by linarith)
  have hA := logp_lower
  have hB := logp_upper
  rw [Real.logb, log_phi_eq]
  constructor
  · rw [lt_div_iff₀ log_two_pos']; linarith
  · rw [div_lt_iff₀ log_two_pos']; linarith

/-- **(E4)** `Hb 0.1 < 0.469`. -/
theorem Hb_tenth_lt : Hb 0.1 < 0.469 := by
  have hl1 := Real.log_two_gt_d9
  have h1 := log08_lower
  have h2 := log09_lower
  have e : Real.log 0.1 = Real.log 0.8 - 3 * Real.log 2 := by
    rw [show (0.1 : ℝ) = 0.8 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h := Hb_mul_log_two 0.1
  rw [e, show (1 : ℝ) - 0.1 = 0.9 by norm_num] at h
  have : Hb 0.1 * Real.log 2 < 0.469 * Real.log 2 := by rw [h]; nlinarith
  exact lt_of_mul_lt_mul_right this log_two_pos'.le

/-- **(E4)** The separation `E(b₀) < log₂ φ` (exponents `0.69202 < 0.69424`). -/
theorem Ef_b0_lt_logb_phi : Ef b0 < Real.logb 2 phi := by
  linarith [Ef_b0_bounds.2, logb_phi_bounds.1]

/-! ## (E5) Orders of `β_n` and of the row-order boundary sizes -/

lemma cLow_gt : 0.3 < cLow := by
  have he := Real.exp_one_lt_d9
  have hpi := Real.pi_gt_d2
  have hs : 2.5 < √(2 * π) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  unfold cLow
  rw [lt_div_iff₀ (by positivity)]
  have : Real.exp 1 ^ 2 < 7.39 := by nlinarith [Real.exp_pos 1]
  nlinarith

lemma cUp_lt : cUp < 0.5 := by
  have he := Real.exp_one_lt_d9
  have hpi := Real.pi_gt_three
  unfold cUp
  rw [div_lt_iff₀ (by positivity)]; nlinarith

lemma cUp_pos : 0 < cUp := by unfold cUp; positivity

/-- Numeric Stirling bounds: `0.3 √(x/(y(x-y))) 2^G ≤ C(x,y) ≤ 0.5 √(x/(y(x-y))) 2^G`. -/
lemma choose_bounds_num {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    0.3 * √((x : ℝ) / (y * ((x : ℝ) - y))) * (2 : ℝ) ^ Gent x y ≤ ((x.choose y : ℕ) : ℝ) ∧
    ((x.choose y : ℕ) : ℝ) ≤ 0.5 * √((x : ℝ) / (y * ((x : ℝ) - y))) * (2 : ℝ) ^ Gent x y := by
  constructor
  · refine le_trans ?_ (stirling_le_choose hy hxy)
    unfold Gent
    gcongr; exact cLow_gt.le
  · refine (choose_le_stirling hy hxy).trans ?_
    unfold Gent
    gcongr; exact cUp_lt.le

lemma Gent_smul {N a b : ℝ} (hN : 0 < N) :
    Gent (b * N) (a * N) = N * (b * Hb (a / b)) := by
  unfold Gent
  rw [mul_div_mul_right _ _ hN.ne']; ring

lemma two_rpow_add_four (u : ℝ) : (2 : ℝ) ^ (u + 4) = 16 * (2 : ℝ) ^ u := by
  rw [Real.rpow_add two_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

lemma two_rpow_sub_four (u : ℝ) : (2 : ℝ) ^ (u - 4) = (2 : ℝ) ^ u / 16 := by
  rw [Real.rpow_sub two_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

lemma sqrt_div_eq {c N : ℝ} (hc : 0 ≤ c) : √(c ^ 2 / N) = c / √N := by
  rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc]

/-- `β_n = C(⌊b₀ n⌋, ⌊a₀ n⌋)`, `b₀ = 1/√2`, `a₀ = 1 - b₀`. -/
noncomputable def betaN (n : ℕ) : ℕ := Nat.choose ⌊b0 * n⌋₊ ⌊a0 * n⌋₊

/-- **(E5)** `β_n = Θ(2^{E(b₀) n}/√n)`: for all `n ≥ 20`,
`(1/30) 2^{E(b₀)n}/√n ≤ β_n ≤ 24 · 2^{E(b₀)n}/√n`. -/
theorem betaN_bounds {n : ℕ} (hn : 20 ≤ n) :
    (1 / 30) * (2 : ℝ) ^ (Ef b0 * n) / √n ≤ (betaN n : ℝ) ∧
      (betaN n : ℝ) ≤ 24 * (2 : ℝ) ^ (Ef b0 * n) / √n := by
  have hN0 : (20 : ℝ) ≤ n := by exact_mod_cast hn
  unfold betaN
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  rw [← hNdef] at hN0 ⊢
  have hN := hN0
  have hb1 := b0_gt
  have hb2 := b0_lt
  have hbN1 : 0.7071 * N ≤ b0 * N := by nlinarith
  have hbN2 : b0 * N ≤ 0.7072 * N := by nlinarith
  have haN : a0 * N = N - b0 * N := by unfold a0; ring
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌊b0 * N⌋₊ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = ⌊a0 * N⌋₊ := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have hX1 : (X : ℝ) ≤ b0 * N := hX ▸ Nat.floor_le (by nlinarith)
  have hX2 : b0 * N < X + 1 := hX ▸ Nat.lt_floor_add_one _
  have hY1 : (Y : ℝ) ≤ a0 * N := hY ▸ Nat.floor_le (by nlinarith)
  have hY2 : a0 * N < Y + 1 := hY ▸ Nat.lt_floor_add_one _
  have hYl : 0.24 * N ≤ (Y : ℝ) := by linarith
  have hYu : (Y : ℝ) ≤ 0.2929 * N := by linarith
  have hXl : 0.65 * N ≤ (X : ℝ) := by linarith
  have hXu : (X : ℝ) ≤ 0.7072 * N := by linarith
  have hZl : 0.36 * N ≤ (X : ℝ) - Y := by linarith
  have hZu : (X : ℝ) - Y ≤ 0.47 * N := by linarith
  have hYpos : 0 < Y := by
    have : (0 : ℝ) < Y := by linarith
    exact_mod_cast this
  have hYX : Y < X := by
    have : (Y : ℝ) < X := by linarith
    exact_mod_cast this
  have hNpos : 0 < N := by linarith
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  obtain ⟨hlow, hup⟩ := choose_bounds_num hYpos hYX
  -- the exponent
  have hcenter : Gent (b0 * N) (a0 * N) = N * Ef b0 := by
    rw [Gent_smul hNpos]; rfl
  have hlip := Gent_lipschitz_two (x := X) (y := Y) (x' := b0 * N) (y' := a0 * N)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hcenter] at hlip
  have hdx : |(X : ℝ) - b0 * N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdy : |(Y : ℝ) - a0 * N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hG := abs_le.1 (hlip.trans (by linarith : 2 * (|(X : ℝ) - b0 * N| + |(Y : ℝ) - a0 * N|) ≤ 4))
  have hE : Ef b0 * N = N * Ef b0 := by ring
  rw [hE]
  -- square-root factor
  have hYZ : 0 < (Y : ℝ) * ((X : ℝ) - Y) := by nlinarith
  have hS1 : 2 / √N ≤ √((X : ℝ) / (Y * ((X : ℝ) - Y))) := by
    rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hNpos hYZ]
    nlinarith [mul_le_mul hYu hZu (by linarith) (by linarith)]
  have hS2 : √((X : ℝ) / (Y * ((X : ℝ) - Y))) ≤ 3 / √N := by
    rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 3)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hYZ hNpos]
    nlinarith [mul_le_mul hYl hZl (by linarith) (by linarith)]
  have hP1 : (2 : ℝ) ^ (N * Ef b0) / 16 ≤ (2 : ℝ) ^ Gent X Y := by
    rw [← two_rpow_sub_four]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP2 : (2 : ℝ) ^ Gent X Y ≤ 16 * (2 : ℝ) ^ (N * Ef b0) := by
    rw [← two_rpow_add_four]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpos2 : 0 < (2 : ℝ) ^ (N * Ef b0) := Real.rpow_pos_of_pos two_pos _
  constructor
  · refine le_trans ?_ hlow
    calc 1 / 30 * (2 : ℝ) ^ (N * Ef b0) / √N
        = (1 / 30) * ((2 : ℝ) ^ (N * Ef b0) / √N) := by ring
      _ ≤ 0.0375 * ((2 : ℝ) ^ (N * Ef b0) / √N) := by gcongr; norm_num
      _ = 0.3 * (2 / √N) * ((2 : ℝ) ^ (N * Ef b0) / 16) := by ring
      _ ≤ _ := by gcongr
  · refine hup.trans ?_
    calc 0.5 * √((X : ℝ) / (Y * ((X : ℝ) - Y))) * (2 : ℝ) ^ Gent X Y
        ≤ 0.5 * (3 / √N) * (16 * (2 : ℝ) ^ (N * Ef b0)) := by gcongr
      _ = 24 * (2 : ℝ) ^ (N * Ef b0) / √N := by field_simp; ring

/-! ### Row-order boundary sizes `C(n-k, k)` -/

lemma Gn_eq_mul_En {N K : ℝ} (hK : 0 < K) (h2 : 2 * K < N) :
    Gn (N - K) K = N * En ((N - K) / N) := by
  have hN : 0 < N := by linarith
  have e1 : 1 - (N - K) / N = K / N := by field_simp; ring
  have e2 : 2 * ((N - K) / N) - 1 = (N - 2 * K) / N := by field_simp; ring
  unfold Gn En
  rw [e1, e2, show N - K - K = N - 2 * K by ring, Real.log_div (by linarith) hN.ne',
    Real.log_div hK.ne' hN.ne', Real.log_div (by linarith) hN.ne']
  field_simp; ring

lemma phi_lt : phi < 1.62 := by unfold phi; linarith [sqrt5_lt]
lemma phi_gt : 1.6 < phi := by unfold phi; linarith [sqrt5_gt]

lemma one_le_phi_div {n : ℕ} (hn : 1 ≤ n) : 1 ≤ phi ^ n / √n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hs, one_mul]
  have hb := one_add_mul_le_pow (a := (0.6 : ℝ)) (by norm_num) n
  have hp : (1.6 : ℝ) ^ n ≤ phi ^ n := pow_le_pow_left₀ (by norm_num) phi_gt.le n
  have hsq : √(n : ℝ) ≤ 1 + n * 0.6 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  norm_num at hb hp
  linarith

lemma mul_exp_neg_le {N : ℝ} : N * Real.exp (-(N / 100)) ≤ 37 := by
  have h := Real.add_one_le_exp (N / 100 - 1)
  have he := Real.exp_one_gt_d9
  rw [Real.exp_sub, sub_add_cancel] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [le_div_iff₀ (Real.exp_pos 1)] at h
  nlinarith [Real.exp_pos (N / 100)]

/-- **(E5)** Upper bound for the row-order boundary sizes: for `n ≥ 1` and `2k ≤ n`,
`C(n-k, k) ≤ 19 φⁿ/√n`. -/
theorem choose_sub_le_phi {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    (((n - k).choose k : ℕ) : ℝ) ≤ 19 * phi ^ n / √n := by
  have h1 := one_le_phi_div hn
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.choose_zero_right, Nat.cast_one]
    rw [mul_div_assoc]; linarith
  rcases eq_or_lt_of_le hk with hk2 | hk2
  · have : n - k = k := by omega
    rw [this, Nat.choose_self, Nat.cast_one, mul_div_assoc]; linarith
  -- main case `1 ≤ k`, `2k < n`
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hK2 : 2 * (k : ℝ) + 1 ≤ n := by
    have : 2 * k + 1 ≤ n := hk2
    exact_mod_cast this
  have hkx : k < n - k := by omega
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub (by omega)]
  obtain ⟨-, hup⟩ := choose_bounds_num hk0 hkx
  rw [hcast] at hup
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = k := ⟨_, rfl⟩
  rw [← hNdef, ← hKdef] at hup
  rw [← hNdef]
  rw [← hNdef] at hN1 hK2
  rw [← hKdef] at hK1 hK2
  have hNpos : 0 < N := by linarith
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  rw [two_rpow_Gent (by linarith) (by linarith), Gn_eq_mul_En (by linarith) (by linarith)] at hup
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (N - K) / N := ⟨_, rfl⟩
  rw [← hbdef] at hup
  have hb1 : 1 / 2 < b := by rw [hbdef, lt_div_iff₀ hNpos]; linarith
  have hb2 : b < 1 := by rw [hbdef, div_lt_iff₀ hNpos]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = b - bstar := ⟨_, rfl⟩
  have hexp : Real.exp (N * En b) ≤ phi ^ n * Real.exp (-(N * δ ^ 2)) := by
    have hq := En_le_quad hb1 hb2
    calc Real.exp (N * En b) ≤ Real.exp (N * Real.log phi + -(N * δ ^ 2)) := by
          apply Real.exp_le_exp.2; rw [hδ]; nlinarith
      _ = phi ^ n * Real.exp (-(N * δ ^ 2)) := by
          rw [Real.exp_add, hNdef, Real.exp_nat_mul, Real.exp_log phi_pos]
  have hYZ : 0 < K * (N - K - K) := by nlinarith
  -- the key estimate `√(x/(yz)) · e^{-Nδ²} ≤ 37/√N`
  have key : √((N - K) / (K * (N - K - K))) * Real.exp (-(N * δ ^ 2)) ≤ 37 / √N := by
    rcases le_or_gt |δ| 0.1 with hd | hd
    · have hd' := abs_le.1 hd
      have hbs1 := bstar_gt
      have hbs2 := bstar_lt
      have hbu : N - K ≤ 0.8237 * N := by
        have : b ≤ 0.8237 := by linarith
        rw [hbdef, div_le_iff₀ hNpos] at this; linarith
      have hbl : 0.6236 * N ≤ N - K := by
        have : 0.6236 ≤ b := by linarith
        rw [hbdef, le_div_iff₀ hNpos] at this; linarith
      have hS : √((N - K) / (K * (N - K - K))) ≤ 5 / √N := by
        rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 5)]
        apply Real.sqrt_le_sqrt
        rw [div_le_div_iff₀ hYZ hNpos]
        have hK' : 0.17 * N ≤ K := by linarith
        have hZ' : 0.24 * N ≤ N - K - K := by linarith
        nlinarith [mul_le_mul hK' hZ' (by linarith) (by linarith)]
      have hE1 : Real.exp (-(N * δ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg δ]
      calc √((N - K) / (K * (N - K - K))) * Real.exp (-(N * δ ^ 2))
          ≤ (5 / √N) * 1 := by
            apply mul_le_mul hS hE1 (Real.exp_pos _).le (by positivity)
        _ ≤ 37 / √N := by rw [mul_one]; gcongr; norm_num
    · have hS : √((N - K) / (K * (N - K - K))) ≤ √N := by
        apply Real.sqrt_le_sqrt
        rw [div_le_iff₀ hYZ]
        nlinarith [mul_le_mul hK1 (by linarith : (1:ℝ) ≤ N - K - K) (by norm_num) (by linarith)]
      have hd2 : 0.01 ≤ δ ^ 2 := by
        have : (0.1 : ℝ) ^ 2 ≤ |δ| ^ 2 := pow_le_pow_left₀ (by norm_num) hd.le 2
        rw [sq_abs] at this; linarith
      have hE1 : Real.exp (-(N * δ ^ 2)) ≤ Real.exp (-(N / 100)) := by
        apply Real.exp_le_exp.2; nlinarith
      have hm := mul_exp_neg_le (N := N)
      have hsq : √N * √N = N := Real.mul_self_sqrt hNpos.le
      calc √((N - K) / (K * (N - K - K))) * Real.exp (-(N * δ ^ 2))
          ≤ √N * Real.exp (-(N / 100)) :=
            mul_le_mul hS hE1 (Real.exp_pos _).le hsN.le
        _ ≤ 37 / √N := by
            rw [le_div_iff₀ hsN]
            calc √N * Real.exp (-(N / 100)) * √N = (√N * √N) * Real.exp (-(N / 100)) := by
                  ring
              _ = N * Real.exp (-(N / 100)) := by rw [hsq]
              _ ≤ 37 := hm
  calc (((n - k).choose k : ℕ) : ℝ)
      ≤ 0.5 * √((N - K) / (K * (N - K - K))) * Real.exp (N * En b) := hup
    _ ≤ 0.5 * √((N - K) / (K * (N - K - K))) * (phi ^ n * Real.exp (-(N * δ ^ 2))) := by
        gcongr
    _ = 0.5 * phi ^ n * (√((N - K) / (K * (N - K - K))) * Real.exp (-(N * δ ^ 2))) := by ring
    _ ≤ 0.5 * phi ^ n * (37 / √N) := by
        gcongr
        exact mul_nonneg (by norm_num) (pow_nonneg phi_pos.le n)
    _ ≤ 19 * phi ^ n / √N := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hsN]
        nlinarith [pow_pos phi_pos n]

/-- **(E5)** Lower bound for the largest row-order boundary size: for every `n ≥ 1` there is
`k` with `2k ≤ n` and `C(n-k, k) ≥ (1/80) φⁿ/√n`. -/
theorem exists_choose_sub_ge_phi {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, 2 * k ≤ n ∧ (1 / 80) * phi ^ n / √n ≤ (((n - k).choose k : ℕ) : ℝ) := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsN1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hN1
  rcases lt_or_ge n 10 with hsmall | hbig
  · refine ⟨0, by omega, ?_⟩
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
    have h1 : phi ^ n ≤ (1.62 : ℝ) ^ n := pow_le_pow_left₀ phi_pos.le phi_lt.le n
    have h2 : (1.62 : ℝ) ^ n ≤ 1.62 ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : phi ^ n / √n ≤ phi ^ n := div_le_self (pow_nonneg phi_pos.le n) hsN1
    rw [mul_div_assoc]
    norm_num at h2
    linarith
  have hN : (10 : ℝ) ≤ n := by exact_mod_cast hbig
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  rw [← hNdef] at hN ⊢
  have hNpos : 0 < N := by linarith
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  have hbs1 := bstar_gt
  have hbs2 := bstar_lt
  have ha1 : 0.2763 < astar := by unfold astar; linarith
  have ha2 : astar < 0.2764 := by unfold astar; linarith
  have haN1 : 0.2763 * N ≤ astar * N := by nlinarith
  have haN2 : astar * N ≤ 0.2764 * N := by nlinarith
  have hbN : bstar * N = N - astar * N := by unfold astar; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊astar * N⌋₊ := ⟨_, rfl⟩
  have hK1 : (k : ℝ) ≤ astar * N := hk ▸ Nat.floor_le (by nlinarith)
  have hK2 : astar * N < k + 1 := hk ▸ Nat.lt_floor_add_one _
  have h2k : 2 * k ≤ n := by
    have : 2 * (k : ℝ) ≤ n := by rw [← hNdef]; linarith
    exact_mod_cast this
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkx : k < n - k := by
    have : 2 * (k : ℝ) < n := by rw [← hNdef]; linarith
    have : 2 * k < n := by exact_mod_cast this
    omega
  refine ⟨k, h2k, ?_⟩
  have hcast : ((n - k : ℕ) : ℝ) = N - k := by rw [Nat.cast_sub (by omega), hNdef]
  obtain ⟨hlow, -⟩ := choose_bounds_num hk0 hkx
  rw [hcast] at hlow
  refine le_trans ?_ hlow
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = k := ⟨_, rfl⟩
  rw [← hKdef] at hK1 hK2 ⊢
  have hcenter : Gent (bstar * N) (astar * N) = N * Real.logb 2 phi := by
    rw [Gent_smul hNpos, ← Ef_bstar]; rfl
  have hlip := Gent_lipschitz_two (x := N - K) (y := K) (x' := bstar * N) (y' := astar * N)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hcenter] at hlip
  have hdx : |N - K - bstar * N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdy : |K - astar * N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hG := abs_le.1 (hlip.trans
    (by linarith : 2 * (|N - K - bstar * N| + |K - astar * N|) ≤ 4))
  have hP : phi ^ n / 16 ≤ (2 : ℝ) ^ Gent (N - K) K := by
    have e : (2 : ℝ) ^ (N * Real.logb 2 phi) = phi ^ n := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) phi_pos,
        hNdef, Real.rpow_natCast]
    rw [← e, ← two_rpow_sub_four]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hYZ : 0 < K * (N - K - K) := by nlinarith
  have hS : 1 / √N ≤ √((N - K) / (K * (N - K - K))) := by
    rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 1)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hNpos hYZ]
    nlinarith [mul_le_mul (by linarith : K ≤ N) (by linarith : N - K - K ≤ N - K)
      (by linarith) (by linarith)]
  have hpos : 0 < phi ^ n := pow_pos phi_pos n
  calc 1 / 80 * phi ^ n / √N = (1 / 80) * (phi ^ n / √N) := by ring
    _ ≤ 0.01875 * (phi ^ n / √N) := by gcongr; norm_num
    _ = 0.3 * (1 / √N) * (phi ^ n / 16) := by ring
    _ ≤ _ := by gcongr

/-- **(E1), paper form.** For naturals `x ∈ [n/4, n]` and `0.1 x ≤ y ≤ 0.51 x` (with `x > 0`):
`2^{G(x,y)}/(4√n) ≤ C(x,y) ≤ 8 · 2^{G(x,y)}/√n`, `G(x,y) = x Hb(y/x)`. -/
theorem choose_bounds_paper {n x y : ℕ} (hx0 : 0 < x) (hxn : x ≤ n) (hnx : n ≤ 4 * x)
    (hy1 : 0.1 * (x : ℝ) ≤ y) (hy2 : (y : ℝ) ≤ 0.51 * x) :
    (2 : ℝ) ^ Gent x y / (4 * √n) ≤ ((x.choose y : ℕ) : ℝ) ∧
      ((x.choose y : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ Gent x y / √n := by
  have hX : (0 : ℝ) < x := by exact_mod_cast hx0
  have hXn : (x : ℝ) ≤ n := by exact_mod_cast hxn
  have hnX : (n : ℝ) ≤ 4 * x := by exact_mod_cast hnx
  have hNpos : (0 : ℝ) < n := by linarith
  have hsN : 0 < √(n : ℝ) := Real.sqrt_pos.2 hNpos
  have hy0 : 0 < y := by
    have : (0 : ℝ) < y := by linarith
    exact_mod_cast this
  have hyx : y < x := by
    have : (y : ℝ) < x := by linarith
    exact_mod_cast this
  obtain ⟨hlow, hup⟩ := choose_bounds_num hy0 hyx
  have hYZ : 0 < (y : ℝ) * ((x : ℝ) - y) := by
    have : (0:ℝ) < y := by linarith
    nlinarith
  have hpos : 0 < (2 : ℝ) ^ Gent x y := Real.rpow_pos_of_pos two_pos _
  constructor
  · refine le_trans ?_ hlow
    have hS : 1 / √(n : ℝ) ≤ √((x : ℝ) / (y * ((x : ℝ) - y))) := by
      rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 1)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hNpos hYZ]
      nlinarith [mul_le_mul (by linarith : (y : ℝ) ≤ n) (by linarith : (x : ℝ) - y ≤ x)
        (by linarith) (by linarith)]
    calc (2 : ℝ) ^ Gent x y / (4 * √n) = (1 / 4) * ((2 : ℝ) ^ Gent x y / √n) := by
          field_simp
      _ ≤ 0.3 * ((2 : ℝ) ^ Gent x y / √n) := by gcongr; norm_num
      _ = 0.3 * (1 / √n) * (2 : ℝ) ^ Gent x y := by ring
      _ ≤ _ := by gcongr
  · refine hup.trans ?_
    have hS : √((x : ℝ) / (y * ((x : ℝ) - y))) ≤ 10 / √n := by
      rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 10)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hYZ hNpos]
      nlinarith [mul_le_mul hy1 (by linarith : 0.49 * (x : ℝ) ≤ x - y) (by positivity)
        (by linarith)]
    calc 0.5 * √((x : ℝ) / (y * ((x : ℝ) - y))) * (2 : ℝ) ^ Gent x y
        ≤ 0.5 * (10 / √n) * (2 : ℝ) ^ Gent x y := by gcongr
      _ = 5 * ((2 : ℝ) ^ Gent x y / √n) := by ring
      _ ≤ 8 * ((2 : ℝ) ^ Gent x y / √n) := by gcongr; norm_num
      _ = 8 * (2 : ℝ) ^ Gent x y / √n := by ring

end DetOrbit
