import EntGenBasic

/-!
# Lemma 22 (energy fiber bound) and Lemma 23 (heavy list)

The ambient space is `Cube m`. A coset `x0 + H` is parametrized by `s ↦ x0 + inc H s`,
`s : Cube (dim H)`. The frequency classes (cosets of `K' = perp H`) are indexed by
`c : Cube (dim H)`, the class of `ξ` being `tr (inc H) ξ`; the fibers (cosets of `H`, the answers on
a basis of `K'`) are indexed by `b : Cube (dim (perp H))`, the fiber of `y` being
`fb H y = tr (inc (perp H)) y`.

* `coef`, `psi`, `qmass`: `ψ_c(z) = ∑_{ξ ∈ c} ĝ(ξ) χ_ξ(z)` and `q(c) = ∑_{ξ ∈ c} ĝ(ξ)²` with the
  normalized coefficient `ĝ = walsh g / 2^m`.
* `psi_expand`: `g(z + t) = ∑_c χ_c(t) ψ_c(z)` for `t ∈ H` (the factorization `Φ Ψ`).
* `psi_orth`: the translates `z ↦ ψ_c(x0 + z)` are orthogonal with squared norms `2^m q(c)`.
* `energy_rank` (**Lemma 22**, (energy)): the rank of `(g(x + y))_{x ∈ x0 + H, y ∈ Y'}` is at
  least `∑_c ∑_{y ∈ Y'} ψ_c(x0 + y)² / (2^m q(c))`.
* `psi_sq_eq_pb`, `pb_sum`, `qmass_eq_pb`: `p_b(c) = ψ_c(x0 + y)²` depends only on the fiber,
  `∑_c p_b(c) = 1` for sign labels, and `q(c) = 2^{-u} ∑_b p_b(c)` (the fiber form (energyfib)).
* `heavy_list` (**Lemma 23**, (heavyent)).
-/

namespace AffineCoverRank.Flats
open Finset Real Matrix
noncomputable section

variable {m : ℕ}

/-- The normalized coefficient of `ξ` if `ξ` lies in the class `c`, and zero otherwise. -/
def coef (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) (ξ : Cube m) : ℝ :=
  if tr (inc H) ξ = c then walsh g ξ / 2 ^ m else 0

/-- `ψ_c(z) = ∑_{ξ ∈ c} ĝ(ξ) χ_ξ(z)`. -/
def psi (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) (z : Cube m) : ℝ :=
  ∑ ξ, coef g H c ξ * chi ξ z

/-- `q(c) = ∑_{ξ ∈ c} ĝ(ξ)²`. -/
def qmass (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) : ℝ :=
  ∑ ξ, coef g H c ξ ^ 2

lemma qmass_nonneg (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) : 0 ≤ qmass g H c :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- A real matrix with a nonzero entry has rank at least one. -/
lemma one_le_rank_of_ne {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) {i : α} {j : β}
    (h : M i j ≠ 0) : 1 ≤ M.rank := by
  classical
  let A : Matrix Unit Unit ℝ := M.submatrix (fun _ => i) (fun _ => j)
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    exact IsUnit.mk0 _ h
  have := Matrix.rank_submatrix_le M (fun _ : Unit => i) (fun _ : Unit => j)
  rw [show M.submatrix (fun _ : Unit => i) (fun _ : Unit => j) = A from rfl,
    Matrix.rank_of_isUnit A hA] at this
  simpa using this

lemma psi_expand (g : Cube m → ℝ) (H : Space m) (z : Cube m) (s : Cube (dim H)) :
    g (z + inc H s) = ∑ c, chi c s * psi g H c z := by
  have inv := walsh_inversion g (z + inc H s)
  have e : ∑ c, chi c s * psi g H c z =
      ∑ ξ, walsh g ξ / 2 ^ m * chi ξ z * chi (tr (inc H) ξ) s := by
    simp only [psi, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ξ _ => ?_
    rw [sum_eq_single (tr (inc H) ξ)]
    · rw [coef, ite_eq_left rfl]; ring
    · intro c _ hc
      rw [coef, ite_eq_right (Ne.symm hc)]; ring
    · simp
  rw [e]
  have h2 : ∀ ξ, walsh g ξ / 2 ^ m * chi ξ z * chi (tr (inc H) ξ) s =
      walsh g ξ * chi ξ (z + inc H s) / 2 ^ m := fun ξ => by
    rw [chi_add_right, chi_inc]; ring
  simp_rw [h2]
  rw [← sum_div, inv]
  field_simp

lemma coef_mul_ne (g : Cube m → ℝ) (H : Space m) {c c' : Cube (dim H)} (h : c ≠ c')
    (ξ : Cube m) : coef g H c ξ * coef g H c' ξ = 0 := by
  unfold coef
  by_cases h1 : tr (inc H) ξ = c
  · have h2 : ¬ tr (inc H) ξ = c' := fun h2 => h (h1.symm.trans h2)
    simp [h2]
  · simp [h1]

lemma psi_orth (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (c c' : Cube (dim H)) :
    ∑ z, psi g H c (x0 + z) * psi g H c' (x0 + z) =
      if c = c' then 2 ^ m * qmass g H c else 0 := by
  have t := sum_translate (fun z => psi g H c z * psi g H c' z) x0
  rw [t]
  simp only [psi]
  rw [parseval_bilin]
  split_ifs with h
  · subst h; simp [qmass, sq]
  · simp [coef_mul_ne g H h]

lemma psi_inc (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) (z : Cube m)
    (s : Cube (dim H)) : psi g H c (z + inc H s) = chi c s * psi g H c z := by
  simp only [psi, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [chi_add_right, chi_inc]
  unfold coef
  split_ifs with h
  · rw [h]; ring
  · simp

lemma psi_sq_shift (g : Cube m → ℝ) (H : Space m) (c : Cube (dim H)) (z h : Cube m)
    (hh : h ∈ H) : psi g H c (z + h) ^ 2 = psi g H c z ^ 2 := by
  rw [← inc_range H] at hh
  obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hh
  rw [psi_inc, mul_pow, sq (chi c s), chi_mul_self, one_mul]

lemma psi_sq_sum {g : Cube m → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (H : Space m) (z : Cube m) :
    ∑ c, psi g H c z ^ 2 = 1 := by
  have p := parseval (fun c => psi g H c z)
  have e : ∀ s, ∑ c, psi g H c z * chi c s = g (z + inc H s) := fun s => by
    rw [psi_expand g H z s]; exact sum_congr rfl fun c _ => mul_comm _ _
  simp_rw [e] at p
  rw [sign_sq_sum (g := fun s => g (z + inc H s)) (fun s => bit _)] at p
  have hp : (0 : ℝ) < 2 ^ dim H := by positivity
  have := mul_left_cancel₀ hp.ne' (p.symm.trans (mul_one _).symm)
  exact this

lemma qmass_eq_law {g : Cube m → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (H : Space m)
    (c : Cube (dim H)) :
    qmass g H c = ∑ ξ ∈ univ.filter (fun ξ => tr (inc H) ξ = c), spectralLaw g ξ := by
  rw [sum_filter, qmass]
  refine sum_congr rfl fun ξ _ => ?_
  unfold coef
  split_ifs
  · rw [sign_law bit]
  · simp

lemma qmass_sum {g : Cube m → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (H : Space m) :
    ∑ c, qmass g H c = 1 := by
  simp_rw [qmass_eq_law bit]
  rw [sum_fiberwise univ (tr (inc H)) (spectralLaw g), sign_law_sum bit]

/-! ## Fibers -/

/-- The fiber of `y`: its answers on a basis of `perp H`. -/
def fb (H : Space m) (y : Cube m) : Cube (dim (perp H)) := tr (inc (perp H)) y

lemma fb_eq_iff (H : Space m) (y y' : Cube m) : fb H y = fb H y' ↔ y + y' ∈ H := by
  unfold fb
  rw [tr_eq_iff, perp_perp]

lemma fb_fiber_card (H : Space m) (b : Cube (dim (perp H))) :
    (univ.filter fun y => fb H y = b).card = 2 ^ dim H := by
  unfold fb
  rw [tr_fiber_card, perp_perp]

/-- `p_b(c)`, the mean of `ψ_c(x0 + y)²` over the fiber `b`. -/
def pb (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (b : Cube (dim (perp H)))
    (c : Cube (dim H)) : ℝ :=
  (∑ y ∈ univ.filter (fun y => fb H y = b), psi g H c (x0 + y) ^ 2) / 2 ^ dim H

lemma pb_nonneg (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (b : Cube (dim (perp H)))
    (c : Cube (dim H)) : 0 ≤ pb g H x0 b c :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma psi_sq_eq_pb (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (c : Cube (dim H))
    (y : Cube m) : psi g H c (x0 + y) ^ 2 = pb g H x0 (fb H y) c := by
  unfold pb
  have h : ∀ y' ∈ univ.filter (fun y' => fb H y' = fb H y),
      psi g H c (x0 + y') ^ 2 = psi g H c (x0 + y) ^ 2 := by
    intro y' hy'
    have hh : y + y' ∈ H := (fb_eq_iff H y y').mp (mem_filter.mp hy').2.symm
    have e : x0 + y' = (x0 + y) + (y + y') := by
      rw [add_assoc, ← add_assoc y y y', add_self_cube, zero_add]
    rw [e, psi_sq_shift g H c _ _ hh]
  rw [sum_congr rfl h, sum_const, fb_fiber_card, nsmul_eq_mul]
  push_cast
  field_simp

lemma pb_sum {g : Cube m → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (H : Space m) (x0 : Cube m)
    (b : Cube (dim (perp H))) : ∑ c, pb g H x0 b c = 1 := by
  unfold pb
  rw [← sum_div, sum_comm]
  simp_rw [psi_sq_sum bit]
  rw [sum_const, fb_fiber_card, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (by positivity)

lemma qmass_eq_pb (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (c : Cube (dim H)) :
    qmass g H c = (∑ b, pb g H x0 b c) / 2 ^ dim (perp H) := by
  have o := psi_orth g H x0 c c
  rw [ite_eq_left rfl] at o
  have e : ∑ z, psi g H c (x0 + z) * psi g H c (x0 + z) =
      2 ^ dim H * ∑ b, pb g H x0 b c := by
    simp_rw [← sq, psi_sq_eq_pb]
    rw [← sum_fiberwise' univ (fb H) (fun b => pb g H x0 b c), mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_const, fb_fiber_card, nsmul_eq_mul]
    push_cast; ring
  rw [e] at o
  have hm : (2 : ℝ) ^ m = 2 ^ dim H * 2 ^ dim (perp H) := by
    rw [← pow_add, dim_perp H]
  rw [hm] at o
  have h1 : (0 : ℝ) < 2 ^ dim H := by positivity
  have h2 : (0 : ℝ) < 2 ^ dim (perp H) := by positivity
  rw [eq_div_iff h2.ne']
  have := mul_left_cancel₀ h1.ne' (o.trans (mul_assoc _ _ _))
  rw [this]; ring

/-! ## Lemma 22 -/

/-- **Lemma 22 (energy fiber bound), inequality (energy).** The rank of
`(g(x + y))_{x ∈ x0 + H, y ∈ Y'}` is at least `∑_c ∑_{y ∈ Y'} ψ_c(x0 + y)² / (2^m q(c))`
(terms with `q(c) = 0` vanish). -/
theorem energy_rank (g : Cube m → ℝ) (H : Space m) (x0 : Cube m) (Y' : Finset (Cube m)) :
    ∑ c, (∑ y ∈ Y', psi g H c (x0 + y) ^ 2) / (2 ^ m * qmass g H c) ≤
      ((Matrix.of fun (s : Cube (dim H)) (y : Y') => g (x0 + inc H s + y.1)).rank : ℝ) := by
  classical
  set M := Matrix.of fun (s : Cube (dim H)) (y : Y') => g (x0 + inc H s + y.1) with hMdef
  let Φ : Matrix (Cube (dim H)) (Cube (dim H)) ℝ := Matrix.of fun s c => chi c s
  let Ψ : Matrix (Cube (dim H)) Y' ℝ := Matrix.of fun c y => psi g H c (x0 + y.1)
  have hM : M = Φ * Ψ := by
    ext s y
    simp only [M, Φ, Ψ, Matrix.mul_apply, Matrix.of_apply]
    rw [← psi_expand]
    congr 1
    rw [add_assoc, add_comm (inc H s), ← add_assoc]
  have hΦ : IsUnit Φ.det := by
    apply Matrix.isUnit_det_of_right_inverse (B := ((2 : ℝ) ^ dim H)⁻¹ • Φ)
    ext s s'
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    have e : ∀ c, Φ s c * Φ c s' = chi (s + s') c := fun c => by
      simp only [Φ, Matrix.of_apply]
      rw [chi_comm c s, chi_add_left]
    simp_rw [e, sum_chi, cube_add_eq_zero]
    split_ifs
    · field_simp
    · simp
  have hrank : M.rank = Ψ.rank := by
    rw [hM]; exact Matrix.rank_mul_eq_right_of_isUnit_det Φ Ψ hΦ
  let ι := {c : Cube (dim H) // 0 < qmass g H c}
  let φ : ι → Cube m → ℝ := fun c z =>
    psi g H c.1 (x0 + z) / Real.sqrt (2 ^ m * qmass g H c.1)
  have hφ : ∀ c c' : ι, ∑ z, φ c z * φ c' z = if c = c' then 1 else 0 := by
    intro c c'
    have e : ∑ z, φ c z * φ c' z =
        (∑ z, psi g H c.1 (x0 + z) * psi g H c'.1 (x0 + z)) /
          (Real.sqrt (2 ^ m * qmass g H c.1) * Real.sqrt (2 ^ m * qmass g H c'.1)) := by
      rw [sum_div]
      refine sum_congr rfl fun z _ => ?_
      simp only [φ]
      rw [div_mul_div_comm]
    rw [e, psi_orth]
    by_cases h : c = c'
    · subst h
      have hq := c.2
      rw [ite_eq_left rfl, ite_eq_left rfl,
        Real.mul_self_sqrt (by positivity), div_self (by positivity)]
    · have h' : c.1 ≠ c'.1 := fun e => h (Subtype.ext e)
      rw [ite_eq_right h', ite_eq_right h, zero_div]
  have hor := orthonormal_restrict_rank φ hφ Y'
  have hsub : (Matrix.of fun (c : ι) (y : Y') => φ c y.1).rank ≤ Ψ.rank := by
    have e : (Matrix.of fun (c : ι) (y : Y') => φ c y.1) =
        (Matrix.diagonal (fun c : ι => (Real.sqrt (2 ^ m * qmass g H c.1))⁻¹) : Matrix ι ι ℝ) *
          (Ψ.submatrix (Subtype.val : ι → Cube (dim H)) id : Matrix ι Y' ℝ) := by
      ext c y
      change φ c y.1 = _
      rw [Matrix.diagonal_mul]
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id, φ, Ψ]
      rw [div_eq_inv_mul]
    rw [e]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _)
  have hl : ∑ c, (∑ y ∈ Y', psi g H c (x0 + y) ^ 2) / (2 ^ m * qmass g H c) =
      ∑ c : ι, ∑ y ∈ Y', φ c y ^ 2 := by
    have h0 : ∀ c, c ∉ univ.filter (fun c => 0 < qmass g H c) →
        (∑ y ∈ Y', psi g H c (x0 + y) ^ 2) / (2 ^ m * qmass g H c) = 0 := by
      intro c hc
      have hq : qmass g H c = 0 := by
        simp only [mem_filter, mem_univ, true_and, not_lt] at hc
        exact le_antisymm hc (qmass_nonneg g H c)
      rw [hq, mul_zero, div_zero]
    rw [← sum_subset (subset_univ _) (fun c _ hc => h0 c hc)]
    rw [sum_subtype (univ.filter fun c => 0 < qmass g H c) (p := fun c => 0 < qmass g H c)
      (by simp)]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    simp only [φ]
    rw [div_pow, Real.sq_sqrt (by have := c.2; positivity)]
  rw [hl, hrank]
  exact hor.trans (by exact_mod_cast hsub)

/-! ## Lemma 23 -/

/-- **Lemma 23 (heavy list), inequality (heavyent).** For a sign label `g` on `Cube m`, a coset
`x0 + H` with `u = dim (perp H)`, a nonempty column set `Y'` of density `β' = |Y'|/2^m`,
`r' ≥` the rank of the table, `η ∈ (0,1]` and `ε` at least the fraction of the `2^u` fibers that
are not heavy (`|Y' ∩ F_b| < |Y'|/(2·2^u)`):
`H(p) ≤ 1 + u + log₂(2r'/(η β')) + (ε + η) log₂ sp(g)`. -/
theorem heavy_list {g : Cube m → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (H : Space m) (x0 : Cube m)
    (Y' : Finset (Cube m)) (hY : Y'.Nonempty) {r' η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hr : ((Matrix.of fun (s : Cube (dim H)) (y : Y') => g (x0 + inc H s + y.1)).rank : ℝ) ≤ r')
    (hε : ((univ.filter fun b : Cube (dim (perp H)) =>
        ((Y'.filter fun y => fb H y = b).card : ℝ) < Y'.card / (2 * 2 ^ dim (perp H))).card : ℝ)
        ≤ ε * 2 ^ dim (perp H)) :
    spectralEntropy g ≤ 1 + dim (perp H) + logb 2 (2 * r' / (η * (Y'.card / 2 ^ m))) +
      (ε + η) * logb 2 (sp g) := by
  classical
  set u := dim (perp H) with hu
  set M := Matrix.of fun (s : Cube (dim H)) (y : Y') => g (x0 + inc H s + y.1) with hMdef
  set β : ℝ := Y'.card / 2 ^ m with hβdef
  set Q : ℝ := 2 ^ u with hQdef
  have hQ : 0 < Q := by positivity
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hβ : 0 < β := by have := hY.card_pos; positivity
  have hβ1 : β ≤ 1 := by
    rw [hβdef, div_le_one (by positivity), ← card_cube]
    exact_mod_cast card_le_univ Y'
  have hr1 : 1 ≤ r' := by
    obtain ⟨y, hy⟩ := hY
    have hne : M 0 ⟨y, hy⟩ ≠ 0 := by
      simp only [M, Matrix.of_apply]
      rcases bit (x0 + inc H 0 + y) with h | h <;> rw [h] <;> norm_num
    exact le_trans (by exact_mod_cast one_le_rank_of_ne M hne) hr
  have hr0 : 0 < r' := by linarith
  let cnt : Cube u → ℝ := fun b => ((Y'.filter fun y => fb H y = b).card : ℝ)
  let yb : Cube u → ℝ := fun b => cnt b / 2 ^ m
  let p := pb g H x0
  let q := qmass g H
  -- the energy bound in fiber form (energyfib)
  have hE : ∑ b ∈ univ, yb b * ∑ c ∈ univ, p b c / q c ≤ r' := by
    have e := energy_rank g H x0 Y'
    have e2 : ∀ c, ∑ y ∈ Y', psi g H c (x0 + y) ^ 2 = ∑ b, cnt b * p b c := by
      intro c
      simp_rw [psi_sq_eq_pb]
      rw [← sum_fiberwise' Y' (fb H) (fun b => pb g H x0 b c)]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_const, nsmul_eq_mul]
    have e3 : ∑ c, (∑ y ∈ Y', psi g H c (x0 + y) ^ 2) / (2 ^ m * q c) =
        ∑ b, yb b * ∑ c, p b c / q c := by
      simp_rw [e2, mul_sum, sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      simp only [yb]
      rw [div_mul_div_comm]
    rw [← e3]
    exact e.trans hr
  let heavy := univ.filter fun b : Cube u => (Y'.card : ℝ) / (2 * 2 ^ u) ≤ cnt b
  have hheavy : ∀ b ∈ heavy, β / (2 * Q) ≤ yb b := by
    intro b hb
    have hb' := (mem_filter.mp hb).2
    simp only [yb, hβdef, hQdef]
    rw [div_div, mul_comm ((2 : ℝ) ^ m), ← div_div]
    exact div_le_div_of_nonneg_right hb' (by positivity)
  have hH := heavy_energy (I := univ) (B := univ) (heavy := heavy) (subset_univ _) yb p q hβ hQ
    (fun b _ => by positivity) (fun b _ c _ => pb_nonneg g H x0 b c)
    (fun c _ => qmass_nonneg g H c) hheavy hE
  let qh : Cube (dim H) → ℝ := fun c => Q⁻¹ * ∑ b ∈ heavy, p b c
  have hqh0 : ∀ c ∈ (univ : Finset (Cube (dim H))), 0 ≤ qh c := fun c _ =>
    mul_nonneg (by positivity) (sum_nonneg fun b _ => pb_nonneg g H x0 b c)
  have hle : ∀ c ∈ (univ : Finset (Cube (dim H))), qh c ≤ q c := by
    intro c _
    simp only [qh, q]
    rw [qmass_eq_pb g H x0 c, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun b _ _ => pb_nonneg g H x0 b c)) (by positivity)
  have hqsum : 1 - ε ≤ ∑ c, qh c := by
    have e : ∑ c, qh c = Q⁻¹ * heavy.card := by
      simp only [qh]
      rw [← mul_sum, sum_comm]
      simp_rw [p, pb_sum bit]
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [e]
    have hsplit := card_filter_add_card_filter_not
      (s := (univ : Finset (Cube u))) (fun b : Cube u => (Y'.card : ℝ) / (2 * 2 ^ u) ≤ cnt b)
    have hneg : (univ.filter fun b : Cube u => ¬ (Y'.card : ℝ) / (2 * 2 ^ u) ≤ cnt b) =
        univ.filter fun b : Cube u =>
          ((Y'.filter fun y => fb H y = b).card : ℝ) < Y'.card / (2 * 2 ^ u) := by
      ext b; simp [cnt]
    rw [hneg, card_univ] at hsplit
    have hcard : (Fintype.card (Cube u) : ℝ) = Q := card_cube
    have hc : (heavy.card : ℝ) + ((univ.filter fun b : Cube u =>
        ((Y'.filter fun y => fb H y = b).card : ℝ) < Y'.card / (2 * 2 ^ u)).card : ℝ) = Q := by
      rw [← hcard, ← Nat.cast_add, ← hsplit]
    have : Q - ε * Q ≤ heavy.card := by linarith
    rw [le_inv_mul_iff₀ hQ]
    linarith
  -- the heavy list
  set θ : ℝ := η * β / (2 * r') with hθdef
  have hθ : 0 < θ := by positivity
  have hθR : θ * (2 * r' / β) = η := by rw [hθdef]; field_simp
  have hmass := heavy_mass univ q qh hqh0 hle hθ hH
  rw [hθR] at hmass
  have hqs : ∑ c, q c = 1 := qmass_sum bit H
  have hcardΛ := heavy_card univ q (fun c _ => qmass_nonneg g H c) hqs.le hθ
  set Λ := univ.filter fun c => θ ≤ q c with hΛ
  let A := univ.filter fun ξ : Cube m => θ ≤ q (tr (inc H) ξ)
  have hmaps : ∀ ξ ∈ A, tr (inc H) ξ ∈ Λ := fun ξ hξ => by
    simp only [A, mem_filter, mem_univ, true_and] at hξ
    simp [hΛ, hξ]
  have hfib : ∀ c ∈ Λ, A.filter (fun ξ => tr (inc H) ξ = c) =
      univ.filter (fun ξ => tr (inc H) ξ = c) := by
    intro c hc
    ext ξ
    simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; rw [h]; exact ⟨(mem_filter.mp hc).2, rfl⟩
  have hAcard : (A.card : ℝ) = Λ.card * Q := by
    rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl fun c hc => by rw [hfib c hc],
      sum_congr rfl fun c _ => tr_fiber_card H c, sum_const, smul_eq_mul]
    push_cast
    rfl
  have hPA : ∑ ξ ∈ A, spectralLaw g ξ = ∑ c ∈ Λ, q c := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun c hc => ?_
    rw [hfib c hc]
    exact (qmass_eq_law bit H c).symm
  have hsplit := entropy_split (spectralLaw g) (law_nonneg g) (sign_law_sum bit) A (wsupp g)
    (fun ξ hξ => by
      simp only [wsupp, mem_filter, mem_univ, true_and]
      intro h0; apply hξ; simp [spectralLaw, h0])
  -- bounding the pieces
  have hX : 2 ≤ 2 * r' / (η * β) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hη1 hβ1 hβ.le zero_le_one]
  have hmax : max (A.card : ℝ) 1 ≤ Q * (2 * r' / (η * β)) := by
    apply max_le
    · rw [hAcard, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hQ.le
      refine hcardΛ.trans (le_of_eq ?_)
      rw [hθdef]; field_simp
    · nlinarith
  have hlog : logb 2 (max (A.card : ℝ) 1) ≤ u + logb 2 (2 * r' / (η * β)) := by
    refine (logb_le_logb_of_le (by norm_num) (by positivity) hmax).trans (le_of_eq ?_)
    rw [logb_mul hQ.ne' (by positivity), hQdef, logb_pow, logb_self_eq_one (by norm_num),
      mul_one]
  have hsp : 0 ≤ logb 2 (sp g) := by
    apply logb_nonneg (by norm_num)
    have : sp g ≠ 0 := fun e => sign_ne_zero bit (zero_of_sp e)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hmiss : 1 - ∑ ξ ∈ A, spectralLaw g ξ ≤ ε + η := by
    rw [hPA]; linarith
  have h3 := mul_le_mul_of_nonneg_right hmiss hsp
  have hspe : ((wsupp g).card : ℝ) = sp g := rfl
  rw [hspe] at hsplit
  unfold spectralEntropy
  linarith

end
end AffineCoverRank.Flats
