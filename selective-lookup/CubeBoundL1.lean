module

public import CubeBound

/-!
# The tilt bound and the cube bound under an `L¹` hypothesis on the pooled row law

`tilt_bound` and `cube_corr_le` assume that the pooled row law is pointwise at
most `(1 + δ)` times uniform. Here that hypothesis is replaced.

* `tilt_bound_exp`: the tilt bound under a bound on the exponential sum
  `∑ a, exp (-2 * lam * (M / k) * ∑ i, p i a)`.
* `exp_sum_le_of_l1`: the exponential sum in terms of the `L¹` distance of the
  pooled row law from uniform.
* `tilt_bound_l1`: the tilt bound under the `L¹` hypothesis.
* `CubeBound.corr_le_of_family_l1`, `cube_corr_le_l1`: the analogues of
  `CubeBound.corr_le_of_family` and `cube_corr_le`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

/-- **The tilt bound, exponential-sum form.** As `tilt_bound_rowCorr`, with the
pointwise hypothesis on the pooled row law replaced by a bound `M * g` on the
exponential sum. -/
theorem tilt_bound_exp {I A P : Type*} [Fintype I] [Fintype A] [Fintype P] [Nonempty I]
    [Nonempty A] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hsum : ∀ i, ∑ a, p i a = 1)
    {g : ℝ}
    (hG : ∑ a, Real.exp (-2 * (lam * (Fintype.card A / Fintype.card I) * ∑ i, p i a)) ≤
      Fintype.card A * g)
    (hD : D ≤ Fintype.card A * (Real.log 2 - g - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * Fintype.card A / Fintype.card I)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    rowCorr p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * m ^ Fintype.card I *
        Real.exp (2 * (Fintype.card I : ℝ) ^ 2 * Real.log 2 / (lam * m * Fintype.card A) *
          (1 + 2 / (lam * m))) := by
  unfold rowCorr
  have hk0' : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM0' : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set k : ℝ := (Fintype.card I : ℝ) with hk
  set M : ℝ := (Fintype.card A : ℝ) with hM
  have hc0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := Real.log 2 with hc
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = lam * m * M / k := ⟨_, rfl⟩
  have hθ4 : 4 ≤ θ := hθdef ▸ hθ
  have hθ0 : 0 < θ := by linarith
  -- the even exponent
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊θ / 2⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ θ / 2 := hn ▸ Nat.floor_le (by positivity)
  have hn2 : θ / 2 < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hq : 0 < 2 * n := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((2 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQ' : Q = 2 * (n : ℝ) := by rw [hQ]; push_cast; ring
  have hQθ : Q ≤ θ := by linarith
  have hQlow : θ - 2 ≤ Q := by linarith
  -- the tilt
  have hveq (a : A) : θ * ∑ i, p i a / m = lam * (M / k) * ∑ i, p i a := by
    rw [← sum_div, hθdef]
    field_simp
  have hLC (a : A) : Real.log (Real.cosh (θ * ∑ i, p i a / m)) ≤
      lam * (M / k) * ∑ i, p i a - c + Real.exp (-2 * (lam * (M / k) * ∑ i, p i a)) := by
    rw [hveq a]
    exact log_cosh_le _
  have hS : ∑ a, lam * (M / k) * ∑ i, p i a = lam * M := by
    rw [← mul_sum, sum_comm]
    simp only [hsum]
    rw [sum_const, card_univ, nsmul_eq_mul, ← hk]
    field_simp
  have hg0 : 0 ≤ g := by
    have h1 : 0 ≤ M * g := le_trans (sum_nonneg fun a _ => (Real.exp_pos _).le) hG
    by_contra h
    nlinarith [not_le.mp h]
  have hD' : (∑ a, Real.log (Real.cosh (θ * ∑ i, p i a / m))) ≤ θ * k - D := by
    calc
      _ ≤ ∑ a : A, (lam * (M / k) * ∑ i, p i a - c +
          Real.exp (-2 * (lam * (M / k) * ∑ i, p i a))) := sum_le_sum fun a _ => hLC a
      _ = lam * M - M * c + ∑ a : A, Real.exp (-2 * (lam * (M / k) * ∑ i, p i a)) := by
        rw [sum_add_distrib, sum_sub_distrib, hS, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ θ * k - D := by
        have h : θ * k = lam * m * M := by
          rw [hθdef]
          field_simp
        rw [h]
        linarith
  have main := partitionCorrelation_le_budget p hp domain predict selected owner hmem hpart hK
    hq (even_two_mul n) (fun _ => m) (fun _ => hm0) (fun a => θ * ∑ i, p i a / m)
    (hQ ▸ hQθ) (fun _ => rfl) hD'
  beta_reduce at main
  refine main.trans ?_
  rw [mul_assoc (K : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hQ]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * k ^ 2 * c / (lam * m * M) * (1 + 2 / (lam * m)) :=
    ⟨_, rfl⟩
  rw [← hE]
  -- the exponent
  have hE' : E = 2 * k * c / θ + 4 * M * c / θ ^ 2 := by
    rw [hE, hθdef]
    field_simp
    ring
  have hDM : D ≤ M * c := by
    have h1 : 0 ≤ M * g := mul_nonneg hM0'.le hg0
    have h2 : 0 ≤ M * (lam * (1 - m)) :=
      mul_nonneg hM0'.le (mul_nonneg hlam.le (by linarith))
    linarith
  have hexp : D + k * c + -Q * D / θ ≤ Q * E := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Q / θ := ⟨_, rfl⟩
    have hu1 : 1 / 2 ≤ u := by
      rw [hu, le_div_iff₀ hθ0]
      linarith
    have hu2 : 1 - u ≤ 2 / θ := by
      rw [hu, le_div_iff₀ hθ0]
      have : (1 - Q / θ) * θ = θ - Q := by field_simp
      rw [this]
      linarith
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 * M * c / θ := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have e1 : -Q * D / θ = -(u * D) := by rw [hu]; ring
    have e2 : Q * E = u * (2 * k * c) + u * w := by rw [hE', hu, hw]; ring
    have a1 : k * c ≤ u * (2 * k * c) := by
      have : 0 ≤ 2 * k * c := by positivity
      have h : 1 / 2 * (2 * k * c) ≤ u * (2 * k * c) := mul_le_mul_of_nonneg_right hu1 this
      linarith
    have a2 : D * (1 - u) ≤ D * (2 / θ) := mul_le_mul_of_nonneg_left hu2 hD0
    have a3 : D * (2 / θ) ≤ M * c * (2 / θ) := mul_le_mul_of_nonneg_right hDM (by positivity)
    have a4 : M * c * (2 / θ) = 1 / 2 * w := by rw [hw]; ring
    have a5 : 1 / 2 * w ≤ u * w := mul_le_mul_of_nonneg_right hu1 hw0
    rw [e1, e2]
    linarith
  -- the root
  have hZ0 : 0 ≤ m ^ Fintype.card I * Real.exp E := by positivity
  have hA0 : 0 ≤ (m ^ Fintype.card I) ^ (2 * n) := by positivity
  have hX : (Fintype.card P : ℝ) * ((∏ _i : I, m ^ (2 * n)) * 2 ^ Fintype.card I *
      Real.exp (-Q * D / θ)) ≤ (m ^ Fintype.card I * Real.exp E) ^ (2 * n) := by
    have e1 : (∏ _i : I, m ^ (2 * n)) = (m ^ Fintype.card I) ^ (2 * n) := by
      rw [prod_const, card_univ, ← pow_mul, ← pow_mul, mul_comm]
    have e2 : (2 : ℝ) ^ Fintype.card I = Real.exp (k * c) := by
      rw [hk, hc, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have e3 : (m ^ Fintype.card I * Real.exp E) ^ (2 * n) =
        (m ^ Fintype.card I) ^ (2 * n) * Real.exp (Q * E) := by
      rw [mul_pow, hQ, Real.exp_nat_mul]
    rw [e1, e2, e3]
    calc
      _ ≤ Real.exp D * ((m ^ Fintype.card I) ^ (2 * n) * Real.exp (k * c) *
          Real.exp (-Q * D / θ)) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (m ^ Fintype.card I) ^ (2 * n) * Real.exp (D + k * c + -Q * D / θ) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA0
  have hX0 : 0 ≤ (Fintype.card P : ℝ) * ((∏ _i : I, m ^ (2 * n)) * 2 ^ Fintype.card I *
      Real.exp (-Q * D / θ)) := by positivity
  calc
    _ ≤ ((m ^ Fintype.card I * Real.exp E) ^ (2 * n)) ^ (1 / Q) :=
      Real.rpow_le_rpow hX0 hX (by rw [hQ]; positivity)
    _ = _ := by
      rw [one_div, hQ]
      exact Real.pow_rpow_inv_natCast hZ0 (by omega)

/-- The exponential sum in terms of the `L¹` distance from uniform. A point `a`
with `s a < (1 - β) * k / M` contributes at least `β * k / M` to the `L¹` sum
and at most `1` to the exponential sum; every other point contributes at most
`exp (-2 * lam * (1 - β))`. -/
theorem exp_sum_le_of_l1 {A : Type*} [Fintype A] (s : A → ℝ) (hs : ∀ a, 0 ≤ s a)
    {k M lam β Γ : ℝ} (hk : 0 < k) (hM : 0 < M) (hcard : (Fintype.card A : ℝ) = M)
    (hlam : 0 < lam) (hβ : 0 < β) (hL1 : ∑ a, |s a - k / M| ≤ Γ * k) :
    ∑ a, Real.exp (-2 * (lam * (M / k) * s a)) ≤
      M * (Real.exp (-2 * lam * (1 - β)) + Γ / β) := by
  have hc0 : 0 ≤ M / (β * k) := div_nonneg hM.le (mul_pos hβ hk).le
  have hpt (a : A) : Real.exp (-2 * (lam * (M / k) * s a)) ≤
      Real.exp (-2 * lam * (1 - β)) + |s a - k / M| * (M / (β * k)) := by
    by_cases h : (1 - β) * (k / M) ≤ s a
    · have h1 : lam * (M / k) * ((1 - β) * (k / M)) ≤ lam * (M / k) * s a :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : lam * (M / k) * ((1 - β) * (k / M)) = lam * (1 - β) := by field_simp
      have h3 : Real.exp (-2 * (lam * (M / k) * s a)) ≤ Real.exp (-2 * lam * (1 - β)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : 0 ≤ |s a - k / M| * (M / (β * k)) := mul_nonneg (abs_nonneg _) hc0
      linarith
    · have h' := not_le.mp h
      have h3 : β * (k / M) ≤ |s a - k / M| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      have h4 : β * (k / M) * (M / (β * k)) = 1 := by field_simp
      have h5 := mul_le_mul_of_nonneg_right h3 hc0
      have h6 : Real.exp (-2 * (lam * (M / k) * s a)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have := mul_nonneg (mul_nonneg hlam.le (div_nonneg hM.le hk.le)) (hs a)
        linarith
      linarith [Real.exp_pos (-2 * lam * (1 - β))]
  calc
    _ ≤ ∑ a : A, (Real.exp (-2 * lam * (1 - β)) + |s a - k / M| * (M / (β * k))) :=
      sum_le_sum fun a _ => hpt a
    _ = M * Real.exp (-2 * lam * (1 - β)) + (∑ a : A, |s a - k / M|) * (M / (β * k)) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_mul, hcard]
    _ ≤ M * Real.exp (-2 * lam * (1 - β)) + Γ * k * (M / (β * k)) := by
      have := mul_le_mul_of_nonneg_right hL1 hc0
      linarith
    _ = _ := by field_simp

/-- **The tilt bound, `L¹` form.** As `tilt_bound_rowCorr`, with the pointwise
hypothesis on the pooled row law replaced by a bound on its `L¹` distance from
uniform. The hypothesis `β < 1` is not used by the proof (for `β ≥ 1` the
statement still holds); it is kept, as `_hβ1`, so that the argument list is the
intended one. -/
theorem tilt_bound_l1 {I A P : Type*} [Fintype I] [Fintype A] [Fintype P] [Nonempty I]
    [Nonempty A] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hsum : ∀ i, ∑ a, p i a = 1)
    {β Γ : ℝ} (hβ : 0 < β) (_hβ1 : β < 1)
    (hL1 : ∑ a, |∑ i, p i a - (Fintype.card I : ℝ) / Fintype.card A| ≤ Γ * Fintype.card I)
    (hD : D ≤ Fintype.card A *
      (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * Fintype.card A / Fintype.card I)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    rowCorr p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * m ^ Fintype.card I *
        Real.exp (2 * (Fintype.card I : ℝ) ^ 2 * Real.log 2 / (lam * m * Fintype.card A) *
          (1 + 2 / (lam * m))) := by
  have hk0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact tilt_bound_exp p hp domain predict selected owner hmem hpart hK hlam hm0 hm1 hD0 hsum
    (exp_sum_le_of_l1 (fun a => ∑ i, p i a) (fun a => sum_nonneg fun i _ => hp i a) hk0 hM0 rfl
      hlam hβ hL1) hD hθ hP

namespace CubeBound

variable {b B d : ℕ}

/-- `corr_le_of_family` under the `L¹` hypothesis on the pooled row law. -/
theorem corr_le_of_family_l1 (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B)
    (Hub : ℕ → Finset ℕ) (hne : (freeRows F).Nonempty)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool)))
    (hPmem : ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf F X,
      (fiber C Hub (cubeOf F X) Y x,
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) Y x) && C.eval (Y, x')) ∈ P)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    {β Γ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hL1 : ∑ a : Word b, |∑ i ∈ freeRows F, rowLaw F X i a
        - ((freeRows F).card : ℝ) / 2 ^ b| ≤ Γ * (freeRows F).card)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (freeRows F).card)
    (hP : (P.card : ℝ) ≤ Real.exp D) :
    cubeCorr C F X ≤
      2 ^ hubTotal C Hub * m ^ (freeRows F).card *
        Real.exp (2 * ((freeRows F).card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
          (1 + 2 / (lam * m))) := by
  have : Nonempty {i // i ∈ freeRows F} := hne.to_subtype
  have hproj := cubeProj_mem F X
  obtain ⟨owner, howner⟩ : ∃ owner : (Word b → Bool) → ({i // i ∈ freeRows F} → Word b) →
      {p // p ∈ P}, ∀ g x, (owner g x).1 = (fiber C Hub (cubeOf F X) g (cubeProj F X x),
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x)) && C.eval (g, x')) :=
    ⟨fun g x => ⟨_, hPmem g _ (hproj x)⟩, fun g x => rfl⟩
  have hself (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      cubeProj F X x ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x) :=
    self_mem_fiber C Hub _ g (hproj x)
  have hfst (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      (owner g x).1.1 = fiber C Hub (cubeOf F X) g (cubeProj F X x) := by rw [howner]
  have hdet (g : Word b → Bool) (x x' : {i // i ∈ freeRows F} → Word b)
      (h : fiber C Hub (cubeOf F X) g (cubeProj F X x) =
        fiber C Hub (cubeOf F X) g (cubeProj F X x')) : owner g x = owner g x' :=
    Subtype.ext (by rw [howner, howner, h])
  have hev : ∀ g x, C.eval (g, cubeProj F X x) = (owner g x).1.2 (cubeProj F X x) := by
    intro g x
    rw [howner]
    simp only [hself g x, decide_true, Bool.true_and]
  have hmem : ∀ g x, owner g x ∈ univ.image (owner g) := fun g x =>
    mem_image_of_mem _ (mem_univ x)
  have hpart : ∀ g (j : {p // p ∈ P}), j ∈ univ.image (owner g) →
      ∀ x, x ∈ {x | cubeProj F X x ∈ j.1.1} ↔ owner g x = j := by
    intro g j hj x
    obtain ⟨x0, -, rfl⟩ := mem_image.1 hj
    change cubeProj F X x ∈ (owner g x0).1.1 ↔ _
    rw [hfst g x0]
    constructor
    · intro h
      exact hdet g x x0 (fiber_class C Hub _ g h)
    · intro h
      rw [← hfst g x0, ← h, hfst g x]
      exact hself g x
  have hK : ∀ g, (univ.image (owner g)).card ≤ 2 ^ hubTotal C Hub := fun g =>
    card_image_fiber_le C Hub (cubeOf F X) g (fun x => cubeProj F X x) (owner g) (hdet g)
  have hcI : Fintype.card {i // i ∈ freeRows F} = (freeRows F).card := Fintype.card_coe _
  have hcA : (Fintype.card (Word b) : ℝ) = 2 ^ b := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hrow (a : Word b) : ∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a =
      ∑ i ∈ freeRows F, rowLaw F X i a := sum_coe_sort (freeRows F) (fun i => rowLaw F X i a)
  have hL1' : ∑ a : Word b, |∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a -
      (Fintype.card {i // i ∈ freeRows F} : ℝ) / Fintype.card (Word b)| ≤
      Γ * Fintype.card {i // i ∈ freeRows F} := by
    rw [hcI, hcA]
    simp only [hrow]
    exact hL1
  have hD' : D ≤ Fintype.card (Word b) *
      (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)) := by
    rw [hcA]
    exact hD
  have hθ' : 4 ≤ lam * m * Fintype.card (Word b) / Fintype.card {i // i ∈ freeRows F} := by
    rw [hcI, hcA]
    exact hθ
  have hP' : (Fintype.card {p // p ∈ P} : ℝ) ≤ Real.exp D := by
    rw [Fintype.card_coe]
    exact hP
  have key := tilt_bound_l1 (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
    (fun i a => rowLaw_nonneg F X i.1 a)
    (fun j : {p // p ∈ P} => {x : {i // i ∈ freeRows F} → Word b | cubeProj F X x ∈ j.1.1})
    (fun (j : {p // p ∈ P}) (x : {i // i ∈ freeRows F} → Word b) => j.1.2 (cubeProj F X x))
    (fun g => univ.image (owner g)) owner hmem hpart hK hlam hm0 hm1 hD0
    (fun i => rowLaw_sum F X i.1) hβ hβ1 hL1' hD' hθ' hP'
  rw [hcI, hcA] at key
  push_cast at key
  rw [cubeCorr_eq_rowCorr]
  simp only [hev]
  exact key

end CubeBound

/-- **The conditional correlation on a cube, `L¹` form.** As `cube_corr_le`,
with the pointwise hypothesis on the pooled row law of the cube replaced by a
bound `Γ * k` on its `L¹` distance from `k / 2 ^ b`, where `k` is the number
of free rows. -/
theorem cube_corr_le_l1 {b B d : ℕ} (C : Circuit b B d) (hC : C.WF) (q : ℕ)
    (hq : C.GroupOrderLe q)
    (π : PA b B) (X : Addr b B) (hX : π.Agrees X) (R : Finset (Fin B)) (Hub : ℕ → Finset ℕ)
    (hne : (freeRows (freeBits π R)).Nonempty)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    {β Γ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hL1 : ∑ a : Word b, |∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a
        - ((freeRows (freeBits π R)).card : ℝ) / 2 ^ b| ≤ Γ * (freeRows (freeBits π R)).card)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (freeRows (freeBits π R)).card)
    (hP : (2 : ℝ) ^ (liveGates C π R).card * (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) Hub *
        2 ^ hubTotal C Hub * (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤
          Real.exp D) :
    cubeCorr C (freeBits π R) X ≤
      2 ^ hubTotal C Hub * m ^ (freeRows (freeBits π R)).card *
        Real.exp (2 * ((freeRows (freeBits π R)).card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
          (1 + 2 / (lam * m))) := by
  obtain ⟨P, hPcard, hPmem⟩ := CubeBound.cube_count_live C hC q hq π X hX R Hub
  refine CubeBound.corr_le_of_family_l1 C (freeBits π R) X Hub hne P hPmem hlam hm0 hm1 hD0
    hβ hβ1 hL1 hD hθ (le_trans ?_ hP)
  have h1 : (P.card : ℝ) ≤ ((2 ^ (liveGates C π R).card *
      (max 4 q) ^ knownTotal C (liveGates C π R) Hub * 2 ^ hubTotal C Hub *
        outOpts C (cubeOf (freeBits π R) X) : ℕ) : ℝ) := by exact_mod_cast hPcard
  refine h1.trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (CubeBound.outOpts_le C hC q hq _ X) (by positivity)

end

end SelectiveLookup

end

#print axioms SelectiveLookup.tilt_bound_exp
#print axioms SelectiveLookup.tilt_bound_l1
#print axioms SelectiveLookup.cube_corr_le_l1
