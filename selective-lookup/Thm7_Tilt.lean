module

public import CubeBoundL1

/-!
# Theorem 7: the tilt bound with a table-selected label class

"One moment for all fibers": the table chooses a label `pick g` of a fixed
labeling `tag` of the address tuples, in addition to the paths. The even-moment
bound `fiberPartitionCorrelation_le` has no factor for the number of labels.

* `fiber_tilt_of_moment`: from any even-moment certificate with row scales
  `m i`, the correlation is at most `K ∏ m i exp(2 k ln 2 / θ + 4 D / θ²)`.
* `fiber_tilt_l1`: the `L¹` form (as `tilt_bound_l1`), with labels.
* `rowMoment_le_trim`: the moment certificate for rows whose forms are within
  `ε i` of the forms of trimmed rows `p'` satisfying the radial budget; the
  price is a factor `exp(ε i / m i)` per row.
* `fiber_tilt_trim`: the corresponding correlation bound.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {I A P V : Type*} [Fintype I] [Fintype A] [Fintype P]

/-- The left side: the table-averaged absolute correlation of a prediction
restricted to the label class chosen by the table. -/
def fiberCorr (tag : (I → A) → V) (pick : (A → Bool) → V) (p : I → A → ℝ)
    (t : (A → Bool) → (I → A) → Bool) : ℝ :=
  𝔼 g, |∑ x : I → A, (drawMass p x * (if tag x = pick g then tableSign (t g x) else 0)) *
    ∏ i, tableSign (g (x i))|

theorem fiberCorr_nonneg (tag : (I → A) → V) (pick : (A → Bool) → V) (p : I → A → ℝ)
    (t : (A → Bool) → (I → A) → Bool) : 0 ≤ fiberCorr tag pick p t :=
  expect_nonneg fun _ _ => abs_nonneg _

/-- **General tilt bound with labels.** Any family of even-moment certificates
with row scales `m i`, budget `D ≥ 0` and tilt `θ ≥ 4` gives the bound
`K ∏ m i exp (2 k ln 2 / θ + 4 D / θ²)`. -/
theorem fiber_tilt_of_moment_fin [Fintype V] (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) {θ D : ℝ} (hθ : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hmom : ∀ q : ℕ, 0 < q → Even q → (q : ℝ) ≤ θ →
      (𝔼 g, ∏ i, |rowForm (p i) g| ^ q) ≤
        (∏ i, m i ^ q) * (2 : ℝ) ^ Fintype.card I * Real.exp (-(q : ℝ) * D / θ))
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    fiberCorr tag pick p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * (∏ i, m i) *
        Real.exp (2 * Fintype.card I * Real.log 2 / θ + 4 * D / θ ^ 2) := by
  have hθ0 : 0 < θ := by linarith
  set k : ℝ := (Fintype.card I : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hc0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := Real.log 2 with hc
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
  have hQ0 : 0 < Q := by linarith
  have base := fiberPartitionCorrelation_le tag pick p hp domain predict selected owner hmem hpart
    hK hq (even_two_mul n)
  have hmom' := hmom (2 * n) hq (even_two_mul n) (hQ ▸ hQθ)
  have hm0 : 0 ≤ ∏ i, m i := prod_nonneg fun i _ => (hm i).le
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * k * c / θ + 4 * D / θ ^ 2 := ⟨_, rfl⟩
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
    have e1 : -Q * D / θ = -(u * D) := by rw [hu]; ring
    have e2 : Q * E = u * (2 * k * c) + u * (4 * D / θ) := by
      rw [hE, hu]; field_simp
    have a1 : k * c ≤ u * (2 * k * c) := by
      have : 0 ≤ 2 * k * c := by positivity
      have h : 1 / 2 * (2 * k * c) ≤ u * (2 * k * c) := mul_le_mul_of_nonneg_right hu1 this
      linarith
    have a2 : D * (1 - u) ≤ D * (2 / θ) := mul_le_mul_of_nonneg_left hu2 hD0
    have a3 : D * (2 / θ) = 1 / 2 * (4 * D / θ) := by ring
    have a4 : 1 / 2 * (4 * D / θ) ≤ u * (4 * D / θ) :=
      mul_le_mul_of_nonneg_right hu1 (by positivity)
    rw [e1, e2]
    linarith
  have hZ0 : 0 ≤ (∏ i, m i) * Real.exp E := by positivity
  have hX : (Fintype.card P : ℝ) * ((∏ i, m i ^ (2 * n)) * 2 ^ Fintype.card I *
      Real.exp (-Q * D / θ)) ≤ ((∏ i, m i) * Real.exp E) ^ (2 * n) := by
    have e1 : (∏ i, m i ^ (2 * n)) = (∏ i, m i) ^ (2 * n) := by rw [prod_pow]
    have e2 : (2 : ℝ) ^ Fintype.card I = Real.exp (k * c) := by
      rw [hk, hc, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have e3 : ((∏ i, m i) * Real.exp E) ^ (2 * n) =
        (∏ i, m i) ^ (2 * n) * Real.exp (Q * E) := by
      rw [mul_pow, hQ, Real.exp_nat_mul]
    rw [e1, e2, e3]
    calc
      _ ≤ Real.exp D * ((∏ i, m i) ^ (2 * n) * Real.exp (k * c) *
          Real.exp (-Q * D / θ)) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (∏ i, m i) ^ (2 * n) * Real.exp (D + k * c + -Q * D / θ) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  have hmomQ : (𝔼 g, ∏ i, |rowForm (p i) g| ^ (2 * n)) ≤
      (∏ i, m i ^ (2 * n)) * (2 : ℝ) ^ Fintype.card I * Real.exp (-Q * D / θ) := by
    rw [hQ]; exact hmom'
  have hE0 : 0 ≤ 𝔼 g, ∏ i, |rowForm (p i) g| ^ (2 * n) :=
    expect_nonneg fun g _ => prod_nonneg fun i _ => by positivity
  have hY : (Fintype.card P : ℝ) * (𝔼 g, ∏ i, |rowForm (p i) g| ^ (2 * n)) ≤
      ((∏ i, m i) * Real.exp E) ^ (2 * n) :=
    (mul_le_mul_of_nonneg_left hmomQ (Nat.cast_nonneg _)).trans hX
  have hroot : ((Fintype.card P : ℝ) * (𝔼 g, ∏ i, |rowForm (p i) g| ^ (2 * n))) ^
      (1 / ((2 * n : ℕ) : ℝ)) ≤ (∏ i, m i) * Real.exp E := by
    calc _ ≤ (((∏ i, m i) * Real.exp E) ^ (2 * n)) ^ (1 / ((2 * n : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hE0) hY (by positivity)
      _ = _ := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast hZ0 (by omega)
  unfold fiberCorr
  refine base.trans ?_
  calc _ ≤ (K : ℝ) * ((∏ i, m i) * Real.exp E) :=
        mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)
    _ = _ := by rw [hE]; ring


/-- Only the finitely many labels of address tuples matter. -/
theorem fiberCorr_eq_fin (tag : (I → A) → V) (pick : (A → Bool) → V) (p : I → A → ℝ)
    (t : (A → Bool) → (I → A) → Bool) :
    fiberCorr tag pick p t =
      fiberCorr (fun x => (some ⟨tag x, mem_image_of_mem tag (mem_univ x)⟩ :
          Option {v // v ∈ (univ : Finset (I → A)).image tag}))
        (fun g => if h : pick g ∈ (univ : Finset (I → A)).image tag then some ⟨pick g, h⟩
          else none) p t := by
  unfold fiberCorr
  refine expect_congr rfl fun g _ => congrArg abs (sum_congr rfl fun x _ => ?_)
  congr 2
  by_cases h : pick g ∈ (univ : Finset (I → A)).image tag
  · simp only [h, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
  · have hne : tag x ≠ pick g := fun he => h (he ▸ mem_image_of_mem tag (mem_univ x))
    simp only [h, ↓reduceDIte, hne, reduceCtorEq]

/-- **General tilt bound with labels.** Any family of even-moment certificates
with row scales `m i`, budget `D ≥ 0` and tilt `θ ≥ 4` gives the bound
`K ∏ m i exp (2 k ln 2 / θ + 4 D / θ²)`. The labels need not be finite. -/
theorem fiber_tilt_of_moment (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) {θ D : ℝ} (hθ : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hmom : ∀ q : ℕ, 0 < q → Even q → (q : ℝ) ≤ θ →
      (𝔼 g, ∏ i, |rowForm (p i) g| ^ q) ≤
        (∏ i, m i ^ q) * (2 : ℝ) ^ Fintype.card I * Real.exp (-(q : ℝ) * D / θ))
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    fiberCorr tag pick p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * (∏ i, m i) *
        Real.exp (2 * Fintype.card I * Real.log 2 / θ + 4 * D / θ ^ 2) := by
  rw [fiberCorr_eq_fin]
  exact fiber_tilt_of_moment_fin _ _ p hp domain predict selected owner hmem hpart hK m hm hθ hD0
    hmom hP

/-- **The tilt bound with labels, `L¹` form.** -/
theorem fiber_tilt_l1 (tag : (I → A) → V) (pick : (A → Bool) → V) [Nonempty I] [Nonempty A]
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hsum : ∀ i, ∑ a, p i a = 1)
    {β Γ : ℝ} (hβ : 0 < β)
    (hL1 : ∑ a, |∑ i, p i a - (Fintype.card I : ℝ) / Fintype.card A| ≤ Γ * Fintype.card I)
    (hD : D ≤ Fintype.card A *
      (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * Fintype.card A / Fintype.card I)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    fiberCorr tag pick p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * m ^ Fintype.card I *
        Real.exp (2 * (Fintype.card I : ℝ) ^ 2 * Real.log 2 / (lam * m * Fintype.card A) *
          (1 + 2 / (lam * m))) := by
  have hk0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set k : ℝ := (Fintype.card I : ℝ) with hk
  set M : ℝ := (Fintype.card A : ℝ) with hM
  have hc0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := Real.log 2 with hc
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = lam * m * M / k := ⟨_, rfl⟩
  have hθ4 : 4 ≤ θ := hθdef ▸ hθ
  have hθ0 : 0 < θ := by linarith
  have hG := exp_sum_le_of_l1 (fun a => ∑ i, p i a) (fun a => sum_nonneg fun i _ => hp i a)
    hk0 hM0 rfl hlam hβ hL1
  set g : ℝ := Real.exp (-2 * lam * (1 - β)) + Γ / β with hg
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
  have hDM : D ≤ M * c := by
    have h1 : 0 ≤ M * g := mul_nonneg hM0.le hg0
    have h2 : 0 ≤ M * (lam * (1 - m)) :=
      mul_nonneg hM0.le (mul_nonneg hlam.le (by linarith))
    linarith
  have key := fiber_tilt_of_moment tag pick p hp domain predict selected owner hmem hpart hK
    (fun _ => m) (fun _ => hm0) hθ4 hD0
    (fun q hq _ hqθ => rowMoment_le_budget p hp (fun _ => m) (fun _ => hm0)
      (fun a => θ * ∑ i, p i a / m) hq hqθ (fun _ => rfl) hD') hP
  refine key.trans ?_
  rw [prod_const, card_univ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have e1 : 2 * k * c / θ = 2 * k ^ 2 * c / (lam * m * M) := by rw [hθdef]; field_simp
  have e2 : 4 * D / θ ^ 2 ≤ 4 * (M * c) / θ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e3 : 4 * (M * c) / θ ^ 2 = 2 * k ^ 2 * c / (lam * m * M) * (2 / (lam * m)) := by
    rw [hθdef]; field_simp; ring
  rw [e1]
  nlinarith [e2, e3]

omit [Fintype P] in
theorem abs_pow_le_tangent' (x m : ℝ) (hm : 0 < m) (t : ℕ) :
    |x| ^ t ≤ m ^ t * Real.exp (-(t : ℝ)) * Real.exp ((t : ℝ) * |x| / m) := by
  have h : |x| / m ≤ Real.exp (|x| / m - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (|x| / m - 1)
  calc
    _ = m ^ t * (|x| / m) ^ t := by rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hm.ne']
    _ ≤ m ^ t * Real.exp (|x| / m - 1) ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h t) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

omit [Fintype P] in
/-- **The moment certificate for trimmed rows.** If every row form is within
`ε i` of the form of a nonnegative row `p' i`, and `p'` satisfies the radial
budget with row scales `m i`, then the even moment is bounded as in
`rowMoment_le_budget` with `m i` replaced by `m i * exp (ε i / m i)`. -/
theorem rowMoment_le_trim (p p' : I → A → ℝ) (hp' : ∀ i a, 0 ≤ p' i a)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hclose : ∀ i g, |rowForm (p i) g| ≤ |rowForm (p' i) g| + ε i)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) (v : A → ℝ) {t : ℕ} (ht : 0 < t)
    {θ D : ℝ} (htθ : (t : ℝ) ≤ θ) (hv : ∀ a, v a = θ * ∑ i, p' i a / m i)
    (hD : (∑ a, Real.log (Real.cosh (v a))) ≤ θ * Fintype.card I - D) :
    (𝔼 g, ∏ i, |rowForm (p i) g| ^ t) ≤
      (∏ i, (m i * Real.exp (ε i / m i)) ^ t) * (2 : ℝ) ^ Fintype.card I *
        Real.exp (-(t : ℝ) * D / θ) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hθ := ht'.trans_le htθ
  have hr := div_nonneg ht'.le hθ.le
  let w (i : I) (a : A) := (t : ℝ) * p' i a / m i
  have hw (i : I) (a : A) : 0 ≤ w i a := div_nonneg (mul_nonneg ht'.le (hp' i a)) (hm i).le
  have scale (i : I) (g : A → Bool) :
      |rowForm (w i) g| = (t : ℝ) * |rowForm (p' i) g| / m i := by
    simp only [rowForm, w, div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum]
    rw [abs_div, abs_mul, abs_of_pos ht', abs_of_pos (hm i)]
  let Cst := (∏ i, (m i * Real.exp (ε i / m i)) ^ t) * Real.exp (-(t : ℝ) * Fintype.card I)
  have hC : 0 ≤ Cst := mul_nonneg (prod_nonneg fun i _ =>
    pow_nonneg (mul_pos (hm i) (Real.exp_pos _)).le _) (Real.exp_pos _).le
  have hpt (g : A → Bool) : ∏ i, |rowForm (p i) g| ^ t ≤
      Cst * Real.exp (∑ i, |rowForm (w i) g|) := by
    calc ∏ i, |rowForm (p i) g| ^ t
        ≤ ∏ i, (m i * Real.exp (ε i / m i)) ^ t * Real.exp (-(t : ℝ)) *
            Real.exp |rowForm (w i) g| := by
          refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h1 : |rowForm (p i) g| ^ t ≤ (|rowForm (p' i) g| + ε i) ^ t :=
            pow_le_pow_left₀ (abs_nonneg _) (hclose i g) t
          have h2 := abs_pow_le_tangent' (|rowForm (p' i) g| + ε i) (m i) (hm i) t
          have hx : |(|rowForm (p' i) g| + ε i)| = |rowForm (p' i) g| + ε i :=
            abs_of_nonneg (by have := hε i; positivity)
          rw [hx] at h2
          have h3 : (m i * Real.exp (ε i / m i)) ^ t * Real.exp (-(t : ℝ)) *
              Real.exp |rowForm (w i) g| =
              m i ^ t * Real.exp (-(t : ℝ)) *
                Real.exp ((t : ℝ) * (|rowForm (p' i) g| + ε i) / m i) := by
            rw [scale, mul_pow, ← Real.exp_nat_mul]
            have : (t : ℝ) * (|rowForm (p' i) g| + ε i) / m i =
                (t : ℝ) * (ε i / m i) + (t : ℝ) * |rowForm (p' i) g| / m i := by ring
            rw [this, Real.exp_add]
            ring
          rw [h3]
          exact h1.trans h2
      _ = Cst * Real.exp (∑ i, |rowForm (w i) g|) := by
          unfold Cst
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul,
            Real.exp_sum]
          ring_nf
  have scale2 (a : A) : (∑ i, w i a) = (t : ℝ) / θ * v a := by
    rw [hv, ← mul_assoc, div_mul_cancel₀ _ hθ.ne', mul_sum]
    exact sum_congr rfl fun i _ => mul_div_assoc _ _ _
  calc (𝔼 g, ∏ i, |rowForm (p i) g| ^ t)
      ≤ 𝔼 g, Cst * Real.exp (∑ i, |rowForm (w i) g|) := expect_le_expect fun g _ => hpt g
    _ ≤ Cst * ((2 : ℝ) ^ Fintype.card I * ∏ a, Real.cosh (∑ i, w i a)) := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (expect_exp_sum_abs_rowForm_le w hw) hC
    _ ≤ Cst * ((2 : ℝ) ^ Fintype.card I *
          Real.exp ((t : ℝ) / θ * ∑ a, Real.log (Real.cosh (v a)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC
        simp only [scale2]
        exact prod_cosh_scale_le v hr ((div_le_one hθ).mpr htθ)
    _ ≤ Cst * ((2 : ℝ) ^ Fintype.card I *
          Real.exp ((t : ℝ) / θ * (θ * Fintype.card I - D))) := by
        gcongr
    _ = _ := by
        unfold Cst
        have : -(t : ℝ) * Fintype.card I + (t : ℝ) / θ * (θ * Fintype.card I - D) =
            -(t : ℝ) * D / θ := by field_simp; ring
        rw [← this, Real.exp_add]
        ring

/-- **The tilt bound with labels for trimmed rows.** -/
theorem fiber_tilt_trim (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p p' : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hp' : ∀ i a, 0 ≤ p' i a)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hclose : ∀ i g, |rowForm (p i) g| ≤ |rowForm (p' i) g| + ε i)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) {θ D : ℝ} (hθ : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hD : (∑ a, Real.log (Real.cosh (θ * ∑ i, p' i a / m i))) ≤ θ * Fintype.card I - D)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    fiberCorr tag pick p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * (∏ i, (m i * Real.exp (ε i / m i))) *
        Real.exp (2 * Fintype.card I * Real.log 2 / θ + 4 * D / θ ^ 2) :=
  fiber_tilt_of_moment tag pick p hp domain predict selected owner hmem hpart hK
    (fun i => m i * Real.exp (ε i / m i)) (fun i => by have := hm i; positivity) hθ hD0
    (fun _ hq _ hqθ => rowMoment_le_trim p p' hp' ε hε hclose m hm _ hq hqθ (fun _ => rfl) hD) hP

end Thm7

end

end SelectiveLookup
