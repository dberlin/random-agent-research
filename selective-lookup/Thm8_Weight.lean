module

public import Thm8_Demand
public import Theorem8Statement

/-!
# Theorem 8: the common weight `W₀`

Paper, "A common weight for every cylinder". For `h ≥ 1` on words put
`Φ_h(x) = b^(B - |D(x)|) ∏_{z ∈ D(x)} h(z)` with `D(x)` the set of distinct words of the
tuple. Exposing rows one at a time, `∑_x Φ_h(x) ≤ (B b + ∑_z h z)^B`.

The list of functions `h = 1 + 2 b (B/n) ∑_j P_j`, `P_j` uniform on a dimension-`ℓ`
subcube (or zero), indexed by `κ : Fin n → (Fin b → Option Bool)` (`none` = free
coordinate; a cube without exactly `ℓ` free coordinates gives zero). For every family of
dimension-`ℓ` subcubes on a set `R` of rows there is a list member with
`b λ_z ≤ h z` at every word, by sampling the rows uniformly and a Chernoff bound
(`2^ℓ ≥ b^4`, `n ≥ 8 B / b²`). `W₀ = ∑_κ Φ_{h_κ}`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### The product over distinct words -/

section Phi

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `Φ_h(x) = β^(B - |D(x)|) ∏_{z ∈ D(x)} h z`. -/
def phiW {B : ℕ} (β : ℝ) (h : W → ℝ) (x : Fin B → W) : ℝ :=
  β ^ (B - (univ.image x).card) * ∏ z ∈ univ.image x, h z

omit [Fintype W] in
theorem image_cons {B : ℕ} (w : W) (y : Fin B → W) :
    univ.image (Fin.cons w y : Fin (B + 1) → W) = insert w (univ.image y) := by
  ext z
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, h⟩
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, h⟩

omit [Fintype W] in
theorem phiW_cons {B : ℕ} (β : ℝ) (h : W → ℝ) (w : W) (y : Fin B → W) :
    phiW β h (Fin.cons w y : Fin (B + 1) → W) =
      phiW β h y * (if w ∈ univ.image y then β else h w) := by
  unfold phiW
  rw [image_cons]
  have hc : (univ.image y).card ≤ B := card_image_le.trans (by simp)
  split_ifs with hw
  · rw [insert_eq_of_mem hw, show B + 1 - (univ.image y).card = (B - (univ.image y).card) + 1
      by omega, pow_succ]
    ring
  · rw [card_insert_of_notMem hw, prod_insert hw,
      show B + 1 - ((univ.image y).card + 1) = B - (univ.image y).card by omega]
    ring

omit [Fintype W] in
theorem phiW_nonneg {B : ℕ} {β : ℝ} (hβ : 0 ≤ β) {h : W → ℝ} (hh : ∀ z, 0 ≤ h z)
    (x : Fin B → W) : 0 ≤ phiW β h x :=
  mul_nonneg (pow_nonneg hβ _) (prod_nonneg fun z _ => hh z)

/-- Sequential exposure: `∑_x Φ_h(x) ≤ (N β + ∑_z h z)^B` for `N ≥ B`. -/
theorem sum_phiW_le {β : ℝ} (hβ : 0 ≤ β) {h : W → ℝ} (hh : ∀ z, 0 ≤ h z) :
    ∀ (B N : ℕ), B ≤ N → ∑ x : Fin B → W, phiW β h x ≤ (N * β + ∑ z, h z) ^ B := by
  have hH : 0 ≤ ∑ z, h z := sum_nonneg fun z _ => hh z
  intro B
  induction B with
  | zero =>
    intro N _
    simp [phiW]
  | succ B ih =>
    intro N hN
    rw [← (Fin.consEquiv (fun _ : Fin (B + 1) => W)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, phiW_cons]
    rw [sum_comm]
    have hstep : ∀ y : Fin B → W, ∑ w, phiW β h y * (if w ∈ univ.image y then β else h w) ≤
        phiW β h y * (N * β + ∑ z, h z) := by
      intro y
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (phiW_nonneg hβ hh y)
      have h1 : ∑ w, (if w ∈ univ.image y then β else h w) ≤
          ∑ w, ((if w ∈ univ.image y then β else 0) + h w) :=
        sum_le_sum fun w _ => by split_ifs <;> linarith [hh w]
      refine h1.trans ?_
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have hc : ((univ.image y).card : ℝ) ≤ N := by
        exact_mod_cast (card_image_le.trans (by simp)).trans (by omega : B ≤ N)
      nlinarith
    calc ∑ y : Fin B → W, ∑ w, phiW β h y * (if w ∈ univ.image y then β else h w)
        ≤ ∑ y : Fin B → W, phiW β h y * (N * β + ∑ z, h z) := sum_le_sum fun y _ => hstep y
      _ = (∑ y : Fin B → W, phiW β h y) * (N * β + ∑ z, h z) := by rw [sum_mul]
      _ ≤ (N * β + ∑ z, h z) ^ B * (N * β + ∑ z, h z) :=
        mul_le_mul_of_nonneg_right (ih N (by omega)) (by positivity)
      _ = _ := by rw [pow_succ]

omit [Fintype W] in
/-- `Φ_h` restricted to a set of rows: dropping words outside the rows only decreases it. -/
theorem phiW_ge {B : ℕ} {β : ℝ} (hβ : 1 ≤ β) {h : W → ℝ} (hh : ∀ z, 1 ≤ h z) (R : Finset (Fin B))
    (x : Fin B → W) :
    β ^ (R.card - (R.image x).card) * ∏ z ∈ R.image x, h z ≤ phiW β h x := by
  unfold phiW
  have hsub : R.image x ⊆ univ.image x := image_subset_image (subset_univ R)
  have hcard : R.card - (R.image x).card ≤ B - (univ.image x).card := by
    have h1 : (univ.image x).card ≤ (R.image x).card + (univ \ R).card := by
      calc (univ.image x).card ≤ (R.image x ∪ (univ \ R).image x).card := by
            refine card_le_card fun z hz => ?_
            obtain ⟨i, _, rfl⟩ := mem_image.mp hz
            by_cases hi : i ∈ R
            · exact mem_union_left _ (mem_image_of_mem x hi)
            · exact mem_union_right _ (mem_image_of_mem x (by simp [hi]))
        _ ≤ (R.image x).card + ((univ \ R).image x).card := card_union_le _ _
        _ ≤ _ := by gcongr; exact card_image_le
    have h2 : (univ \ R).card = B - R.card := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    have h3 : R.card ≤ B := by simpa using card_le_univ R
    have h4 : (R.image x).card ≤ R.card := card_image_le
    omega
  have hprod : ∏ z ∈ R.image x, h z ≤ ∏ z ∈ univ.image x, h z := by
    rw [← prod_sdiff hsub]
    refine le_mul_of_one_le_left (prod_nonneg fun z _ => (zero_le_one.trans (hh z))) ?_
    exact one_le_prod₀ fun z _ => hh z
  exact mul_le_mul (pow_le_pow_right₀ hβ hcard) hprod
    (prod_nonneg fun z _ => (zero_le_one.trans (hh z))) (pow_nonneg (by linarith) _)

end Phi

/-! ### Subcubes -/

/-- A subcube pattern: `none` marks a free coordinate. -/
abbrev Cube (b : ℕ) := Fin b → Option Bool

/-- The word `z` lies in the subcube `c`. -/
def inCube {b : ℕ} (c : Cube b) (z : Word b) : Prop := ∀ j, c j = none ∨ c j = some (z j)

/-- Number of free coordinates. -/
def freeCount {b : ℕ} (c : Cube b) : ℕ := (univ.filter fun j => c j = none).card

/-- Uniform law on a dimension-`ℓ` subcube; zero for any other pattern. -/
def cubeMass {b : ℕ} (ℓ : ℕ) (c : Cube b) (z : Word b) : ℝ :=
  if freeCount c = ℓ ∧ inCube c z then ((2 : ℝ) ^ ℓ)⁻¹ else 0

theorem cubeMass_nonneg {b : ℕ} (ℓ : ℕ) (c : Cube b) (z : Word b) : 0 ≤ cubeMass ℓ c z := by
  unfold cubeMass; split_ifs <;> positivity

theorem card_inCube_le {b : ℕ} (c : Cube b) :
    (univ.filter fun z : Word b => inCube c z).card ≤ 2 ^ freeCount c := by
  let S := univ.filter fun j => c j = none
  have hinj : Set.InjOn (fun (z : Word b) (j : S) => z j)
      (univ.filter fun z : Word b => inCube c z : Set (Word b)) := by
    intro z hz z' hz' he
    simp only [coe_filter, mem_univ, true_and] at hz hz'
    funext j
    by_cases hj : c j = none
    · exact congrFun he ⟨j, by simp [S, hj]⟩
    · have h1 := (hz j).resolve_left hj
      have h2 := (hz' j).resolve_left hj
      rw [h1] at h2
      exact Option.some_injective _ h2
  calc _ ≤ (univ : Finset (S → Bool)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = _ := by simp [S, freeCount, Fintype.card_subtype]

theorem sum_cubeMass_le {b : ℕ} (ℓ : ℕ) (c : Cube b) : ∑ z, cubeMass ℓ c z ≤ 1 := by
  unfold cubeMass
  by_cases hc : freeCount c = ℓ
  · simp only [hc, true_and]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have h := card_inCube_le c
    rw [hc] at h
    calc ((univ.filter fun z : Word b => inCube c z).card : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹
        ≤ (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · simp [hc]

/-! ### The list of dominating functions -/

/-- `h_κ = 1 + 2 b (B/n) ∑_j P_{κ j}`. -/
def hfun (b B ℓ n : ℕ) (κ : Fin n → Cube b) (z : Word b) : ℝ :=
  1 + 2 * b * ((B : ℝ) / n) * ∑ j, cubeMass ℓ (κ j) z

theorem one_le_hfun (b B ℓ n : ℕ) (κ : Fin n → Cube b) (z : Word b) : 1 ≤ hfun b B ℓ n κ z := by
  unfold hfun
  have : 0 ≤ ∑ j, cubeMass ℓ (κ j) z := sum_nonneg fun j _ => cubeMass_nonneg ℓ _ z
  have : (0 : ℝ) ≤ 2 * b * ((B : ℝ) / n) := by positivity
  nlinarith

theorem sum_hfun_le (b B ℓ n : ℕ) (κ : Fin n → Cube b) :
    ∑ z, hfun b B ℓ n κ z ≤ 2 ^ b + 2 * b * B := by
  unfold hfun
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  have h1 : ∑ j : Fin n, ∑ z, cubeMass ℓ (κ j) z ≤ n := by
    calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => sum_cubeMass_le ℓ (κ j)
      _ = n := by simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 2 * (b : ℝ) * (B / n) * ∑ j : Fin n, ∑ z, cubeMass ℓ (κ j) z ≤ 2 * b * (B / n) * n :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [show 2 * (b : ℝ) * (B / n) * n = 2 * b * B by field_simp] at this
  linarith

/-- The common weight `W₀ = ∑_κ Φ_{h_κ}`. -/
def weight0 (b B ℓ n : ℕ) (x : Tuple b B) : ℝ :=
  ∑ κ : Fin n → Cube b, phiW (b : ℝ) (hfun b B ℓ n κ) x

theorem weight0_pos (b B ℓ n : ℕ) (hb : 1 ≤ b) (x : Tuple b B) : 0 < weight0 b B ℓ n x := by
  unfold weight0
  refine sum_pos (fun κ _ => mul_pos (pow_pos (by exact_mod_cast hb) _)
    (prod_pos fun z _ => zero_lt_one.trans_le (one_le_hfun b B ℓ n κ z))) univ_nonempty

/-- `E W₀ ≤ 3^(b n) (1 + 3 b B / M)^B`, written with sums. -/
theorem sum_weight0_le (b B ℓ n : ℕ) :
    ∑ x : Tuple b B, weight0 b B ℓ n x ≤ (3 : ℝ) ^ (b * n) * (2 ^ b + 3 * b * B) ^ B := by
  unfold weight0
  rw [sum_comm]
  calc ∑ κ : Fin n → Cube b, ∑ x : Tuple b B, phiW (b : ℝ) (hfun b B ℓ n κ) x
      ≤ ∑ _κ : Fin n → Cube b, ((2 : ℝ) ^ b + 3 * b * B) ^ B := by
        refine sum_le_sum fun κ _ => (sum_phiW_le (Nat.cast_nonneg b)
          (fun z => zero_le_one.trans (one_le_hfun b B ℓ n κ z)) B B le_rfl).trans ?_
        refine pow_le_pow_left₀ (add_nonneg (by positivity)
          (sum_nonneg fun z _ => zero_le_one.trans (one_le_hfun b B ℓ n κ z))) ?_ B
        have := sum_hfun_le b B ℓ n κ
        nlinarith
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
        push_cast
        rw [← pow_mul]

/-! ### Coverage of every family of subcubes -/

/-- Markov for an exponential sum: few `ρ` have a small sum. -/
private theorem markov_count {n B : ℕ} (Y : Fin B → ℝ) (s : ℝ) :
    ((univ.filter fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < s).card : ℝ) ≤
      exp s * (∑ i, exp (-Y i)) ^ n := by
  have hpow : (∑ i, exp (-Y i)) ^ n = ∑ ρ : Fin n → Fin B, exp (-∑ j, Y (ρ j)) := by
    rw [sum_pow', Fintype.piFinset_univ]
    refine sum_congr rfl fun ρ _ => ?_
    rw [← exp_sum, ← sum_neg_distrib]
  rw [hpow, mul_sum]
  calc ((univ.filter fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < s).card : ℝ)
      = ∑ ρ ∈ univ.filter (fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < s), (1 : ℝ) := by simp
    _ ≤ ∑ ρ ∈ univ.filter (fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < s),
          exp s * exp (-∑ j, Y (ρ j)) := by
        refine sum_le_sum fun ρ hρ => ?_
        rw [← exp_add]
        exact one_le_exp (by linarith [(mem_filter.mp hρ).2])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- **Coverage.** For dimension-`ℓ` subcubes `c i` on the rows of `R`, some list member
dominates `b λ`, `λ_z = ∑_{i ∈ R} P_{c i}(z)`. Needs `b^4 ≤ 2^ℓ`, `8 B ≤ n b²`. -/
theorem exists_hfun_cover (b B ℓ n : ℕ) (hb : 1 ≤ b) (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ)
    (hcube : b ^ 4 ≤ 2 ^ ℓ) (hn : 8 * B ≤ n * b ^ 2) (R : Finset (Fin B)) (c : Fin B → Cube b) :
    ∃ κ : Fin n → Cube b, ∀ z, (b : ℝ) * ∑ i ∈ R, cubeMass ℓ (c i) z ≤ hfun b B ℓ n κ z := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn; omega
    · exact h
  -- the dummy cube has no free coordinate
  let dummy : Cube b := fun _ => some false
  have hdummy : ∀ z, cubeMass ℓ dummy z = 0 := by
    intro z
    have : freeCount dummy = 0 := by simp [freeCount, dummy]
    simp [cubeMass, this, show (0 : ℕ) ≠ ℓ by omega]
  let P : Fin B → Word b → ℝ := fun i z => if i ∈ R then cubeMass ℓ (c i) z else 0
  let κρ : (Fin n → Fin B) → Fin n → Cube b := fun ρ j => if ρ j ∈ R then c (ρ j) else dummy
  have hκρ : ∀ ρ j z, cubeMass ℓ (κρ ρ j) z = P (ρ j) z := by
    intro ρ j z
    simp only [κρ, P]
    split_ifs <;> simp [hdummy]
  let lam : Word b → ℝ := fun z => ∑ i ∈ R, cubeMass ℓ (c i) z
  have hlamP : ∀ z, lam z = ∑ i, P i z := by
    intro z; simp only [lam, P]; rw [sum_ite_mem, univ_inter]
  let bad : Word b → (Fin n → Fin B) → Prop := fun z ρ =>
    1 < (b : ℝ) * lam z ∧ ∑ j, (2 : ℝ) ^ ℓ * P (ρ j) z < (n * (2 ^ ℓ * lam z / B)) / 2
  have hM : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcount : ∀ z, ((univ.filter fun ρ => bad z ρ).card : ℝ) ≤
      (B : ℝ) ^ n * exp (-(b : ℝ)) := by
    intro z
    by_cases hz : 1 < (b : ℝ) * lam z
    swap
    · have : univ.filter (fun ρ => bad z ρ) = ∅ := filter_eq_empty_iff.mpr fun ρ _ h => hz h.1
      rw [this, card_empty, Nat.cast_zero]
      positivity
    -- Y_i ∈ {0, 1}
    let Y : Fin B → ℝ := fun i => 2 ^ ℓ * P i z
    have hY : ∀ i, Y i = 0 ∨ Y i = 1 := by
      intro i
      simp only [Y, P, cubeMass]
      split_ifs <;> simp
    set μ1 := 2 ^ ℓ * lam z / B with hμ1
    have hsumY : ∑ i, Y i = B * μ1 := by
      simp only [Y, hμ1, ← mul_sum, ← hlamP]
      field_simp
    have hexp : ∑ i, exp (-Y i) ≤ B * exp (-(1 - exp (-1)) * μ1) := by
      have hpt : ∀ i, exp (-Y i) = 1 - (1 - exp (-1)) * Y i := by
        intro i
        rcases hY i with h | h <;> rw [h] <;> simp
      simp only [hpt, sum_sub_distrib, ← mul_sum, hsumY, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have := add_one_le_exp (-(1 - exp (-1)) * μ1)
      have hBnn : (0 : ℝ) ≤ B := hBr.le
      nlinarith
    have hfilt : univ.filter (fun ρ => bad z ρ) ⊆
        univ.filter fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < n * μ1 / 2 := by
      intro ρ hρ
      simp only [mem_filter, mem_univ, true_and] at hρ ⊢
      exact hρ.2
    have hm := markov_count (n := n) Y (n * μ1 / 2)
    have hμpos : 8 * b ≤ n * μ1 := by
      -- n μ1 = n 2^ℓ λ / B ≥ n b^4 / (b B) ≥ 8 b
      have hlam : 1 / (b : ℝ) < lam z := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have h4 : ((b : ℝ)) ^ 4 ≤ 2 ^ ℓ := by exact_mod_cast hcube
      have hnb : (8 : ℝ) * B ≤ n * b ^ 2 := by exact_mod_cast hn
      rw [hμ1]
      rw [show (n : ℝ) * (2 ^ ℓ * lam z / B) = n * 2 ^ ℓ * lam z / B by ring,
        le_div_iff₀ hBr]
      have hl0 : 0 ≤ lam z := sum_nonneg fun i _ => cubeMass_nonneg ℓ _ z
      calc 8 * (b : ℝ) * B ≤ n * b ^ 2 * b := by nlinarith
        _ = n * b ^ 4 * (1 / b) := by field_simp
        _ ≤ n * 2 ^ ℓ * lam z := by
          apply mul_le_mul _ hlam.le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
    calc ((univ.filter fun ρ => bad z ρ).card : ℝ)
        ≤ ((univ.filter fun ρ : Fin n → Fin B => ∑ j, Y (ρ j) < n * μ1 / 2).card : ℝ) := by
          exact_mod_cast card_le_card hfilt
      _ ≤ exp (n * μ1 / 2) * (∑ i, exp (-Y i)) ^ n := hm
      _ ≤ exp (n * μ1 / 2) * (B * exp (-(1 - exp (-1)) * μ1)) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hexp n)
            (by positivity)
      _ = (B : ℝ) ^ n * exp (-(n * μ1) * (1 / 2 - exp (-1))) := by
          rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
          congr 2; ring
      _ ≤ (B : ℝ) ^ n * exp (-(b : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
          have he : exp (-1) ≤ 3 / 8 := by
            rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
            linarith [exp_one_gt_d9]
          nlinarith
  -- union bound
  have hunion : ((univ.filter fun ρ : Fin n → Fin B => ∃ z, bad z ρ).card : ℝ) <
      (univ : Finset (Fin n → Fin B)).card := by
    have h1 : univ.filter (fun ρ : Fin n → Fin B => ∃ z, bad z ρ) ⊆
        univ.biUnion fun z => univ.filter fun ρ => bad z ρ := by
      intro ρ hρ
      obtain ⟨z, hz⟩ := (mem_filter.mp hρ).2
      exact mem_biUnion.mpr ⟨z, mem_univ _, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    calc ((univ.filter fun ρ : Fin n → Fin B => ∃ z, bad z ρ).card : ℝ)
        ≤ ∑ z : Word b, ((univ.filter fun ρ => bad z ρ).card : ℝ) := by
          exact_mod_cast (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ _z : Word b, (B : ℝ) ^ n * exp (-(b : ℝ)) := sum_le_sum fun z _ => hcount z
      _ = (2 : ℝ) ^ b * exp (-(b : ℝ)) * (B : ℝ) ^ n := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
      _ < 1 * (B : ℝ) ^ n := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_add]
          rw [exp_lt_one_iff]
          have := log_two_lt_d9
          have : (0 : ℝ) < b := by linarith
          nlinarith
      _ = _ := by simp
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ (univ : Finset (Fin n → Fin B)),
      ρ ∉ univ.filter fun ρ : Fin n → Fin B => ∃ z, bad z ρ := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have : (univ : Finset (Fin n → Fin B)) ⊆ univ.filter fun ρ => ∃ z, bad z ρ :=
      fun ρ hρ => h ρ hρ
    have := card_le_card this
    have : ((univ : Finset (Fin n → Fin B)).card : ℝ) ≤
        ((univ.filter fun ρ : Fin n → Fin B => ∃ z, bad z ρ).card : ℝ) := by exact_mod_cast this
    linarith
  refine ⟨κρ ρ, fun z => ?_⟩
  simp only [mem_filter, mem_univ, true_and, not_exists] at hρ
  have hgood := hρ z
  unfold hfun
  simp only [hκρ]
  have hl0 : 0 ≤ lam z := sum_nonneg fun i _ => cubeMass_nonneg ℓ _ z
  have hS0 : 0 ≤ ∑ j, P (ρ j) z := sum_nonneg fun j _ => by
    simp only [P]; split_ifs <;> simp [cubeMass_nonneg]
  by_cases hz : 1 < (b : ℝ) * lam z
  · have hnot : ¬ (∑ j, (2 : ℝ) ^ ℓ * P (ρ j) z < (n * (2 ^ ℓ * lam z / B)) / 2) :=
      fun h => hgood ⟨hz, h⟩
    push Not at hnot
    rw [← mul_sum] at hnot
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
    have key : lam z ≤ 2 * (B / n) * ∑ j, P (ρ j) z := by
      have : (n : ℝ) * (2 ^ ℓ * lam z / B) / 2 = 2 ^ ℓ * (n * lam z / (2 * B)) := by ring
      rw [this] at hnot
      have h2 := le_of_mul_le_mul_left hnot hM
      rw [div_le_iff₀ (by positivity)] at h2
      rw [show 2 * ((B : ℝ) / n) * ∑ j, P (ρ j) z = (2 * B * ∑ j, P (ρ j) z) / n by ring,
        le_div_iff₀ hnr]
      linarith
    show (b : ℝ) * lam z ≤ _
    nlinarith
  · push Not at hz
    show (b : ℝ) * lam z ≤ _
    have : 0 ≤ 2 * (b : ℝ) * ((B : ℝ) / n) * ∑ j, P (ρ j) z := by positivity
    linarith

end

end ReadPrice

end SelectiveLookup
