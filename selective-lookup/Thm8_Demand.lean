module

public import Thm8_Poly
public import EvenPairing

/-!
# Theorem 8: multiplicity demands and the inverse-weight atom bound

Independent rows with laws `p i` (product law `drawMass p`). For a demand `d : A → ℕ`
the probability that every word `z` occurs at least `d z` times among the rows of `R`
is at most `∏_z λ_z ^ d z`, `λ_z = ∑_{i ∈ R} p i z`. The proof bounds the indicator
by `∏_z binom(cnt_z, d_z)`, expands into products of row indicators over disjoint row
sets and uses independence.

The atom bound (paper, "A common weight for every cylinder"): if the weight satisfies
`W ≥ b^(m - |D_R|) ∏_{z ∈ D_R} max(1, b λ_z)` on the support, where `D_R` is the set of
distinct free-row words and `m = |R|`, then for every set `T`,
`E[1[S_R = T] / W] ≤ e^m b^(-m)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

/-- Number of rows of `R` carrying the word `z`. -/
def cnt (R : Finset I) (x : I → A) (z : A) : ℕ := ∑ i ∈ R, if x i = z then 1 else 0

omit [Fintype I] [Fintype A] in
theorem cnt_eq_card (R : Finset I) (x : I → A) (z : A) :
    cnt R x z = (R.filter fun i => x i = z).card := by
  rw [cnt, card_filter]

/-- Independence: the expectation of a product of coordinate functions factorizes. -/
theorem drawMass_prod (p : I → A → ℝ) (f : I → A → ℝ) :
    ∑ x : I → A, drawMass p x * ∏ i, f i (x i) = ∏ i, ∑ a, p i a * f i a := by
  rw [prod_univ_sum (fun _ => (univ : Finset A)), Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [drawMass, ← prod_mul_distrib]

omit [Fintype I] [Fintype A] in
theorem choose_cnt (R : Finset I) (x : I → A) (z : A) (d : ℕ) :
    ((cnt R x z).choose d : ℝ) =
      ∑ S ∈ powersetCard d R, ∏ i ∈ S, (if x i = z then (1 : ℝ) else 0) := by
  rw [sum_congr rfl fun S _ => Finset.prod_boole (s := S) (p := fun i => x i = z)]
  rw [sum_boole, cnt_eq_card, ← card_powersetCard]
  congr 2
  ext S
  simp only [mem_powersetCard, mem_filter, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i hi => (h1 hi).1, h2⟩, fun i hi => (h1 hi).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i hi => ⟨h1 hi, h3 i hi⟩, h2⟩

omit [Fintype I] in
theorem sum_powersetCard_prod_le (R : Finset I) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ d : ℕ, ∑ S ∈ powersetCard d R, ∏ i ∈ S, a i ≤ (∑ i ∈ R, a i) ^ d := by
  induction R using Finset.induction_on with
  | empty =>
    intro d
    cases d with
    | zero => simp
    | succ d => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | insert x R hx ih =>
    intro d
    cases d with
    | zero => simp
    | succ d =>
      have hdisj : Disjoint (powersetCard (d + 1) R) ((powersetCard d R).image (insert x)) := by
        rw [disjoint_left]
        intro S hS hS'
        obtain ⟨T, _, rfl⟩ := mem_image.mp hS'
        exact hx ((mem_powersetCard.mp hS).1 (mem_insert_self x T))
      have hinj : Set.InjOn (insert x) (powersetCard d R : Set (Finset I)) := by
        intro T hT T' hT' h
        have h1 : x ∉ T := fun h' => hx ((mem_powersetCard.mp hT).1 h')
        have h2 : x ∉ T' := fun h' => hx ((mem_powersetCard.mp hT').1 h')
        rw [← erase_insert h1, ← erase_insert h2, h]
      rw [powersetCard_succ_insert hx, sum_union hdisj, sum_image hinj, sum_insert hx]
      have himg : ∑ T ∈ powersetCard d R, ∏ i ∈ insert x T, a i =
          a x * ∑ T ∈ powersetCard d R, ∏ i ∈ T, a i := by
        rw [mul_sum]
        refine sum_congr rfl fun T hT => ?_
        rw [prod_insert (fun h' => hx ((mem_powersetCard.mp hT).1 h'))]
      rw [himg]
      have hs : 0 ≤ ∑ i ∈ R, a i := sum_nonneg fun i _ => ha i
      have h1 := ih (d + 1)
      have h2 := ih d
      have hb : (∑ i ∈ R, a i) ^ (d + 1) + a x * (∑ i ∈ R, a i) ^ d ≤
          (a x + ∑ i ∈ R, a i) ^ (d + 1) := by
        have key : ∀ n : ℕ, (∑ i ∈ R, a i) ^ (n + 1) + a x * (n + 1) * (∑ i ∈ R, a i) ^ n ≤
            (a x + ∑ i ∈ R, a i) ^ (n + 1) := by
          intro n
          induction n with
          | zero => simp; linarith
          | succ n ihn =>
            have hax := ha x
            have hpow : 0 ≤ (∑ i ∈ R, a i) ^ n := pow_nonneg hs n
            calc (∑ i ∈ R, a i) ^ (n + 1 + 1) + a x * (↑(n + 1) + 1) * (∑ i ∈ R, a i) ^ (n + 1)
                ≤ ((∑ i ∈ R, a i) ^ (n + 1) + a x * (n + 1) * (∑ i ∈ R, a i) ^ n) *
                    (a x + ∑ i ∈ R, a i) := by
                  push_cast
                  rw [pow_succ, pow_succ]
                  nlinarith [mul_nonneg (mul_nonneg hax hax) hpow,
                    mul_nonneg (mul_nonneg hax hpow) hs]
              _ ≤ (a x + ∑ i ∈ R, a i) ^ (n + 1) * (a x + ∑ i ∈ R, a i) :=
                  mul_le_mul_of_nonneg_right ihn (by linarith)
              _ = _ := by ring
        have := key d
        have hd : a x * (∑ i ∈ R, a i) ^ d ≤ a x * (d + 1) * (∑ i ∈ R, a i) ^ d := by
          nlinarith [mul_nonneg (mul_nonneg (ha x) (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
            (pow_nonneg hs d)]
        linarith
      calc ∑ S ∈ powersetCard (d + 1) R, ∏ i ∈ S, a i + a x * ∑ T ∈ powersetCard d R, ∏ i ∈ T, a i
          ≤ (∑ i ∈ R, a i) ^ (d + 1) + a x * (∑ i ∈ R, a i) ^ d := by
            have := ha x
            nlinarith
        _ ≤ _ := hb

/-- One row carrying the demands of several words: at most one word can be met. -/
private theorem row_demand_le (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (Z : Finset A) :
    ∑ a, q a * ∏ z ∈ Z, (if a = z then (1 : ℝ) else 0) ≤ ∏ z ∈ Z, q z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp [hq1]
  have hL : ∀ a, ∏ z ∈ Z, (if a = z then (1 : ℝ) else 0) =
      (if a = z₀ then (1 : ℝ) else 0) * ∏ z ∈ Z.erase z₀, (if a = z then (1 : ℝ) else 0) :=
    fun a => (mul_prod_erase Z (fun z => if a = z then (1 : ℝ) else 0) hz₀).symm
  rw [← mul_prod_erase Z q hz₀]
  simp only [hL]
  have hrow : ∀ a, q a * ((if a = z₀ then (1 : ℝ) else 0) *
      ∏ z ∈ Z.erase z₀, (if a = z then (1 : ℝ) else 0)) =
      if a = z₀ then q z₀ * ∏ z ∈ Z.erase z₀, (if z₀ = z then (1 : ℝ) else 0) else 0 := by
    intro a
    by_cases ha : a = z₀
    · subst ha; simp
    · simp [ha]
  simp only [hrow, Fintype.sum_ite_eq']
  refine mul_le_mul_of_nonneg_left ?_ (hq z₀)
  rcases (Z.erase z₀).eq_empty_or_nonempty with h | ⟨z₁, hz₁⟩
  · simp [h]
  · have hne : z₀ ≠ z₁ := fun e => (ne_of_mem_erase hz₁) e.symm
    rw [prod_eq_zero hz₁ (by simp [hne])]
    exact prod_nonneg fun z _ => hq z

/-- **Demand bound.** Probability that each word `z` occurs at least `d z` times
among the rows of `R` is at most `∏_z (∑_{i ∈ R} p i z) ^ d z`. -/
theorem demand_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (R : Finset I) (d : A → ℕ) :
    ∑ x : I → A, drawMass p x * (if ∀ z, d z ≤ cnt R x z then (1 : ℝ) else 0) ≤
      ∏ z, (∑ i ∈ R, p i z) ^ d z := by
  have hD : ∀ x, 0 ≤ drawMass p x := fun x => prod_nonneg fun i _ => hp i (x i)
  -- pointwise binomial domination and expansion
  have hpt : ∀ x : I → A, (if ∀ z, d z ≤ cnt R x z then (1 : ℝ) else 0) ≤
      ∑ Sf ∈ Fintype.piFinset (fun z => powersetCard (d z) R),
        ∏ z, ∏ i ∈ Sf z, (if x i = z then (1 : ℝ) else 0) := by
    intro x
    rw [← prod_univ_sum (fun z => powersetCard (d z) R)
      (fun z S => ∏ i ∈ S, (if x i = z then (1 : ℝ) else 0))]
    simp only [← choose_cnt]
    split_ifs with h
    · calc (1 : ℝ) = ∏ _z : A, (1 : ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun z _ => by
            exact_mod_cast Nat.choose_pos (h z)
    · exact prod_nonneg fun _ _ => Nat.cast_nonneg _
  -- expectation of a single family
  have hfam : ∀ Sf : A → Finset I, ∑ x : I → A, drawMass p x *
      ∏ z, ∏ i ∈ Sf z, (if x i = z then (1 : ℝ) else 0) ≤ ∏ z, ∏ i ∈ Sf z, p i z := by
    intro Sf
    have hswap : ∀ (φ : I → A → ℝ), ∏ z, ∏ i ∈ Sf z, φ i z =
        ∏ i, ∏ z ∈ univ.filter (fun z => i ∈ Sf z), φ i z := by
      intro φ
      simp only [prod_filter]
      rw [prod_comm]
      refine prod_congr rfl fun z _ => ?_
      rw [← prod_filter]
      exact prod_congr (by ext; simp) fun _ _ => rfl
    rw [hswap (fun i z => p i z)]
    simp only [hswap (fun i z => if _ = z then (1 : ℝ) else 0)]
    rw [drawMass_prod p (fun i a => ∏ z ∈ univ.filter (fun z => i ∈ Sf z),
      (if a = z then (1 : ℝ) else 0))]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun a _ =>
        mul_nonneg (hp i a) (prod_nonneg fun z _ => by positivity))
      fun i _ => row_demand_le (p i) (hp i) (hp1 i) _
  calc ∑ x : I → A, drawMass p x * (if ∀ z, d z ≤ cnt R x z then (1 : ℝ) else 0)
      ≤ ∑ x : I → A, drawMass p x * ∑ Sf ∈ Fintype.piFinset (fun z => powersetCard (d z) R),
          ∏ z, ∏ i ∈ Sf z, (if x i = z then (1 : ℝ) else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hD x)
    _ = ∑ Sf ∈ Fintype.piFinset (fun z => powersetCard (d z) R), ∑ x : I → A, drawMass p x *
          ∏ z, ∏ i ∈ Sf z, (if x i = z then (1 : ℝ) else 0) := by
        simp only [mul_sum]; rw [sum_comm]
    _ ≤ ∑ Sf ∈ Fintype.piFinset (fun z => powersetCard (d z) R), ∏ z, ∏ i ∈ Sf z, p i z :=
        sum_le_sum fun Sf _ => hfam Sf
    _ = ∏ z, ∑ S ∈ powersetCard (d z) R, ∏ i ∈ S, p i z :=
        (prod_univ_sum (fun z => powersetCard (d z) R) (fun z S => ∏ i ∈ S, p i z)).symm
    _ ≤ _ := prod_le_prod₀ (fun z _ => sum_nonneg fun S _ => prod_nonneg fun i _ => hp i z)
        fun z _ => sum_powersetCard_prod_le R (fun i => p i z) (fun i => hp i z) (d z)

/-! ### The atom bound -/

/-- Loads of the free rows. -/
def load (p : I → A → ℝ) (R : Finset I) (z : A) : ℝ := ∑ i ∈ R, p i z

omit [Fintype I] in
theorem load_sum (p : I → A → ℝ) (hp1 : ∀ i, ∑ a, p i a = 1) (R : Finset I) :
    ∑ z, load p R z = R.card := by
  unfold load
  rw [sum_comm]
  simp [hp1]

omit [Fintype I] in
theorem odd_cnt_iff (R : Finset I) (x : I → A) (z : A) :
    z ∈ fiberOdd R x ↔ Odd (cnt R x z) := by
  simp [fiberOdd, cnt]

/-- **Atom bound.** -/
theorem atom_le [DecidableEq A] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (R : Finset I) (W : (I → A) → ℝ) (b : ℝ) (hb : 1 ≤ b)
    (hW : ∀ x, 0 < drawMass p x → b ^ (R.card - (R.image x).card) *
      ∏ z ∈ R.image x, max 1 (b * load p R z) ≤ W x) (T : Finset A) :
    ∑ x : I → A, drawMass p x * (if fiberOdd R x = T then (W x)⁻¹ else 0) ≤
      exp R.card / b ^ R.card := by
  set m := R.card
  set lam := load p R with hlam
  have hlam0 : ∀ z, 0 ≤ lam z := fun z => sum_nonneg fun i _ => hp i z
  set κ : A → ℝ := fun z => max (1 / b) (lam z) with hκ
  have hb0 : 0 < b := by linarith
  have hκpos : ∀ z, 0 < κ z := fun z => lt_max_of_lt_left (by positivity)
  have hD : ∀ x, 0 ≤ drawMass p x := fun x => prod_nonneg fun i _ => hp i (x i)
  -- demand indicator for (T, J)
  let dem (J : Finset A) : A → ℕ := fun z => if z ∈ T then 1 else if z ∈ J then 2 else 0
  let ev (J : Finset A) (x : I → A) : ℝ := if ∀ z, dem J z ≤ cnt R x z then 1 else 0
  -- pointwise bound
  have hpt : ∀ x, 0 < drawMass p x → (if fiberOdd R x = T then (W x)⁻¹ else 0) ≤
      ∑ J ∈ (univ \ T).powerset, ev J x * (b ^ m)⁻¹ *
        ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹) := by
    intro x hx
    split_ifs with hT
    swap
    · exact sum_nonneg fun J _ => mul_nonneg (mul_nonneg (by unfold ev; split_ifs <;> norm_num)
        (by positivity)) (mul_nonneg (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le))
          (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le)))
    set D := R.image x
    have hTD : T ⊆ D := by
      intro z hz
      rw [← hT, odd_cnt_iff] at hz
      obtain ⟨i, hi, hix⟩ : ∃ i ∈ R, x i = z := by
        by_contra h
        simp only [not_exists, not_and] at h
        have : cnt R x z = 0 := sum_eq_zero fun i hi => by simp [h i hi]
        rw [this] at hz
        exact Nat.not_odd_zero hz
      exact mem_image.mpr ⟨i, hi, hix⟩
    set J := D \ T
    have hJ : J ∈ (univ \ T).powerset := by
      rw [mem_powerset]
      intro z hz
      simp only [J, mem_sdiff] at hz
      simp [hz.2]
    refine le_trans ?_ (single_le_sum (f := fun J => ev J x * (b ^ m)⁻¹ *
      ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹)) (fun J _ => mul_nonneg (mul_nonneg
        (by unfold ev; split_ifs <;> norm_num) (by positivity))
        (mul_nonneg (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le))
          (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le)))) hJ)
    have hodd : ∀ z, z ∈ T ↔ Odd (cnt R x z) := fun z => by rw [← hT, odd_cnt_iff]
    have hev : ev J x = 1 := by
      have hall : ∀ z, dem J z ≤ cnt R x z := by
        intro z
        simp only [dem]
        by_cases hzT : z ∈ T
        · simp only [hzT, ite_true]
          exact ((hodd z).mp hzT).pos
        · simp only [hzT, ite_false]
          split_ifs with hzJ
          · simp only [J, mem_sdiff, D, mem_image] at hzJ
            obtain ⟨⟨i, hi, hix⟩, _⟩ := hzJ
            have hpos : 0 < cnt R x z := by
              unfold cnt
              exact sum_pos' (fun _ _ => by positivity) ⟨i, hi, by simp [hix]⟩
            rcases Nat.even_or_odd (cnt R x z) with he | ho
            · obtain ⟨k, hk⟩ := he; omega
            · exact absurd ((hodd z).mpr ho) hzT
          · exact Nat.zero_le _
      simp only [ev, hall, implies_true, ite_true]
    rw [hev, one_mul]
    -- weight lower bound
    have hWx := hW x hx
    have hprod : b ^ (m - D.card) * ∏ z ∈ D, max 1 (b * lam z) = b ^ m * ∏ z ∈ D, κ z := by
      have hDm : D.card ≤ m := card_image_le
      have hfac : ∀ z, max 1 (b * lam z) = b * κ z := by
        intro z
        simp only [κ]
        rw [mul_max_of_nonneg _ _ hb0.le, mul_one_div_cancel hb0.ne']
      simp only [hfac, prod_mul_distrib, prod_const]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hDm]
    rw [hprod] at hWx
    have hDsplit : ∏ z ∈ D, κ z = (∏ z ∈ T, κ z) * ∏ z ∈ J, κ z := by
      rw [← prod_union disjoint_sdiff, union_sdiff_of_subset hTD]
    rw [hDsplit] at hWx
    have hpos : 0 < b ^ m * ((∏ z ∈ T, κ z) * ∏ z ∈ J, κ z) :=
      mul_pos (pow_pos hb0 m) (mul_pos (prod_pos fun z _ => hκpos z) (prod_pos fun z _ => hκpos z))
    calc (W x)⁻¹ ≤ (b ^ m * ((∏ z ∈ T, κ z) * ∏ z ∈ J, κ z))⁻¹ := inv_anti₀ hpos hWx
      _ = _ := by rw [mul_inv, mul_inv]
  -- integrate
  have hdem : ∀ J ∈ (univ \ T).powerset, ∑ x : I → A, drawMass p x * ev J x ≤
      (∏ z ∈ T, lam z) * ∏ z ∈ J, lam z ^ 2 := by
    intro J hJ
    have hJT : Disjoint J T := by
      rw [mem_powerset] at hJ
      exact disjoint_left.mpr fun z hz hzT => (mem_sdiff.mp (hJ hz)).2 hzT
    refine (demand_le p hp hp1 R (dem J)).trans (le_of_eq ?_)
    have : ∀ z, lam z ^ dem J z = (if z ∈ T then lam z else 1) *
        (if z ∈ J then lam z ^ 2 else 1) := by
      intro z
      simp only [dem]
      by_cases hzT : z ∈ T
      · have : z ∉ J := fun h => disjoint_left.mp hJT h hzT
        simp [hzT, this]
      · by_cases hzJ : z ∈ J <;> simp [hzT, hzJ]
    show ∏ z, lam z ^ dem J z = (∏ z ∈ T, lam z) * ∏ z ∈ J, lam z ^ 2
    rw [prod_congr rfl fun z _ => this z, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      univ_inter, univ_inter]
  calc ∑ x : I → A, drawMass p x * (if fiberOdd R x = T then (W x)⁻¹ else 0)
      ≤ ∑ x : I → A, drawMass p x * ∑ J ∈ (univ \ T).powerset, ev J x * (b ^ m)⁻¹ *
          ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹) := by
        refine sum_le_sum fun x _ => ?_
        rcases (hD x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hpt x h) (hD x)
    _ = ∑ J ∈ (univ \ T).powerset, (∑ x : I → A, drawMass p x * ev J x) * (b ^ m)⁻¹ *
          ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹) := by
        simp only [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ J ∈ (univ \ T).powerset, (b ^ m)⁻¹ * ∏ z ∈ J, lam z := by
        refine sum_le_sum fun J hJ => ?_
        have hTκ : (∏ z ∈ T, lam z) * (∏ z ∈ T, κ z)⁻¹ ≤ 1 := by
          rw [← prod_inv_distrib, ← prod_mul_distrib]
          refine prod_le_one₀ (fun z _ => mul_nonneg (hlam0 z) (inv_nonneg.mpr (hκpos z).le))
            fun z _ => ?_
          rw [mul_inv_le_iff₀ (hκpos z), one_mul]
          exact le_max_right _ _
        have hJκ : (∏ z ∈ J, lam z ^ 2) * (∏ z ∈ J, κ z)⁻¹ ≤ ∏ z ∈ J, lam z := by
          rw [← prod_inv_distrib, ← prod_mul_distrib]
          refine prod_le_prod₀ (fun z _ => mul_nonneg (sq_nonneg _)
            (inv_nonneg.mpr (hκpos z).le)) fun z _ => ?_
          rw [mul_inv_le_iff₀ (hκpos z), sq]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hlam0 z)
        have hA : 0 ≤ (∏ z ∈ T, lam z) * (∏ z ∈ T, κ z)⁻¹ :=
          mul_nonneg (prod_nonneg fun z _ => hlam0 z)
            (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le))
        have hB : 0 ≤ (∏ z ∈ J, lam z ^ 2) * (∏ z ∈ J, κ z)⁻¹ :=
          mul_nonneg (prod_nonneg fun z _ => sq_nonneg _)
            (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le))
        have hbm : 0 ≤ (b ^ m)⁻¹ := by positivity
        calc (∑ x : I → A, drawMass p x * ev J x) * (b ^ m)⁻¹ *
              ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹)
            ≤ ((∏ z ∈ T, lam z) * ∏ z ∈ J, lam z ^ 2) * (b ^ m)⁻¹ *
              ((∏ z ∈ T, κ z)⁻¹ * (∏ z ∈ J, κ z)⁻¹) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdem J hJ) hbm)
                (mul_nonneg (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le))
                  (inv_nonneg.mpr (prod_nonneg fun z _ => (hκpos z).le)))
          _ = (b ^ m)⁻¹ * (((∏ z ∈ T, lam z) * (∏ z ∈ T, κ z)⁻¹) *
                ((∏ z ∈ J, lam z ^ 2) * (∏ z ∈ J, κ z)⁻¹)) := by ring
          _ ≤ (b ^ m)⁻¹ * (1 * ∏ z ∈ J, lam z) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hTκ hJκ hB zero_le_one) hbm
          _ = _ := by ring
    _ = (b ^ m)⁻¹ * ∏ z ∈ univ \ T, (1 + lam z) := by rw [← mul_sum, prod_one_add]
    _ ≤ (b ^ m)⁻¹ * exp (∑ z ∈ univ \ T, lam z) :=
        mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum _ hlam0) (by positivity)
    _ ≤ (b ^ m)⁻¹ * exp m := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        rw [← load_sum p hp1 R]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hlam0 z
    _ = _ := by rw [div_eq_inv_mul]

end

end ReadPrice

end SelectiveLookup
