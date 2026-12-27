module

public import Thm6B_Scale

/-!
# Theorem 6, linear layers: the third parity layer

The second layer is given abstractly: `S` scales, `G i` gates at scale `i`, and the
parity `od X i g` of gate `g` of scale `i` at the input `X`. A third-layer row
(`ω : Ω3 R G`) picks, for each of `R` repetitions and each scale, one gate and an
inclusion bit, and computes the parity of the included gates (`row3`). Its mean sign
over a uniform choice is `∏_r ∏_i (1 - frac_i)` (`expect_row3`), which lies in
`[0, (7/8)^R]` as soon as one scale has at least `1/8` odd gates (`mu_le`).
Hoeffding over `v` independent rows and a union bound over inputs grouped by weight
give `stage3`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

variable {S : ℕ} {G : Fin S → ℕ}

/-- The choices of one third-layer row. -/
abbrev Ω3 (R : ℕ) (G : Fin S → ℕ) : Type := Fin R → (i : Fin S) → Fin (G i) × Bool

/-- A third-layer row: the parity of the included picked gates. -/
def row3 {R : ℕ} {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (ω : Ω3 R G)
    (X : α → Bool) : Bool :=
  decide ((univ.filter fun q : Fin R × Fin S =>
    (ω q.1 q.2).2 = true ∧ od X q.2 (ω q.1 q.2).1 = true).card % 2 = 1)

/-- The number of odd gates of scale `i` at `X`. -/
def nOdd {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (X : α → Bool)
    (i : Fin S) : ℕ :=
  (univ.filter fun g => od X i g = true).card

/-- The mean sign of a row. -/
def mu {α : Type} (R : ℕ) (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (X : α → Bool) : ℝ :=
  ∏ _r : Fin R, ∏ i, (1 - (nOdd od X i : ℝ) / G i)

theorem sign_row3 {R : ℕ} {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool)
    (ω : Ω3 R G) (X : α → Bool) :
    tableSign (row3 od ω X) = ∏ r, ∏ i,
      if (ω r i).2 = true ∧ od X i (ω r i).1 = true then (-1 : ℝ) else 1 := by
  unfold row3
  rw [sign_parity, ← Fintype.prod_prod_type']

theorem sum_pick {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (X : α → Bool)
    (i : Fin S) :
    (∑ c : Fin (G i) × Bool, if c.2 = true ∧ od X i c.1 = true then (-1 : ℝ) else 1) =
      2 * G i * (1 - (nOdd od X i : ℝ) / G i) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, false_and, ↓reduceIte, true_and]
  have h := sum_tableSign (fun g : Fin (G i) => od X i g)
  rw [Fintype.card_fin] at h
  have e : (∑ g : Fin (G i), ((if od X i g = true then (-1 : ℝ) else 1) + 1)) =
      (∑ g : Fin (G i), tableSign (od X i g)) + G i := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  rw [e, h]
  unfold nOdd wt
  rcases Nat.eq_zero_or_pos (G i) with h0 | h0
  · simp [h0]
  · have : (G i : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    ring

theorem card_Ω3 (R : ℕ) (G : Fin S → ℕ) :
    (Fintype.card (Ω3 R G) : ℝ) = ∏ _r : Fin R, ∏ i, (2 * G i : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.card_pi]
  push_cast
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

theorem sum_row3 {R : ℕ} {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool)
    (X : α → Bool) :
    (∑ ω : Ω3 R G, tableSign (row3 od ω X)) = Fintype.card (Ω3 R G) * mu R od X := by
  simp_rw [sign_row3]
  rw [← Fintype.prod_sum (fun (r : Fin R) (ωr : (i : Fin S) → Fin (G i) × Bool) =>
    ∏ i, if (ωr i).2 = true ∧ od X i (ωr i).1 = true then (-1 : ℝ) else 1)]
  simp_rw [← Fintype.prod_sum (fun (i : Fin S) (c : Fin (G i) × Bool) =>
    if c.2 = true ∧ od X i c.1 = true then (-1 : ℝ) else 1)]
  simp_rw [sum_pick]
  rw [card_Ω3, mu, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_mul_distrib]

theorem expect_row3 {R : ℕ} {α : Type} [∀ i, NeZero (G i)]
    (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (X : α → Bool) :
    Finset.expect (univ : Finset (Ω3 R G)) (fun ω => tableSign (row3 od ω X)) = mu R od X := by
  rw [expect_eq_sum_div_card, sum_row3, card_univ]
  have : (0 : ℝ) < Fintype.card (Ω3 R G) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem nOdd_le {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (X : α → Bool)
    (i : Fin S) : nOdd od X i ≤ G i := by
  unfold nOdd
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])

theorem factor_bounds {α : Type} (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool)
    (X : α → Bool) (i : Fin S) :
    0 ≤ 1 - (nOdd od X i : ℝ) / G i ∧ 1 - (nOdd od X i : ℝ) / G i ≤ 1 := by
  have hle : (nOdd od X i : ℝ) ≤ G i := by exact_mod_cast nOdd_le od X i
  constructor
  · rcases Nat.eq_zero_or_pos (G i) with h0 | h0
    · simp [h0]
    · have : (0 : ℝ) < G i := by exact_mod_cast h0
      rw [sub_nonneg, div_le_one this]
      exact hle
  · have : (0 : ℝ) ≤ (nOdd od X i : ℝ) / G i := by positivity
    linarith

theorem mu_nonneg {α : Type} (R : ℕ) (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool)
    (X : α → Bool) : 0 ≤ mu R od X :=
  prod_nonneg fun _ _ => prod_nonneg fun i _ => (factor_bounds od X i).1

theorem mu_le {α : Type} (R : ℕ) (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool)
    (X : α → Bool) (i₀ : Fin S) (hG0 : 0 < G i₀) (h₀ : G i₀ ≤ 8 * nOdd od X i₀) :
    mu R od X ≤ (7 / 8) ^ R := by
  unfold mu
  rw [prod_const, card_univ, Fintype.card_fin]
  apply pow_le_pow_left₀ (prod_nonneg fun i _ => (factor_bounds od X i).1)
  rw [← mul_prod_erase univ _ (mem_univ i₀)]
  have hi₀ : 1 - (nOdd od X i₀ : ℝ) / G i₀ ≤ 7 / 8 := by
    have hG : (G i₀ : ℝ) ≤ 8 * nOdd od X i₀ := by exact_mod_cast h₀
    have : (0 : ℝ) < G i₀ := by exact_mod_cast hG0
    have h1 : (1 : ℝ) / 8 ≤ (nOdd od X i₀ : ℝ) / G i₀ := by
      rw [div_le_div_iff₀ (by norm_num) this]
      linarith
    linarith
  have hrest : (∏ i ∈ univ.erase i₀, (1 - (nOdd od X i : ℝ) / G i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => (factor_bounds od X i).1) fun i _ => (factor_bounds od X i).2
  have hrest0 : 0 ≤ ∏ i ∈ univ.erase i₀, (1 - (nOdd od X i : ℝ) / G i) :=
    prod_nonneg fun i _ => (factor_bounds od X i).1
  calc (1 - (nOdd od X i₀ : ℝ) / G i₀) * ∏ i ∈ univ.erase i₀, (1 - (nOdd od X i : ℝ) / G i)
      ≤ 7 / 8 * 1 := mul_le_mul hi₀ hrest hrest0 (by norm_num)
    _ = 7 / 8 := mul_one _

/-- **Stage 3.** Third-layer rows under which, for every input of weight `t` in
`[tlo, thi]`, the row signs sum to `v · mu` up to `v · δ t`. -/
theorem stage3 {α : Type} [Fintype α] [DecidableEq α] (R v : ℕ) [∀ i, NeZero (G i)]
    (od : (α → Bool) → (i : Fin S) → Fin (G i) → Bool) (tlo thi : ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ t, 0 ≤ δ t)
    (hsum : (∑ t ∈ Icc tlo thi, (((Fintype.card α).choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(v * δ t ^ 2 / 2)))) < 1) :
    ∃ f3 : Fin v → Ω3 R G, ∀ X : α → Bool, tlo ≤ wt X → wt X ≤ thi →
      |(∑ p, tableSign (row3 od (f3 p) X)) - v * mu R od X| ≤ v * δ (wt X) := by
  by_contra hne
  push Not at hne
  set g : (α → Bool) → Fin v → Ω3 R G → ℝ := fun X _ ω => tableSign (row3 od ω X) with hg
  have hgb : ∀ X i ω, |g X i ω| ≤ 1 := by
    intro X i ω
    simp only [hg]
    unfold tableSign
    split_ifs <;> norm_num
  have hE : ∀ X, (∑ i : Fin v, Finset.expect univ (g X i)) = v * mu R od X := by
    intro X
    simp only [hg]
    rw [expect_row3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Up : (α → Bool) → Finset (Fin v → Ω3 R G) := fun X =>
    univ.filter fun ω => (∑ i, Finset.expect univ (g X i)) + v * δ (wt X) ≤ ∑ i, g X i (ω i)
  let Low : (α → Bool) → Finset (Fin v → Ω3 R G) := fun X =>
    univ.filter fun ω => ∑ i, g X i (ω i) ≤ (∑ i, Finset.expect univ (g X i)) - v * δ (wt X)
  set W := univ.filter fun X : α → Bool => tlo ≤ wt X ∧ wt X ≤ thi with hW
  have hsub : (univ : Finset (Fin v → Ω3 R G)) ⊆ W.biUnion fun X => Up X ∪ Low X := by
    intro ω _
    obtain ⟨X, h1, h2, h3⟩ := hne ω
    rw [mem_biUnion]
    refine ⟨X, by simp [hW, h1, h2], ?_⟩
    rw [mem_union]
    simp only [Up, Low, mem_filter, mem_univ, true_and, hE]
    simp only [hg]
    rcases lt_abs.mp h3 with h | h
    · left; linarith
    · right; linarith
  have hbound : ∀ X : α → Bool, ((Up X ∪ Low X).card : ℝ) ≤
      Fintype.card (Fin v → Ω3 R G) * (2 * Real.exp (-(v * δ (wt X) ^ 2 / 2))) := by
    intro X
    have hs : 0 ≤ (v : ℝ) * δ (wt X) := mul_nonneg (Nat.cast_nonneg _) (hδ _)
    have h1 := Thm6.hoeffding_count (g X) (hgb X) hs
    have h2 := Thm6.hoeffding_count_lower (g X) (hgb X) hs
    have he : Real.exp (-(((v : ℝ) * δ (wt X)) ^ 2) / (2 * Fintype.card (Fin v))) =
        Real.exp (-(v * δ (wt X) ^ 2 / 2)) := by
      congr 1
      rw [Fintype.card_fin]
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · simp [h0]
      · have : (v : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        field_simp
    rw [he] at h1 h2
    calc ((Up X ∪ Low X).card : ℝ) ≤ (Up X).card + (Low X).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ _ := by
          have := add_le_add h1 h2
          linarith
  have hcard : ((Fintype.card (Fin v → Ω3 R G) : ℕ) : ℝ) ≤
      ∑ X ∈ W, ((Up X ∪ Low X).card : ℝ) := by
    rw [← card_univ]
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hW' : (∑ X ∈ W, ((Up X ∪ Low X).card : ℝ)) ≤
      Fintype.card (Fin v → Ω3 R G) * ∑ t ∈ Icc tlo thi, (((Fintype.card α).choose t : ℕ) : ℝ) *
        (2 * Real.exp (-(v * δ t ^ 2 / 2))) := by
    refine (sum_le_sum fun X _ => hbound X).trans (le_of_eq ?_)
    rw [← mul_sum]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := wt) (t := Icc tlo thi) (fun X hX => by
      simp only [hW, mem_filter, mem_univ, true_and] at hX
      exact mem_Icc.mpr hX)]
    refine sum_congr rfl fun t ht => ?_
    have hset : W.filter (fun X => wt X = t) = univ.filter (fun X : α → Bool => wt X = t) := by
      ext X
      simp only [hW, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ mem_Icc.mp ht, h⟩
    rw [hset, sum_congr rfl (g := fun _ => 2 * Real.exp (-(v * δ t ^ 2 / 2))) (fun X hX => by
      rw [(mem_filter.mp hX).2]), sum_const, card_wt_eq, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card (Fin v → Ω3 R G) := by exact_mod_cast Fintype.card_pos
  have : (Fintype.card (Fin v → Ω3 R G) : ℝ) < Fintype.card (Fin v → Ω3 R G) := by
    calc (Fintype.card (Fin v → Ω3 R G) : ℝ) ≤ _ := hcard
      _ ≤ _ := hW'
      _ < Fintype.card (Fin v → Ω3 R G) * 1 := mul_lt_mul_of_pos_left hsum hpos
      _ = _ := mul_one _
  exact lt_irrefl _ this

end

end Thm6B

end SelectiveLookup
