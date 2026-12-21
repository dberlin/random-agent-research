import Mathlib
import Basic
import Numeric
import Split
import Induction
import Swap

/-!
# The exact bound for bipartite graphs

For a set `U` of vertices write `F(U) = restrict U E` for the edges with both endpoints in `U`,
`nCodes M U` for the number of distinct codes on `U`, and

    R(U) = ∑_{e ∈ F(U)} (6 + 2 xe e) - ∑_{y ∈ U} max(2 d_y - t, 0),

where `d_y` is the degree of `y` in the whole graph. The main induction (`R_le`) proves

    R(U) ≤ 3 |U| log₂ (nCodes M U)

for every `U`, by strong induction on `U`:

* if `F(U)` is empty, `R(U) ≤ 0`;
* if some edge `e = uw` of `F(U)` has `hdeg u + hdeg w = 2` (an isolated edge of `G[U]`), split
  off its two endpoints; the pair contributes at most `6 = 3 · 2 · log₂ 2`;
* otherwise `exists_good_col` gives a column `c` at which to split `U`; the number of codes is
  additive over the two parts and `split_log` pays for the edges cut.

At `U` = all vertices, `R ≥ 3 t v / 2` when `t v ≤ 4 |E|` (`R_univ_ge`), and `nCodes ≤ v`, so
`t ≤ 2 log₂ v` (`bipartite_exact`).
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

/-! ## The splitting inequality for logarithms -/

/-- For positive integers, `4 N₀ N₁ ≤ N (N log₂ (K₀ + K₁) - N₀ log₂ K₀ - N₁ log₂ K₁)` with
`N = N₀ + N₁` (log-sum inequality and `H₂(q) ≥ 4 q (1 - q)`). -/
theorem split_log (N₀ N₁ K₀ K₁ : ℕ) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (hK₀ : 0 < K₀)
    (hK₁ : 0 < K₁) :
    4 * ((N₀ : ℝ) * N₁) ≤ ((N₀ : ℝ) + N₁) * (((N₀ : ℝ) + N₁) * logb 2 ((K₀ : ℝ) + K₁) -
      N₀ * logb 2 K₀ - N₁ * logb 2 K₁) := by
  have n0 : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have n1 : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have k0 : (0 : ℝ) < K₀ := by exact_mod_cast hK₀
  have k1 : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  set N : ℝ := (N₀ : ℝ) + N₁
  set K : ℝ := (K₀ : ℝ) + K₁
  have hN : 0 < N := by positivity
  have hK : 0 < K := by positivity
  -- Gibbs: `N log K - N₀ log K₀ - N₁ log K₁ ≥ Hn N₀ N₁`
  have g0 := one_sub_inv_le_log_of_pos (show 0 < K * N₀ / (K₀ * N) by positivity)
  have g1 := one_sub_inv_le_log_of_pos (show 0 < K * N₁ / (K₁ * N) by positivity)
  have l0 : log (K * N₀ / (K₀ * N)) = log K + log N₀ - log K₀ - log N := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]; ring
  have l1 : log (K * N₁ / (K₁ * N)) = log K + log N₁ - log K₁ - log N := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]; ring
  rw [l0, inv_div] at g0
  rw [l1, inv_div] at g1
  have m0 : (N₀ : ℝ) * (1 - K₀ * N / (K * N₀)) = N₀ - K₀ * N / K := by
    field_simp
  have m1 : (N₁ : ℝ) * (1 - K₁ * N / (K * N₁)) = N₁ - K₁ * N / K := by
    field_simp
  have hsum : (N₀ : ℝ) - K₀ * N / K + (N₁ - K₁ * N / K) = 0 := by
    field_simp; simp only [N, K]; ring
  have gibbs : Hn N₀ N₁ ≤ N * log K - N₀ * log K₀ - N₁ * log K₁ := by
    have a0 := mul_le_mul_of_nonneg_left g0 n0.le
    have a1 := mul_le_mul_of_nonneg_left g1 n1.le
    rw [m0] at a0
    rw [m1] at a1
    unfold Hn
    simp only [N] at *
    nlinarith
  have hent := four_log_two_mul_le_Hn N₀ N₁
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have key : 4 * log 2 * ((N₀ : ℝ) * N₁) ≤ N * (N * log K - N₀ * log K₀ - N₁ * log K₁) :=
    le_trans hent (mul_le_mul_of_nonneg_left gibbs hN.le)
  have hb : N * (N * logb 2 K - N₀ * logb 2 K₀ - N₁ * logb 2 K₁) =
      N * (N * log K - N₀ * log K₀ - N₁ * log K₁) / log 2 := by
    unfold logb; field_simp
  rw [hb, le_div_iff₀ hlog]
  linarith

/-! ## The quantity `R` -/

/-- Number of distinct codes on `U`. -/
noncomputable def nCodes (M : Fin t → Finset (α × β)) (U : Finset (α ⊕ β)) : ℕ :=
  (U.image (fun y => bit M y)).card

/-- Degree of a vertex. -/
noncomputable def deg (M : Fin t → Finset (α × β)) : α ⊕ β → ℕ
  | .inl a => dL M a
  | .inr b => dR M b

/-- `max(2 d_y - t, 0)`. -/
noncomputable def pp (M : Fin t → Finset (α × β)) (y : α ⊕ β) : ℤ :=
  max (2 * (deg M y : ℤ) - t) 0

/-- `R(U) = ∑_{e ∈ F(U)} (6 + 2 xe e) - ∑_{y ∈ U} max(2 d_y - t, 0)`. -/
noncomputable def R (E : Finset (α × β)) (M : Fin t → Finset (α × β)) (U : Finset (α ⊕ β)) : ℝ :=
  ∑ e ∈ restrict U E, (6 + 2 * (xe M e : ℝ)) - ∑ y ∈ U, (pp M y : ℝ)

lemma logb_nat_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) :=
  div_nonneg (log_natCast_nonneg n) (log_nonneg (by norm_num))

lemma nCodes_mono {U U' : Finset (α ⊕ β)} (h : U ⊆ U') : nCodes M U ≤ nCodes M U' :=
  Finset.card_le_card (Finset.image_subset_image h)

lemma logb_nCodes_mono {U U' : Finset (α ⊕ β)} (h : U ⊆ U') :
    logb 2 (nCodes M U : ℝ) ≤ logb 2 (nCodes M U' : ℝ) := by
  rcases Nat.eq_zero_or_pos (nCodes M U) with h0 | h0
  · rw [h0, Nat.cast_zero, logb_zero]; exact logb_nat_nonneg _
  · exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0)
      (by exact_mod_cast nCodes_mono h)

/-- Superadditivity of `3 |U| log₂ (nCodes M U)` over a split of `U`. -/
lemma rhs_superadd {U S : Finset (α ⊕ β)} (hS : S ⊆ U) :
    3 * (S.card : ℝ) * logb 2 (nCodes M S : ℝ) +
      3 * ((U \ S).card : ℝ) * logb 2 (nCodes M (U \ S) : ℝ) ≤
      3 * (U.card : ℝ) * logb 2 (nCodes M U : ℝ) := by
  have h1 := logb_nCodes_mono (M := M) hS
  have h2 := logb_nCodes_mono (M := M) (Finset.sdiff_subset (s := U) (t := S))
  have hc : (U.card : ℝ) = S.card + (U \ S).card := by
    have := Finset.card_sdiff_add_card_eq_card hS
    exact_mod_cast (by omega : U.card = S.card + (U \ S).card)
  rw [hc]
  have := logb_nat_nonneg (nCodes M U)
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * S.card by positivity),
    mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * (U \ S).card by positivity)]

lemma restrict_restrict {S U : Finset (α ⊕ β)} (h : S ⊆ U) :
    restrict S (restrict U E) = restrict S E := by
  ext e
  simp only [restrict, Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, -⟩, hS⟩; exact ⟨he, hS⟩
  · rintro ⟨he, hS⟩; exact ⟨⟨he, h hS.1, h hS.2⟩, hS⟩

/-- `R` over a split of `U`. -/
lemma R_decomp {U S : Finset (α ⊕ β)} (hS : S ⊆ U) :
    R E M U = R E M S + R E M (U \ S) +
      ∑ e ∈ crossing S (restrict U E), (6 + 2 * (xe M e : ℝ)) := by
  unfold R
  have h := sum_decomp S (inside_restrict U E) (fun e => 6 + 2 * (xe M e : ℝ))
  rw [restrict_restrict hS, restrict_restrict (Finset.sdiff_subset (s := U) (t := S))] at h
  have hv := Finset.sum_sdiff (s₁ := S) (s₂ := U) (f := fun y => (pp M y : ℝ)) hS
  rw [h, ← hv]
  ring

/-! ## The induction -/

lemma pp_ge (y : α ⊕ β) : 2 * (deg M y : ℝ) - t ≤ pp M y := by
  unfold pp
  have := le_max_left (2 * (deg M y : ℤ) - t) 0
  exact_mod_cast this

lemma pp_nonneg (y : α ⊕ β) : (0 : ℝ) ≤ pp M y := by
  unfold pp
  have := le_max_right (2 * (deg M y : ℤ) - t) 0
  exact_mod_cast this

/-- A pair of endpoints of an edge. -/
lemma pair_bound (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) :
    R E M {Sum.inl e.1, Sum.inr e.2} ≤
      3 * (({Sum.inl e.1, Sum.inr e.2} : Finset (α ⊕ β)).card : ℝ) *
        logb 2 (nCodes M {Sum.inl e.1, Sum.inr e.2} : ℝ) := by
  have hne : (Sum.inl e.1 : α ⊕ β) ≠ Sum.inr e.2 := Sum.inl_ne_inr
  have hcard : ({Sum.inl e.1, Sum.inr e.2} : Finset (α ⊕ β)).card = 2 :=
    Finset.card_pair hne
  have hcodes : nCodes M {Sum.inl e.1, Sum.inr e.2} = 2 := by
    unfold nCodes
    rw [Finset.image_insert, Finset.image_singleton]
    apply Finset.card_pair
    intro h
    obtain ⟨c, hc, -⟩ := hP.part e he
    have := (ten_iff hP he c).mpr hc
    rw [h] at this
    rw [this.2] at this
    exact Bool.false_ne_true this.1
  have hres : restrict {Sum.inl e.1, Sum.inr e.2} E = {e} := by
    ext f
    simp only [restrict, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or]
    constructor
    · rintro ⟨-, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨he, rfl, rfl⟩
  rw [hcard, hcodes]
  unfold R
  rw [hres, Finset.sum_singleton, Finset.sum_pair hne]
  have h1 := pp_ge (M := M) (Sum.inl e.1)
  have h2 := pp_ge (M := M) (Sum.inr e.2)
  have hx := xe_eq (M := M) e
  have hx' : (xe M e : ℝ) = (dL M e.1 : ℝ) + dR M e.2 - t := by exact_mod_cast hx
  simp only [deg] at h1 h2
  rw [Nat.cast_ofNat, logb_self_eq_one (by norm_num)]
  linarith

/-- The main induction: `R(U) ≤ 3 |U| log₂ (nCodes M U)`. -/
theorem R_le (hP : IsInducedPartition E M) :
    ∀ U : Finset (α ⊕ β), R E M U ≤ 3 * (U.card : ℝ) * logb 2 (nCodes M U : ℝ) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    set F := restrict U E with hFdef
    have hFE : F ⊆ E := restrict_subset U E
    have hin : Inside U F := inside_restrict U E
    -- (c) no edges
    rcases F.eq_empty_or_nonempty with hF | hF
    · unfold R
      rw [← hFdef, hF, Finset.sum_empty, zero_sub]
      have h1 : 0 ≤ ∑ y ∈ U, (pp M y : ℝ) := Finset.sum_nonneg (fun y _ => pp_nonneg y)
      have h2 : 0 ≤ 3 * (U.card : ℝ) * logb 2 (nCodes M U : ℝ) :=
        mul_nonneg (by positivity) (logb_nat_nonneg _)
      linarith
    by_cases hD : ∀ e ∈ F, 3 ≤ hdeg F (.inl e.1) + hdeg F (.inr e.2)
    · -- (d) split at a good column
      obtain ⟨c, hA, hB, hc⟩ := exists_good_col hP hFE hin hF hD
      set S := U.filter (fun y => bit M y c = true) with hSdef
      have hSU : S ⊆ U := Finset.filter_subset _ _
      have hsd : U \ S = U.filter (fun y => bit M y c = false) := by
        rw [hSdef, ← Finset.filter_not]
        exact Finset.filter_congr (fun y _ => by simp)
      have hcr : crossing S F =
          F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) := by
        unfold crossing
        refine Finset.filter_congr (fun e he => ?_)
        have h := hin e he
        simp only [hSdef, Finset.mem_filter, h.1, h.2, true_and]
        cases bit M (.inl e.1) c <;> cases bit M (.inr e.2) c <;> simp
      have hss1 : S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset hSU]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
        rw [Finset.mem_filter] at hy
        exact ⟨y, hy.1, fun h => by rw [(Finset.mem_filter.mp h).2] at hy; exact Bool.noConfusion hy.2⟩
      have hss2 : U \ S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
        exact ⟨y, (Finset.mem_filter.mp hy).1, fun h => (Finset.mem_sdiff.mp h).2 hy⟩
      have i1 := ih S hss1
      have i2 := ih (U \ S) hss2
      -- the codes are additive
      have hcodes : nCodes M U = nCodes M S + nCodes M (U \ S) := by
        unfold nCodes
        have hU : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
        conv_lhs => rw [hU]
        rw [Finset.image_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hw'
        rw [hsd, Finset.mem_filter] at hz
        have hy' := (Finset.mem_filter.mp hy).2
        have := congrFun hyz c
        rw [hz.2, hy'] at this
        exact Bool.noConfusion this
      have hNS : S.card = cntBit M U c true := rfl
      have hNS' : (U \ S).card = cntBit M U c false := by rw [hsd]; rfl
      have hK1 : 0 < nCodes M S := by
        unfold nCodes
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
      have hK0 : 0 < nCodes M (U \ S) := by
        unfold nCodes
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
        rw [← hsd] at hy
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
      have hlog := split_log (U \ S).card S.card (nCodes M (U \ S)) (nCodes M S)
        (by rw [hNS']; exact hB) (by rw [hNS]; exact hA) hK0 hK1
      have hcardU : (U.card : ℝ) = (U \ S).card + S.card := by
        have := Finset.card_sdiff_add_card_eq_card hSU
        exact_mod_cast this.symm
      rw [R_decomp hSU, hcr]
      rw [← hNS, ← hNS'] at hc
      rw [hcodes, hcardU]
      rw [hcardU] at hc
      push_cast
      have hNpos : (0 : ℝ) < (U \ S).card + S.card := by
        have : (0 : ℝ) < S.card := by exact_mod_cast hNS ▸ hA
        positivity
      -- combine
      set Sp := ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c),
        (6 + 2 * (xe M e : ℝ))
      set a : ℝ := ((U \ S).card : ℝ)
      set b : ℝ := (S.card : ℝ)
      set L : ℝ := logb 2 ((nCodes M (U \ S) : ℝ) + nCodes M S)
      set L0 : ℝ := logb 2 (nCodes M (U \ S) : ℝ)
      set L1 : ℝ := logb 2 (nCodes M S : ℝ)
      have key : (a + b) * (Sp + 3 * b * L1 + 3 * a * L0) ≤ (a + b) * (3 * (a + b) * L) := by
        nlinarith
      have key' := le_of_mul_le_mul_left key hNpos
      have hsum : (nCodes M S : ℝ) + nCodes M (U \ S) = nCodes M (U \ S) + nCodes M S := by ring
      rw [hsum]
      linarith
    · -- (b) an isolated edge
      push Not at hD
      obtain ⟨e, he, hDe⟩ := hD
      have ha1 := hdeg_pos_inl (F := F) he
      have hb1 := hdeg_pos_inr (F := F) he
      have ha : hdeg F (.inl e.1) = 1 := by omega
      have hb : hdeg F (.inr e.2) = 1 := by omega
      set S : Finset (α ⊕ β) := {Sum.inl e.1, Sum.inr e.2} with hSdef
      have hSU : S ⊆ U := by
        intro y hy
        rw [hSdef, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hin e he).1
        · exact (hin e he).2
      -- only `e` meets `e.1` or `e.2` in `F`
      have honly1 : ∀ f ∈ F, f.1 = e.1 → f = e := by
        intro f hf hf1
        rw [hdeg_inl, Finset.card_eq_one] at ha
        obtain ⟨g, hg⟩ := ha
        have h1 : f ∈ F.filter (fun x => x.1 = e.1) := Finset.mem_filter.mpr ⟨hf, hf1⟩
        have h2 : e ∈ F.filter (fun x => x.1 = e.1) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [hg, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      have honly2 : ∀ f ∈ F, f.2 = e.2 → f = e := by
        intro f hf hf2
        rw [hdeg_inr, Finset.card_eq_one] at hb
        obtain ⟨g, hg⟩ := hb
        have h1 : f ∈ F.filter (fun x => x.2 = e.2) := Finset.mem_filter.mpr ⟨hf, hf2⟩
        have h2 : e ∈ F.filter (fun x => x.2 = e.2) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [hg, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      have hcr : crossing S F = ∅ := by
        unfold crossing
        rw [Finset.filter_eq_empty_iff]
        intro f hf
        simp only [hSdef, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, or_false, false_or, not_not]
        constructor
        · intro h1; rw [honly1 f hf h1]
        · intro h2; rw [honly2 f hf h2]
      have hss : U \ S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨_, (hin e he).1, fun h => (Finset.mem_sdiff.mp h).2
          (by rw [hSdef]; exact Finset.mem_insert_self _ _)⟩
      have i2 := ih (U \ S) hss
      have hpair := pair_bound hP (hFE he)
      rw [← hSdef] at hpair
      rw [R_decomp hSU, hcr, Finset.sum_empty, add_zero]
      have := rhs_superadd (M := M) hSU
      linarith

/-! ## The whole vertex set -/

lemma sum_deg (f : ℕ → ℝ) :
    ∑ y : α ⊕ β, f (deg M y) = ∑ a : α, f (dL M a) + ∑ b : β, f (dR M b) := by
  rw [Fintype.sum_sum_type]; rfl

/-- If `t v ≤ 4 |E|`, then `R(all vertices) ≥ 3 t v / 2`. -/
theorem R_univ_ge (hP : IsInducedPartition E M)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    3 * (t : ℝ) * (Fintype.card α + Fintype.card β) ≤ 2 * R E M univ := by
  have hres : restrict (univ : Finset (α ⊕ β)) E = E := by
    unfold restrict; exact Finset.filter_true_of_mem (fun e _ => ⟨mem_univ _, mem_univ _⟩)
  unfold R
  rw [hres]
  -- the vertex terms
  have hpp : ∀ y : α ⊕ β, 2 * (pp M y : ℝ) ≤
      (2 * (deg M y : ℝ) - t) ^ 2 + (2 * (deg M y : ℝ) - t) := by
    intro y
    have hz : 2 * pp M y ≤ (2 * (deg M y : ℤ) - t) ^ 2 + (2 * (deg M y : ℤ) - t) := by
      unfold pp
      rcases le_total 0 (2 * (deg M y : ℤ) - t) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    exact_mod_cast hz
  have hppsum : 2 * ∑ y : α ⊕ β, (pp M y : ℝ) ≤
      ∑ y : α ⊕ β, ((2 * (deg M y : ℝ) - t) ^ 2 + (2 * (deg M y : ℝ) - t)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun y _ => hpp y)
  rw [sum_deg (fun d => (2 * (d : ℝ) - t) ^ 2 + (2 * (d : ℝ) - t))] at hppsum
  -- the edge terms
  have hx : ∑ e ∈ E, (6 + 2 * (xe M e : ℝ)) =
      6 * E.card + 2 * (∑ u : α, (dL M u : ℝ) ^ 2 + ∑ w : β, (dR M w : ℝ) ^ 2 - E.card * t) := by
    have : ∀ e ∈ E, (6 + 2 * (xe M e : ℝ)) = 6 + 2 * ((dL M e.1 : ℝ) + dR M e.2 - t) :=
      fun e _ => by rw [xe_eq e]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_dL_edges hP, sum_dR_edges hP]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hx]
  have e1 := sum_dL hP
  have e2 := sum_dR hP
  have expand : ∑ a : α, ((2 * (dL M a : ℝ) - t) ^ 2 + (2 * (dL M a : ℝ) - t)) +
      ∑ b : β, ((2 * (dR M b : ℝ) - t) ^ 2 + (2 * (dR M b : ℝ) - t)) =
      4 * (∑ u : α, (dL M u : ℝ) ^ 2 + ∑ w : β, (dR M w : ℝ) ^ 2) - (4 * t - 2) *
        (∑ u : α, (dL M u : ℝ) + ∑ w : β, (dR M w : ℝ)) +
        ((t : ℝ) ^ 2 - t) * (Fintype.card α + Fintype.card β) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_sq]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [expand, e1, e2] at hppsum
  have hs : (t : ℝ) * (Fintype.card α + Fintype.card β) ≤ 4 * E.card := by exact_mod_cast hsize
  have ht : (0 : ℝ) ≤ t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs ht]

/-- **The exact bound for bipartite graphs.** -/
theorem bipartite_exact (hP : IsInducedPartition E M) (hpos : 0 < E.card)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) := by
  have h1 := R_univ_ge hP hsize
  have h2 := R_le hP (univ : Finset (α ⊕ β))
  rw [Finset.card_univ, Fintype.card_sum] at h2
  set v : ℕ := Fintype.card α + Fintype.card β with hv
  have hvpos : 0 < v := by
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e.1⟩
    omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hK : nCodes M (univ : Finset (α ⊕ β)) ≤ v := by
    unfold nCodes
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_sum]
  have hK0 : 0 < nCodes M (univ : Finset (α ⊕ β)) := by
    unfold nCodes
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl e.1))⟩
  have hlog : logb 2 (nCodes M (univ : Finset (α ⊕ β)) : ℝ) ≤ logb 2 (v : ℝ) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK0) (by exact_mod_cast hK)
  have hcast : ((v : ℕ) : ℝ) = (Fintype.card α : ℝ) + Fintype.card β := by simp [hv]
  rw [← hcast]
  rw [← hcast] at h1
  have h3 : 3 * (t : ℝ) * v ≤ 6 * v * logb 2 (v : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 6 * v by positivity)
    nlinarith
  have h4 : (v : ℝ) * (3 * t) ≤ v * (6 * logb 2 (v : ℝ)) := by linarith
  have := le_of_mul_le_mul_left h4 hvr
  linarith

end InducedMatchingCovers
