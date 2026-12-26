module

public import AdjacentReversal

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

/-! ## Asymptotic Theorem 11 Wrapper (Least 4-Power `q`, `A ≥ 2n`, `B ≥ 7n/6`, Single-Output Reversal) -/

/-- Each `code (4 ^ m) x` is nonempty (in fact has cardinality `≥ 4`). -/
private theorem code_nonempty {m : ℕ} (x : Fin (4 ^ m)) : (code (4 ^ m) x).Nonempty := by
  let w := Greedy.build (Nat.log 2 (4 ^ m) + 1) (4 ^ m)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 ^ m)).le
  exact ⟨(⟨0, by omega⟩, w x ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem innerLabel_nonempty (m : ℕ) (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)) :
    (innerLabel m c t x).Nonempty :=
  (code_nonempty x).image _

private theorem code_eq_imp_eq {m : ℕ} {x y : Fin (4 ^ m)}
    (h : code (4 ^ m) x = code (4 ^ m) y) : x = y := by
  by_contra hne
  have hsep := code_separates (4 ^ m) x {y} (by simp) (by simp [hne])
  exact hsep (by simp [h])

private theorem fits_mono {D : Type} {T : Finset (Table D)} {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) (h : Fits T s₁) : Fits T s₂ :=
  let ⟨l, hp, hl, hw⟩ := h; ⟨l, hp, hl.trans hle, hw⟩

/-- Under `ValidCells cell`, `pqLabel cell` is injective on `Vertex r η`. -/
theorem pqLabel_injective {r m : ℕ} {η : Bool} {cell : Vertex r η → Grid m}
    (hvalid : ValidCells cell) : Function.Injective (pqLabel cell) := by
  intro u v huv
  obtain ⟨z0, hz0⟩ := innerLabel_nonempty m (colour u) 0 (cell u).1
  have hz0_v : z0 ∈ pqLabel cell v := huv ▸ mem_union_left _ hz0
  rcases mem_image.mp hz0 with ⟨b0, hb0, rfl⟩
  have hcol : colour u = colour v := by
    rcases mem_union.mp hz0_v with h0 | h1
    · rcases mem_image.mp h0 with ⟨_, _, heq⟩; exact (Prod.mk.inj heq).1.symm
    · rcases mem_image.mp h1 with ⟨_, _, heq⟩; exact (Prod.mk.inj heq).1.symm
  have hsub0 : code (4 ^ m) (cell u).1 = code (4 ^ m) (cell v).1 := by
    ext b; constructor
    · intro hb
      have hmem : (colour u, (0 : Fin 3), b) ∈ pqLabel cell v :=
        huv ▸ mem_union_left _ (mem_image.mpr ⟨b, hb, rfl⟩)
      rcases mem_union.mp hmem with h0 | h1
      · rcases mem_image.mp h0 with ⟨b', hb', heq⟩
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        exact h2 ▸ hb'
      · rcases mem_image.mp h1 with ⟨_, _, heq⟩
        exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1 (by decide)
    · intro hb
      have hmem : (colour v, (0 : Fin 3), b) ∈ pqLabel cell u :=
        huv.symm ▸ mem_union_left _ (mem_image.mpr ⟨b, hb, rfl⟩)
      rcases mem_union.mp hmem with h0 | h1
      · rcases mem_image.mp h0 with ⟨b', hb', heq⟩
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        exact h2 ▸ hb'
      · rcases mem_image.mp h1 with ⟨_, _, heq⟩
        exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1 (by decide)
  have hsub1 : code (4 ^ m) (cell u).2 = code (4 ^ m) (cell v).2 := by
    ext b; constructor
    · intro hb
      have hmem : (colour u, (1 : Fin 3), b) ∈ pqLabel cell v :=
        huv ▸ mem_union_right _ (mem_image.mpr ⟨b, hb, rfl⟩)
      rcases mem_union.mp hmem with h0 | h1
      · rcases mem_image.mp h0 with ⟨_, _, heq⟩
        exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1 (by decide)
      · rcases mem_image.mp h1 with ⟨b', hb', heq⟩
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        exact h2 ▸ hb'
    · intro hb
      have hmem : (colour v, (1 : Fin 3), b) ∈ pqLabel cell u :=
        huv.symm ▸ mem_union_right _ (mem_image.mpr ⟨b, hb, rfl⟩)
      rcases mem_union.mp hmem with h0 | h1
      · rcases mem_image.mp h0 with ⟨_, _, heq⟩
        exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1 (by decide)
      · rcases mem_image.mp h1 with ⟨b', hb', heq⟩
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        exact h2 ▸ hb'
  exact hvalid u v hcol (Prod.ext (code_eq_imp_eq hsub0) (code_eq_imp_eq hsub1))

/-- Under `ValidCells cell`, `label cell` is injective on `Vertex r η`. -/
theorem label_injective {r m : ℕ} {η : Bool} {cell : Vertex r η → Grid m}
    (hvalid : ValidCells cell) : Function.Injective (label cell) := by
  intro u v huv
  have hpq : pqLabel cell u = pqLabel cell v := by
    ext z
    have hiff : z ∈ pqLabel cell u ↔ z ∈ label cell u ∧ z.2.1 ≠ 2 := by
      simp only [pqLabel, label, innerLabel, mem_union, mem_image]
      constructor
      · intro h
        refine ⟨.inl h, ?_⟩
        rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      · rintro ⟨(h0 | h1) | ⟨_, _, rfl⟩, hne⟩
        · exact .inl h0
        · exact .inr h1
        · exact (hne rfl).elim
    have hiff' : z ∈ pqLabel cell v ↔ z ∈ label cell v ∧ z.2.1 ≠ 2 := by
      simp only [pqLabel, label, innerLabel, mem_union, mem_image]
      constructor
      · intro h
        refine ⟨.inl h, ?_⟩
        rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      · rintro ⟨(h0 | h1) | ⟨_, _, rfl⟩, hne⟩
        · exact .inl h0
        · exact .inr h1
        · exact (hne rfl).elim
    rw [hiff, hiff', huv]
  exact pqLabel_injective hvalid hpq

/-- `pqLabel` and `label` are disjoint because every `label` contains a coordinate-`2` bit
    while `pqLabel` only uses coordinates `0` and `1`. -/
theorem pqLabel_disjoint_label {r m : ℕ} {η : Bool} (cell : Vertex r η → Grid m) :
    Disjoint (univ.image (pqLabel cell)) (univ.image (label cell)) := by
  rw [disjoint_left]
  intro S hSp hSl
  rcases mem_image.mp hSp with ⟨u, _, rfl⟩
  rcases mem_image.mp hSl with ⟨v, _, heq⟩
  obtain ⟨z, hz⟩ := innerLabel_nonempty m (colour v) 2 (xorFin (cell v).1 (cell v).2)
  have hz_pq : z ∈ pqLabel cell u := heq ▸ mem_union_right _ hz
  rcases mem_image.mp hz with ⟨b, _, rfl⟩
  rcases mem_union.mp hz_pq with h0 | h1
  · rcases mem_image.mp h0 with ⟨_, _, h⟩; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  · rcases mem_image.mp h1 with ⟨_, _, h⟩; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)

/-- The auxiliary dictionary `auxGrid cell` has size at least `2 * n` by `pqLabel`/`label`
    disjointness and injectivity. -/
theorem auxGrid_card_ge {r m : ℕ} {η : Bool} {cell : Vertex r η → Grid m}
    (hvalid : ValidCells cell) :
    2 * Fintype.card (Vertex r η) ≤ (auxGrid cell).card := by
  have hsub : univ.image (pqLabel cell) ∪ univ.image (label cell) ⊆ auxGrid cell := by
    intro S hS
    simp only [auxGrid, mem_union] at hS ⊢
    rcases hS with h1 | h2
    · exact .inl (.inr h1)
    · exact .inr h2
  calc 2 * Fintype.card (Vertex r η)
      = (univ.image (pqLabel cell)).card + (univ.image (label cell)).card := by
        rw [card_image_of_injective _ (pqLabel_injective hvalid),
          card_image_of_injective _ (label_injective hvalid), card_univ]; ring
    _ = (univ.image (pqLabel cell) ∪ univ.image (label cell)).card :=
        (card_union_of_disjoint (pqLabel_disjoint_label cell)).symm
    _ ≤ (auxGrid cell).card := card_le_card hsub

/-- Every 3-regular simple graph on `Vertex r η` has `3 * n / 2` edges. -/
theorem cubic_edge_card {r : ℕ} {η : Bool} {G : Finset (Finset (Vertex r η))}
    (hG : Graph G) (hcub : ∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) :
    G.card = 3 * (4 * r + if η then 6 else 0) / 2 := by
  have hdouble : 2 * G.card = 3 * Fintype.card (Vertex r η) := by
    have h1 : ∑ e ∈ G, e.card = 2 * G.card := by
      rw [Finset.sum_congr rfl fun e he => hG e he, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v : Vertex r η, #{e ∈ G | v ∈ e} = 3 * Fintype.card (Vertex r η) := by
      rw [Finset.sum_congr rfl fun v _ => hcub v, Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
    have hswap : ∑ e ∈ G, e.card = ∑ v : Vertex r η, #{e ∈ G | v ∈ e} := by
      calc ∑ e ∈ G, e.card
          = ∑ e ∈ G, ∑ v : Vertex r η, if v ∈ e then 1 else 0 :=
            Finset.sum_congr rfl fun e _ => by simp
        _ = ∑ v : Vertex r η, ∑ e ∈ G, if v ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Vertex r η, #{e ∈ G | v ∈ e} :=
            Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
    omega
  rw [card_vertex] at hdouble
  omega

/-- Lower bound `B(n, d) ≥ 7n/6` for all `d < n / 6`. -/
theorem B_bound_ge_seven_sixths {n d : ℕ} (hd : d < n / 6) :
    (7 : ℝ) / 6 * (n : ℝ) ≤ B_bound n d := by
  have hd_le : (d : ℝ) ≤ (n : ℝ) / 6 := by
    have h1 : 6 * d ≤ n := by omega
    have h2 : (6 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  unfold B_bound
  rcases le_total ((d : ℝ) - (n : ℝ) / 25) 0 with hle | hge
  · rw [max_eq_left hle]; linarith
  · rw [max_eq_right hge]; linarith

/-- Existence of a power of 4 whose square is at least `r + 6`. -/
theorem exists_four_pow_sq_ge (r : ℕ) : ∃ m : ℕ, r + 6 ≤ 4 ^ m * 4 ^ m := by
  refine ⟨r + 6, ?_⟩
  have h1 : r + 6 ≤ 4 ^ (r + 6) :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hpos : 1 ≤ 4 ^ (r + 6) := Nat.one_le_pow _ 4 (by norm_num)
  calc r + 6 ≤ 4 ^ (r + 6) := h1
    _ = 4 ^ (r + 6) * 1 := (mul_one _).symm
    _ ≤ 4 ^ (r + 6) * 4 ^ (r + 6) := Nat.mul_le_mul_left _ hpos

/-- The least exponent `m` such that `(4^m)^2 ≥ r + 6`. -/
def leastGridExp (r : ℕ) : ℕ := Nat.find (exists_four_pow_sq_ge r)

theorem leastGridExp_spec (r : ℕ) :
    r + 6 ≤ 4 ^ leastGridExp r * 4 ^ leastGridExp r :=
  Nat.find_spec (exists_four_pow_sq_ge r)

theorem leastGridExp_min (r : ℕ) (hm : 1 ≤ leastGridExp r) :
    4 ^ (leastGridExp r - 1) * 4 ^ (leastGridExp r - 1) < r + 6 := by
  have hlt : leastGridExp r - 1 < leastGridExp r := by omega
  have hnot := Nat.find_min (exists_four_pow_sq_ge r) hlt
  omega

theorem leastGridExp_sq_lt (r : ℕ) (hm : 1 ≤ leastGridExp r) :
    4 ^ leastGridExp r * 4 ^ leastGridExp r < 16 * (r + 6) := by
  have hmin := leastGridExp_min r hm
  have hpow : 4 ^ leastGridExp r = 4 * 4 ^ (leastGridExp r - 1) := by
    conv_lhs => rw [show leastGridExp r = (leastGridExp r - 1) + 1 by omega, pow_succ']
  rw [hpow]
  linarith

theorem leastGridExp_ge_two {r : ℕ} (hr : 11 ≤ r) : 2 ≤ leastGridExp r := by
  by_contra hlt
  have hle : leastGridExp r ≤ 1 := by omega
  have hsq := leastGridExp_spec r
  have h4 : 4 ^ leastGridExp r ≤ 4 := by
    calc 4 ^ leastGridExp r ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
      _ = 4 := by norm_num
  have : 4 ^ leastGridExp r * 4 ^ leastGridExp r ≤ 16 := Nat.mul_le_mul h4 h4
  omega

theorem leastGridExp_four_mul_le {r : ℕ} (hr : 262 ≤ r) :
    4 * 4 ^ leastGridExp r ≤ r := by
  have hm2 : 2 ≤ leastGridExp r := leastGridExp_ge_two (by omega)
  have hsq : 4 ^ leastGridExp r * 4 ^ leastGridExp r < 16 * (r + 6) :=
    leastGridExp_sq_lt r (by omega)
  have hsq' : (4 * 4 ^ leastGridExp r) * (4 * 4 ^ leastGridExp r) ≤ r * r := by
    calc (4 * 4 ^ leastGridExp r) * (4 * 4 ^ leastGridExp r)
        = 16 * (4 ^ leastGridExp r * 4 ^ leastGridExp r) := by ring
      _ ≤ 16 * (16 * (r + 6)) := Nat.mul_le_mul_left 16 hsq.le
      _ ≤ r * r := by nlinarith
  by_contra hgt
  have h1 : r + 1 ≤ 4 * 4 ^ leastGridExp r := by omega
  have h2 : (r + 1) * (r + 1) ≤ (4 * 4 ^ leastGridExp r) * (4 * 4 ^ leastGridExp r) :=
    Nat.mul_le_mul h1 h1
  nlinarith

private theorem pow_trans_le {a b n : ℕ} (hab : a ≤ b) (hn : 2 ^ b ≤ n) : 2 ^ a ≤ n :=
  (Nat.pow_le_pow_right Nat.zero_lt_two hab).trans hn

private theorem two_pow_le_iff_logb {k n : ℕ} (hn : 2 ^ k ≤ n) :
    (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (k : ℝ) = (k : ℝ) * Real.logb 2 2 := by
        rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    _ = Real.logb 2 ((2 : ℝ) ^ k) := (Real.logb_pow 2 2 k).symm
    _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) h2 h1

private theorem nat_pow_le_four_pow (m : ℕ) : m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ']
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    omega

/-- **Theorem 11 (Asymptotic Adjacent-Cover OR Reversal).**
    For every sufficiently large even `n` (specifically `n ≥ 2 ^ 480493`), writing
    `n = 4 * r + 6 * η` with `η ∈ {false, true}` and choosing `m = leastGridExp r` so that
    `q = 4 ^ m` is the least power of `4` with `q ^ 2 ≥ r + 6` (hence `q = Θ(√n)` and
    `4 * q ≤ r`), there exists a fixed XOR-grid vertex label assignment
    `cell : Vertex r η → Grid m` (independent of `d`) such that:
    1. `ValidCells cell`, `Sep2 (label cell)`, `Dictionary (label cell) (auxGrid cell)`, and
       `2 * n ≤ (auxGrid cell).card ≤ 2 * n + 6144 * 4 ^ m`.
    2. Both `edgeOr (label cell)` and `maskedEdgeOr (label cell)` recover any simple properly
       4-coloured graph, and every edge column is a bit-mask cofactor of `maskedEdgeOr` obtained
       by fixing just the mask bits `Y`.
    3. *(Joint identity and both general upper lemmas)*: for every simple properly 4-coloured
       graph `G`, its joint cost equals `(auxGrid cell).card + G.card + τ(G)`; and for EVERY
       simple graph `G` (including `G = ∅`, discharged via `auxGrid_card_ge`) and cover `C` of `G`:
       - `Fits {edgeOr (label cell) G} ((auxGrid cell).card + G.card + C.card)`
       - `Fits {maskedEdgeOr (label cell) G} ((auxGrid cell).card + G.card + C.card + |GridBit m|)`.
    4. *(Uniform adjacent-cover reversal for every `0 ≤ d < n / 6`)*: letting
       `k = 2 * r + (if η then 3 else 0) + d = n / 2 + d` and
       `J_thresh = (auxGrid cell).card + 3 * n / 2 + k`:
       - *(Cheap graph at `k + 1`)*: there exists a connected simple cubic properly-4-coloured
         graph `G_hi` with `G_hi.card = 3 * n / 2`, `ExactCover G_hi (k + 1)`, joint NO
         (`¬ Fits (targets (label cell) (auxGrid cell) G_hi) J_thresh`), yet BOTH `edgeOr`
         and `maskedEdgeOr` fit in strictly fewer than `n` gates (explicitly
         `≤ 3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m) < n`).
       - *(Lower tail and concrete expensive graph at `k`)*: `familyY r η d` is a nonempty
         family of connected simple cubic properly-4-coloured graphs with `|E| = 3 * n / 2` and
         `ExactCover G k`; for every `s ≤ B_bound n d - 80082 * n / log₂ n` (which includes
         `s = n` since `B_bound n d ≥ 7n/6`), at most a `2 ^ (-n)` fraction of `familyY r η d`
         has either `edgeOr` or `maskedEdgeOr` fitting in `s` gates; and in particular there
         exists a concrete `G_lo ∈ familyY r η d` with `G_lo.card = 3 * n / 2`, `ExactCover G_lo k`,
         joint YES (`Fits (targets (label cell) (auxGrid cell) G_lo) J_thresh`), yet
         `¬ Fits {edgeOr (label cell) G_lo} n` and `¬ Fits {maskedEdgeOr (label cell) G_lo} n`.
       - *(No common single-output threshold)*: no threshold `T : ℕ` separates `G_lo` (YES) from
         `G_hi` (NO) for either `edgeOr` or `maskedEdgeOr`. -/
theorem theorem_11_asymptotic {n : ℕ} (heven : Even n) (hn : 2 ^ 480493 ≤ n) :
    let η : Bool := decide (n % 4 = 2)
    let r : ℕ := (n - if η then 6 else 0) / 4
    let m : ℕ := leastGridExp r
    4 * r + (if η then 6 else 0) = n ∧
    2 ≤ m ∧ 4 * 4 ^ m ≤ r ∧ r + 6 ≤ 4 ^ m * 4 ^ m ∧ 4 ^ m * 4 ^ m < 16 * (r + 6) ∧
    3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m) < n ∧
    ∃ cell : Vertex r η → Grid m,
      ValidCells cell ∧
      Sep2 (label cell) ∧
      Dictionary (label cell) (auxGrid cell) ∧
      2 * n ≤ (auxGrid cell).card ∧
      (auxGrid cell).card ≤ 2 * n + 6144 * 4 ^ m ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        edgeOr (label cell) G₁ = edgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        maskedEdgeOr (label cell) G₁ = maskedEdgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ (G : Finset (Finset (Vertex r η))),
        Graph G → Proper G → ∀ e ∈ G, ∀ b X,
        maskedEdgeOr (label cell) G b
          (X.image (Sum.inl (β := GridBit m)) ∪ (e.biUnion (label cell)).image (Sum.inr (α := GridBit m))) ↔
          edge (label cell) e b X) ∧
      (∀ (G : Finset (Finset (Vertex r η))) (s : ℕ),
        Graph G → Proper G →
        (Fits (targets (label cell) (auxGrid cell) G) s ↔
          ∃ C : Finset (Vertex r η), Cover G C ∧ (auxGrid cell).card + G.card + C.card ≤ s)) ∧
      (∀ (G : Finset (Finset (Vertex r η))) (C : Finset (Vertex r η)),
        Graph G → Cover G C →
        Fits {edgeOr (label cell) G} ((auxGrid cell).card + G.card + C.card) ∧
        Fits {maskedEdgeOr (label cell) G}
          ((auxGrid cell).card + G.card + C.card + Fintype.card (GridBit m))) ∧
      (∀ (d : ℕ), d < n / 6 →
        let k := 2 * r + (if η then 3 else 0) + d
        let J_thresh := (auxGrid cell).card + 3 * n / 2 + k
        (∀ G ∈ familyY r η d,
          Graph G ∧ Prism.Connected G ∧ Proper G ∧
          (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧
          G.card = 3 * n / 2 ∧ ExactCover G k) ∧
        (∀ (s : ℕ),
          (s : ℝ) ≤ B_bound n d - 80082 * (n : ℝ) / Real.logb 2 (n : ℝ) →
          let Y := familyY r η d
          let Bad := Y.filter fun G =>
            Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
          (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) ∧
        (∃ G_lo G_hi : Finset (Finset (Vertex r η)),
          G_lo ∈ familyY r η d ∧
          Graph G_lo ∧ Prism.Connected G_lo ∧ Proper G_lo ∧
          (∀ v : Vertex r η, #{e ∈ G_lo | v ∈ e} = 3) ∧
          G_lo.card = 3 * n / 2 ∧ ExactCover G_lo k ∧
          Fits (targets (label cell) (auxGrid cell) G_lo) J_thresh ∧
          Graph G_hi ∧ Prism.Connected G_hi ∧ Proper G_hi ∧
          (∀ v : Vertex r η, #{e ∈ G_hi | v ∈ e} = 3) ∧
          G_hi.card = 3 * n / 2 ∧ ExactCover G_hi (k + 1) ∧
          ¬ Fits (targets (label cell) (auxGrid cell) G_hi) J_thresh ∧
          Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) ∧
          Fits {maskedEdgeOr (label cell) G_hi}
            (3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m)) ∧
          ¬ Fits {edgeOr (label cell) G_lo} n ∧
          ¬ Fits {maskedEdgeOr (label cell) G_lo} n ∧
          (∀ T : ℕ, ¬ (Fits {edgeOr (label cell) G_lo} T ∧ ¬ Fits {edgeOr (label cell) G_hi} T)) ∧
          (∀ T : ℕ, ¬ (Fits {maskedEdgeOr (label cell) G_lo} T ∧ ¬ Fits {maskedEdgeOr (label cell) G_hi} T)))) := by
  intro η r m
  have hlogn : (480493 : ℝ) ≤ Real.logb 2 (n : ℝ) := two_pow_le_iff_logb (k := 480493) hn
  have h100_le : 100 ≤ 480493 := by decide
  have hn_big : 2 ^ 100 ≤ n := pow_trans_le (b := 480493) h100_le hn
  clear hn h100_le
  have hmod2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hn_eq : 4 * r + (if η then 6 else 0) = n := by
    dsimp only [r, η]
    by_cases h4 : n % 4 = 2 <;> simp only [h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hr_ge : 2 ^ 97 ≤ r := by
    have hb6 : (if η then 6 else 0) ≤ 6 := by cases η <;> simp
    have h2_97 : 4 * 2 ^ 97 + 6 ≤ 2 ^ 100 := by norm_num
    omega
  clear hn_big
  have hr_ge_262 : 262 ≤ r := le_trans (by norm_num) hr_ge
  have hm2 : 2 ≤ m := leastGridExp_ge_two (by omega)
  have hr_lo : 4 * 4 ^ m ≤ r := leastGridExp_four_mul_le hr_ge_262
  have hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m := leastGridExp_spec r
  have hsq_lt : 4 ^ m * 4 ^ m < 16 * (r + 6) := leastGridExp_sq_lt r (by omega)
  -- Bound `m` and `4 ^ m` relative to `n`
  have hm_ge_25 : 25 ≤ m := by
    by_contra hlt
    have hle : m ≤ 24 := by omega
    have hpow : 4 ^ m ≤ 4 ^ 24 := Nat.pow_le_pow_right (by norm_num) hle
    have hmul : 4 ^ m * 4 ^ m ≤ 4 ^ 24 * 4 ^ 24 := Nat.mul_le_mul hpow hpow
    have hcmp : 4 ^ 24 * 4 ^ 24 < 2 ^ 97 := by norm_num
    omega
  have h4m_sq_le_5n : 4 ^ m * 4 ^ m ≤ 5 * n := by omega
  have hpoly_lt_4m : 17500005 * (m + 1) ^ 2 < 4 ^ m := by
    have haux : ∀ t : ℕ, 25 ≤ t → 17500005 * (t + 1) ^ 2 < 4 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih =>
        have hstep : (t + 2) ^ 2 ≤ 2 * (t + 1) ^ 2 := by
          have : (t + 2) ^ 2 + t * t = 2 * (t + 1) ^ 2 + 2 := by ring
          have : 2 ≤ t * t := by
            calc 2 ≤ 25 * 25 := by norm_num
              _ ≤ t * t := Nat.mul_le_mul ht ht
          omega
        calc 17500005 * (t + 1 + 1) ^ 2 = 17500005 * (t + 2) ^ 2 := rfl
          _ ≤ 17500005 * (2 * (t + 1) ^ 2) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (17500005 * (t + 1) ^ 2) := by ring
          _ < 2 * 4 ^ t := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ ≤ 4 * 4 ^ t := by omega
          _ = 4 ^ (t + 1) := (pow_succ' 4 t).symm
    exact haux m hm_ge_25
  have hcheap_lt_n : 3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m) < n := by
    rw [card_gridBit]
    have h1 : 1536 * (2 * m + 1) ≤ 4 ^ m * (m + 1) ^ 2 := by
      have h4pos : 1536 ≤ 4 ^ m := by
        calc 1536 ≤ 4 ^ 6 := by norm_num
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2m : 2 * m + 1 ≤ (m + 1) ^ 2 := by
        have : (m + 1) ^ 2 = m * m + (2 * m + 1) := by ring
        omega
      exact Nat.mul_le_mul h4pos h2m
    have h2 : 3500000 * 4 ^ m * (m + 1) ^ 2 + 1536 * (2 * m + 1) ≤
        3500001 * (m + 1) ^ 2 * 4 ^ m := by linarith
    have h3 : 5 * (3500001 * (m + 1) ^ 2 * 4 ^ m) < 5 * n := by
      calc 5 * (3500001 * (m + 1) ^ 2 * 4 ^ m)
          = (17500005 * (m + 1) ^ 2) * 4 ^ m := by ring
        _ < 4 ^ m * 4 ^ m := Nat.mul_lt_mul_of_pos_right hpoly_lt_4m (by positivity)
        _ ≤ 5 * n := h4m_sq_le_5n
    omega
  -- Input-length fit: `2 * Fintype.card (GridBit m) + 1 + 2 * n ≤ 4 * n`
  have hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0) := by
    rw [hn_eq]; omega
  obtain ⟨cell, hvalid, hsep, hdict, haux_le, hinj1, hinj2, hcof, hjoint, hmain⟩ :=
    theorem_11_adjacent_reversal (η := η) hm2 hr_lo hr_hi hm_fit
  rw [hn_eq] at haux_le
  have haux_ge : 2 * n ≤ (auxGrid cell).card := by
    have := auxGrid_card_ge hvalid
    rwa [card_vertex, hn_eq] at this
  have hA2 : 2 ≤ (auxGrid cell).card := by omega
  refine ⟨hn_eq, hm2, hr_lo, hr_hi, hsq_lt, hcheap_lt_n, cell, hvalid, hsep, hdict,
    haux_ge, haux_le, hinj1, hinj2, hcof, hjoint, ?_, ?_⟩
  · intro G C hG hC
    have hfit1 := edgeOr_fits_joint hsep hG hdict hC (fun _ => hA2)
    exact ⟨hfit1, maskTable_fits hfit1⟩
  · intro d hd
    have hd' : d < (4 * r + if η then 6 else 0) / 6 := by rwa [hn_eq]
    obtain ⟨hhi, hY_mem, htail⟩ := hmain d hd'
    refine ⟨?_, ?_, ?_⟩
    · intro G hG
      obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := hY_mem G hG
      have hcard : G.card = 3 * n / 2 := by
        have := cubic_edge_card hG1 hG4; rwa [hn_eq] at this
      exact ⟨hG1, hG2, hG3, hG4, hcard, hG5⟩
    · intro s hs
      simpa only [hn_eq] using htail s (by simpa only [hn_eq] using hs)
    · -- Extract `G_hi` and one concrete good `G_lo ∈ familyY r η d` at `s = n`!
      obtain ⟨G_hi, hhiG, hhiC, hhiP, hhiCub, hhiCov, hhiFit1, hhiFit2⟩ := hhi
      have hhi_card : G_hi.card = 3 * n / 2 := by
        have := cubic_edge_card hhiG hhiCub; rwa [hn_eq] at this
      -- `s = n` is below `B_bound n d - 80082 * n / log₂ n` since `log₂ n ≥ 480493 > 6 * 80082`
      have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB_ge : (7 : ℝ) / 6 * (n : ℝ) ≤ B_bound n d := B_bound_ge_seven_sixths hd
      have hdiv_le : 80082 * (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 6 := by
        rw [div_le_iff₀ hlogn_pos]
        have h6 : (480492 : ℝ) * (n : ℝ) ≤ Real.logb 2 (n : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        linarith
      have hs_n : (n : ℝ) ≤ B_bound n d - 80082 * (n : ℝ) / Real.logb 2 (n : ℝ) := by linarith
      -- Show `familyY r η d` is nonempty using `familyY_card_lower`
      have hr4 : 4 ≤ r := by omega
      have hY_log := familyY_card_lower (r := r) (η := η) (d := d) hr4 hd'
      simp only [hn_eq] at hY_log
      have hY_pos : 0 < (familyY r η d).card := by
        by_contra h0
        have hcard0 : (familyY r η d).card = 0 := by omega
        rw [hcard0, Nat.cast_zero, Real.logb_zero] at hY_log
        have hprod : (7 : ℝ) / 6 * (n : ℝ) * 480493 ≤ B_bound n d * Real.logb 2 (n : ℝ) :=
          mul_le_mul hB_ge hlogn (by norm_num) (by linarith)
        linarith
      -- Apply `htail` at `s = n`
      have hbad_le := htail n (by simpa only [hn_eq] using hs_n)
      rw [hn_eq] at hbad_le
      let Y := familyY r η d
      let Bad := Y.filter fun G =>
        Fits {edgeOr (label cell) G} n ∨ Fits {maskedEdgeOr (label cell) G} n
      have h2neg : (2 : ℝ) ^ (-(n : ℤ)) < 1 := by
        rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
        right
        exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hY_card_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY_pos
      have hbad_lt : Bad.card < Y.card := by
        have hlt_r : (Bad.card : ℝ) < (Y.card : ℝ) := by
          calc (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := hbad_le
            _ < (Y.card : ℝ) * 1 := mul_lt_mul_of_pos_left h2neg hY_card_pos
            _ = (Y.card : ℝ) := mul_one _
        exact_mod_cast hlt_r
      have hgood_ne : (Y \ Bad).Nonempty := by
        have hsub : Bad ⊆ Y := filter_subset _ _
        rw [← Finset.card_pos, card_sdiff_of_subset hsub]
        omega
      obtain ⟨G_lo, hGlo_sdiff⟩ := hgood_ne
      obtain ⟨hGlo_Y, hGlo_notBad⟩ := mem_sdiff.mp hGlo_sdiff
      obtain ⟨hloG, hloC, hloP, hloCub, hloCov⟩ := hY_mem G_lo hGlo_Y
      have hlo_card : G_lo.card = 3 * n / 2 := by
        have := cubic_edge_card hloG hloCub; rwa [hn_eq] at this
      have hlo_notFits : ¬ (Fits {edgeOr (label cell) G_lo} n ∨
          Fits {maskedEdgeOr (label cell) G_lo} n) := fun h =>
        hGlo_notBad (mem_filter.mpr ⟨hGlo_Y, h⟩)
      have hlo_not1 : ¬ Fits {edgeOr (label cell) G_lo} n := fun h => hlo_notFits (.inl h)
      have hlo_not2 : ¬ Fits {maskedEdgeOr (label cell) G_lo} n := fun h => hlo_notFits (.inr h)
      -- Joint threshold `J_thresh = (auxGrid cell).card + 3 * n / 2 + k`
      have hlo_joint : Fits (targets (label cell) (auxGrid cell) G_lo)
          ((auxGrid cell).card + 3 * n / 2 + (2 * r + (if η then 3 else 0) + d)) := by
        rw [hjoint G_lo _ hloG hloP]
        obtain ⟨⟨C, hCC, hCcard⟩, _⟩ := hloCov
        exact ⟨C, hCC, by omega⟩
      have hhi_joint : ¬ Fits (targets (label cell) (auxGrid cell) G_hi)
          ((auxGrid cell).card + 3 * n / 2 + (2 * r + (if η then 3 else 0) + d)) := by
        rw [hjoint G_hi _ hhiG hhiP]
        rintro ⟨C, hCC, hCle⟩
        have hge := hhiCov.2 C hCC
        omega
      -- No common single-output threshold `T` separates `G_lo` (YES) from `G_hi` (NO)
      have hno_thresh1 : ∀ T : ℕ,
          ¬ (Fits {edgeOr (label cell) G_lo} T ∧ ¬ Fits {edgeOr (label cell) G_hi} T) := by
        intro T ⟨h1, h2⟩
        by_cases hTn : T ≤ n
        · exact hlo_not1 (fits_mono hTn h1)
        · exact h2 (fits_mono (by omega) hhiFit1)
      have hno_thresh2 : ∀ T : ℕ,
          ¬ (Fits {maskedEdgeOr (label cell) G_lo} T ∧ ¬ Fits {maskedEdgeOr (label cell) G_hi} T) := by
        intro T ⟨h1, h2⟩
        by_cases hTn : T ≤ n
        · exact hlo_not2 (fits_mono hTn h1)
        · exact h2 (fits_mono (by omega) hhiFit2)
      exact ⟨G_lo, G_hi, hGlo_Y, hloG, hloC, hloP, hloCub, hlo_card, hloCov, hlo_joint,
        hhiG, hhiC, hhiP, hhiCub, hhi_card, hhiCov, hhi_joint,
        hhiFit1, hhiFit2, hlo_not1, hlo_not2, hno_thresh1, hno_thresh2⟩

end
end Multi.AdjacentReversal
