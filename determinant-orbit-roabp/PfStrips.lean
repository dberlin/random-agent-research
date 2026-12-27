module

public import Mathlib
public import Pfaffian
public import PfShift
public import Entropy

@[expose] public section

/-!
# Missing edges in shifted graphs: (pfmiss), (pfcap) and Lemma `le:strips`

Section "Proofs for the Pfaffian", subsection "Missing edges".

Graphs are `G : Finset (Edge n)` (vertices `Fin n`, 0-indexed).  The paper's vertices are
`[n] = {1, …, n}`; for an edge `⟨(v, w), h⟩` we write `i = v + 1`, `j = w + 1` (so `i < j`), and
`N = n(n-1)/2` (`pfNr n`).

* `pfmiss`: a shifted graph missing `ij` has `|G| ≤ (i-1)n - C(i,2) + C(j-i,2)` (eq. (pfmiss));
  `pfmiss_sparse`: if moreover `G` is sparse and `i < L - 1`, the `C(max(0, j-L+1), 2)` edges inside
  `[L-1, j-1]` are missing as well.
* `pfL n = ⌊0.46 n⌋` (`pfL_eq_floor`), `IsDenseE G` (contains the clique on `[L]`),
  `isDenseE_iff` (for shifted `G`: dense iff it contains the edge `(L-1)L`), `IsDenseE.mono`,
  `not_isDenseE_anti`.
* `pfcap`, `pfcap_sparse`: eq. (pfcap), `ρ ≤ F(x,y) + 10/n` and `ρ ≤ F_s(x,y) + 10/n`, with
  `x = i/n`, `y = j/n`, `F = 2x - x² + (y-x)²` (`pfF`), `F_s = F - (y - 0.46)₊²` (`pfFs`).
* `strips_a`, `strips_b`: Lemma `le:strips` (a), (b), via the general forms `strips_a_gen`
  (any `0 < a ≤ 0.46 ≤ …` with chord slope `≥ 0.05`) and `strips_b_gen` (any `b ∈ [0.70, 0.724]`).

The proof of (a) follows the paper: `F_s` is nondecreasing in `y` (`pfFs_mono`), and along the line
`y = b - s x + 0.01(a - x)` it is convex; we prove the chord inequality directly from the
decomposition `F_s = (convex quadratic, leading coefficient 2δ) + (δx - c + 0.46)₊²`
(`pfFs_line_eq`, `pfFs_chord`).  The hypothesis `n ≥ n₀ = 10^13` of the paper is not needed for
either part (the statements are proved for all `n`).
-/

namespace DetOrbit

open Finset

variable {n : ℕ}

/-! ### Counting edges inside intervals -/

/-- The endpoints of an edge as a pair of natural numbers (0-indexed). -/
def edgePr (e : Edge n) : ℕ × ℕ := ((e.1.1 : ℕ), (e.1.2 : ℕ))

lemma edgePr_injective : Function.Injective (edgePr (n := n)) := by
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ hh
  simp only [edgePr, Prod.mk.injEq] at hh
  exact Subtype.ext (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))

/-- The pairs `p < q` of natural numbers inside the interval `[lo, hi)`. -/
def stripBox (lo hi : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico lo hi) ×ˢ (Ico lo hi)).filter (fun p => p.1 < p.2)

lemma mem_stripBox {lo hi : ℕ} {p : ℕ × ℕ} : p ∈ stripBox lo hi ↔ lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < hi := by
  obtain ⟨a, b⟩ := p
  simp only [stripBox, mem_filter, mem_product, mem_Ico]
  omega

lemma card_stripBox_add (lo k : ℕ) : (stripBox lo (lo + k)).card = k.choose 2 := by
  induction k with
  | zero =>
    rw [Nat.choose_zero_succ, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_stripBox] at hp
    omega
  | succ k ih =>
    have hsplit : stripBox lo (lo + (k + 1)) =
        stripBox lo (lo + k) ∪ (Ico lo (lo + k)).image (fun p => (p, lo + k)) := by
      ext ⟨p, q⟩
      simp only [mem_union, mem_stripBox, mem_image, mem_Ico, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hq : q < lo + k
        · left; omega
        · right; exact ⟨p, by omega, rfl, by omega⟩
      · rintro (h | ⟨a, ha, rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (stripBox lo (lo + k)) ((Ico lo (lo + k)).image (fun p => (p, lo + k))) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨a, -, rfl⟩ := mem_image.mp hx'
      rw [mem_stripBox] at hx
      dsimp only at hx
      omega
    have hc : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ' k 1
    rw [hsplit, card_union_of_disjoint hdisj, ih,
      card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico, hc,
      Nat.choose_one_right]
    omega

lemma card_stripBox (lo hi : ℕ) : (stripBox lo hi).card = (hi - lo).choose 2 := by
  by_cases h : lo ≤ hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [card_stripBox_add]
    congr 1
    omega
  · rw [show hi - lo = 0 by omega, Nat.choose_zero_succ, card_eq_zero,
      eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_stripBox] at hp
    omega

lemma stripBox_mono {lo lo' hi : ℕ} (h : lo ≤ lo') : stripBox lo' hi ⊆ stripBox lo hi := by
  intro p hp
  rw [mem_stripBox] at *
  omega

/-! ### Dense and sparse graphs -/

/-- `L = ⌊0.46 n⌋` (as a natural number). -/
def pfL (n : ℕ) : ℕ := 46 * n / 100

lemma pfL_eq_floor (n : ℕ) : pfL n = ⌊(0.46 : ℝ) * n⌋₊ := by
  rw [show (0.46 : ℝ) * n = ((46 * n : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]
  rfl

lemma pfL_le (n : ℕ) : (pfL n : ℝ) ≤ 0.46 * n := by
  have h : 100 * pfL n ≤ 46 * n := by unfold pfL; omega
  have h' : (100 : ℝ) * pfL n ≤ 46 * n := by exact_mod_cast h
  linarith

lemma pfL_gt (n : ℕ) : 0.46 * (n : ℝ) - 1 < pfL n := by
  have h : 46 * n < 100 * (pfL n + 1) := by unfold pfL; omega
  have h' : (46 : ℝ) * n < 100 * (pfL n + 1) := by exact_mod_cast h
  linarith

/-- `G` is *dense* if it contains the clique on `[L]`, i.e. every edge `pq` (0-indexed) with
`q < L`; otherwise it is *sparse*. -/
def IsDenseE (G : Finset (Edge n)) : Prop := ∀ e : Edge n, (e.1.2 : ℕ) < pfL n → e ∈ G

/-- Supergraphs of dense graphs are dense. -/
lemma IsDenseE.mono {G H : Finset (Edge n)} (hGH : G ⊆ H) (hG : IsDenseE G) : IsDenseE H :=
  fun e he => hGH (hG e he)

/-- Subgraphs of sparse graphs are sparse. -/
lemma not_isDenseE_anti {G H : Finset (Edge n)} (hGH : G ⊆ H) (hH : ¬ IsDenseE H) :
    ¬ IsDenseE G :=
  fun hG => hH (hG.mono hGH)

/-- In a sparse shifted graph, no edge `pq` (0-indexed) has `p ≥ L - 2` and `q ≥ L - 1`
(1-indexed: `p ≥ L - 1`, `q ≥ L`). -/
lemma sparse_no_high {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G) {e : Edge n}
    (he : e ∈ G) : ¬ (pfL n ≤ (e.1.1 : ℕ) + 2 ∧ pfL n ≤ (e.1.2 : ℕ) + 1) := by
  rintro ⟨h1, h2⟩
  apply hs
  rintro ⟨⟨p, q⟩, hpq⟩ hq
  have hpq' : (p : ℕ) < q := Fin.lt_def.mp hpq
  simp only at hq hpq'
  exact hG e he p q hpq (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))

/-- A shifted graph is dense iff it contains the edge `(L-1)L` (1-indexed), i.e. the edge with
0-indexed endpoints `L - 2`, `L - 1`.  (Here `2 ≤ L`, i.e. `n ≥ 5`.) -/
theorem isDenseE_iff {G : Finset (Edge n)} (hG : IsShiftedE G) (hL : 2 ≤ pfL n) :
    IsDenseE G ↔ ∃ e ∈ G, (e.1.1 : ℕ) = pfL n - 2 ∧ (e.1.2 : ℕ) = pfL n - 1 := by
  constructor
  · intro h
    have hLn : pfL n - 1 < n := by unfold pfL at *; omega
    refine ⟨⟨(⟨pfL n - 2, by omega⟩, ⟨pfL n - 1, hLn⟩), Fin.lt_def.mpr (by simp; omega)⟩,
      h _ (by simp; omega), rfl, rfl⟩
  · rintro ⟨e, he, h1, h2⟩
    by_contra hs
    exact sparse_no_high hG hs he ⟨by omega, by omega⟩

/-! ### Eq. (pfmiss) -/

/-- (pfmiss), in natural numbers with 0-indexed `v < w`:
`|G| + C(n-v, 2) ≤ C(n, 2) + C(w-v, 2)`. -/
theorem pfmiss_nat {G : Finset (Edge n)} (hG : IsShiftedE G) {v w : Fin n} (h : v < w)
    (he : (⟨(v, w), h⟩ : Edge n) ∉ G) :
    G.card + (n - v).choose 2 ≤ n.choose 2 + ((w : ℕ) - v).choose 2 := by
  have hsub : G.image edgePr ⊆ (stripBox 0 n \ stripBox v n) ∪ stripBox v w := by
    intro x hx
    obtain ⟨⟨⟨p, q⟩, hpq⟩, hmem, rfl⟩ := mem_image.mp hx
    have hpq' : (p : ℕ) < q := Fin.lt_def.mp hpq
    have hp := p.isLt
    have hq := q.isLt
    have hvw := Fin.lt_def.mp h
    simp only [edgePr, mem_union, mem_sdiff, mem_stripBox]
    by_cases hpv : (p : ℕ) < v
    · left; omega
    · right
      by_contra hc
      exact he (hG _ hmem v w h (Fin.le_def.mpr (by simp; omega)) (Fin.le_def.mpr (by simp; omega)))
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ edgePr_injective] at h1
  have h2 := card_union_le (stripBox 0 n \ stripBox v n) (stripBox v w)
  have h3 := card_sdiff_add_card_eq_card (stripBox_mono (hi := n) (Nat.zero_le (v : ℕ)))
  simp only [card_stripBox, Nat.sub_zero] at h2 h3
  omega

/-- (pfmiss), sparse refinement, in natural numbers: if `G` is moreover sparse and
`v + 2 < L` (1-indexed `i < L - 1`), then `|G| + C(n-v, 2) + C(w+2-L, 2) ≤ C(n, 2) + C(w-v, 2)`
(`w + 2 - L` is truncated subtraction, i.e. `max(0, j - L + 1)`). -/
theorem pfmiss_sparse_nat {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G)
    {v w : Fin n} (h : v < w) (he : (⟨(v, w), h⟩ : Edge n) ∉ G) (hvL : (v : ℕ) + 2 < pfL n) :
    G.card + (n - v).choose 2 + ((w : ℕ) + 2 - pfL n).choose 2 ≤
      n.choose 2 + ((w : ℕ) - v).choose 2 := by
  have hsub : G.image edgePr ⊆
      (stripBox 0 n \ stripBox v n) ∪ (stripBox v w \ stripBox (pfL n - 2) w) := by
    intro x hx
    obtain ⟨⟨⟨p, q⟩, hpq⟩, hmem, rfl⟩ := mem_image.mp hx
    have hpq' : (p : ℕ) < q := Fin.lt_def.mp hpq
    have hp := p.isLt
    have hq := q.isLt
    have hvw := Fin.lt_def.mp h
    have hhigh := sparse_no_high hG hs hmem
    simp only at hhigh
    simp only [edgePr, mem_union, mem_sdiff, mem_stripBox]
    by_cases hpv : (p : ℕ) < v
    · left; omega
    · right
      by_cases hc : (w : ℕ) ≤ q
      · exact absurd (hG _ hmem v w h (Fin.le_def.mpr (by simp; omega)) (Fin.le_def.mpr hc)) he
      · omega
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ edgePr_injective] at h1
  have h2 := card_union_le (stripBox 0 n \ stripBox v n) (stripBox v w \ stripBox (pfL n - 2) w)
  have h3 := card_sdiff_add_card_eq_card (stripBox_mono (hi := n) (Nat.zero_le (v : ℕ)))
  have h4 := card_sdiff_add_card_eq_card (stripBox_mono (hi := (w : ℕ))
    (show (v : ℕ) ≤ pfL n - 2 by omega))
  simp only [card_stripBox, Nat.sub_zero] at h2 h3 h4
  rw [show (w : ℕ) - (pfL n - 2) = (w : ℕ) + 2 - pfL n by omega] at h4
  omega

/-- (pfmiss) over `ℝ`, polynomial form: `|G| ≤ (i-1)n - i(i-1)/2 + (j-i)(j-i-1)/2`. -/
lemma pfmiss_real {G : Finset (Edge n)} (hG : IsShiftedE G) {v w : Fin n} (h : v < w)
    (he : (⟨(v, w), h⟩ : Edge n) ∉ G) :
    (G.card : ℝ) ≤ (((v : ℕ) : ℝ) + 1 - 1) * n - (((v : ℕ) : ℝ) + 1) * ((v : ℕ) : ℝ) / 2 +
      ((((w : ℕ) : ℝ) + 1) - (((v : ℕ) : ℝ) + 1)) *
        ((((w : ℕ) : ℝ) + 1) - (((v : ℕ) : ℝ) + 1) - 1) / 2 := by
  have key := pfmiss_nat hG h he
  have hvn : (v : ℕ) ≤ n := v.isLt.le
  have hvw : (v : ℕ) ≤ w := (Fin.lt_def.mp h).le
  have hr : (G.card : ℝ) + ((n - v).choose 2 : ℕ) ≤ (n.choose 2 : ℕ) + (((w : ℕ) - v).choose 2 : ℕ) := by
    exact_mod_cast key
  rw [Nat.cast_choose_two ℝ _, Nat.cast_choose_two ℝ _, Nat.cast_choose_two ℝ _, Nat.cast_sub hvn,
    Nat.cast_sub hvw] at hr
  nlinarith

/-- **(pfmiss)**: a shifted graph missing the edge `ij` (`i = v+1 < j = w+1`) has
`|G| ≤ (i-1)n - C(i,2) + C(j-i,2)`. -/
theorem pfmiss {G : Finset (Edge n)} (hG : IsShiftedE G) {v w : Fin n} (h : v < w)
    (he : (⟨(v, w), h⟩ : Edge n) ∉ G) :
    (G.card : ℝ) ≤ (((v : ℕ) + 1 : ℕ) - 1 : ℝ) * n - (((v : ℕ) + 1).choose 2 : ℕ) +
      ((((w : ℕ) + 1) - ((v : ℕ) + 1)).choose 2 : ℕ) := by
  have hr := pfmiss_real hG h he
  have hvw : (v : ℕ) ≤ w := (Fin.lt_def.mp h).le
  rw [Nat.add_sub_add_right, Nat.cast_choose_two ℝ _, Nat.cast_choose_two ℝ _, Nat.cast_sub hvw]
  push_cast
  linarith

/-- **(pfmiss), sparse refinement**: if `G` is moreover sparse and `i < L - 1`, then
`|G| ≤ (i-1)n - C(i,2) + C(j-i,2) - C(max(0, j-L+1), 2)`. -/
theorem pfmiss_sparse {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G)
    {v w : Fin n} (h : v < w) (he : (⟨(v, w), h⟩ : Edge n) ∉ G)
    (hiL : (v : ℕ) + 1 < pfL n - 1) :
    (G.card : ℝ) ≤ (((v : ℕ) + 1 : ℕ) - 1 : ℝ) * n - (((v : ℕ) + 1).choose 2 : ℕ) +
      ((((w : ℕ) + 1) - ((v : ℕ) + 1)).choose 2 : ℕ) - ((((w : ℕ) + 1) + 1 - pfL n).choose 2 : ℕ) := by
  have key := pfmiss_sparse_nat hG hs h he (by omega)
  have hvn : (v : ℕ) ≤ n := v.isLt.le
  have hvw : (v : ℕ) ≤ w := (Fin.lt_def.mp h).le
  have hr : (G.card : ℝ) + ((n - v).choose 2 : ℕ) + (((w : ℕ) + 2 - pfL n).choose 2 : ℕ) ≤
      (n.choose 2 : ℕ) + (((w : ℕ) - v).choose 2 : ℕ) := by
    exact_mod_cast key
  rw [Nat.cast_choose_two ℝ (n - v), Nat.cast_choose_two ℝ (n), Nat.cast_sub hvn] at hr
  rw [Nat.add_sub_add_right, Nat.cast_choose_two ℝ ((v : ℕ) + 1),
    show (w : ℕ) + 1 + 1 - pfL n = (w : ℕ) + 2 - pfL n by omega]
  push_cast
  nlinarith

/-! ### Eq. (pfcap) -/

/-- `N = n(n-1)/2` as a real number. -/
noncomputable def pfNr (n : ℕ) : ℝ := (n : ℝ) * (n - 1) / 2

/-- `F(x, y) = 2x - x² + (y - x)²`. -/
noncomputable def pfF (x y : ℝ) : ℝ := 2 * x - x ^ 2 + (y - x) ^ 2

/-- `F_s(x, y) = F(x, y) - (y - 0.46)₊²`. -/
noncomputable def pfFs (x y : ℝ) : ℝ := pfF x y - (max (y - 0.46) 0) ^ 2

/-- **(pfcap)**, first part: if a shifted `G` with `|G| ≥ ρN - 1` (`ρ ≤ 1`) misses `ij`, then
`ρ ≤ F(i/n, j/n) + 10/n`. -/
theorem pfcap {G : Finset (Edge n)} (hG : IsShiftedE G) {v w : Fin n} (h : v < w)
    (he : (⟨(v, w), h⟩ : Edge n) ∉ G) {ρ : ℝ} (hρ : ρ ≤ 1) (hcard : ρ * pfNr n - 1 ≤ G.card) :
    ρ ≤ pfF ((((v : ℕ) : ℝ) + 1) / n) ((((w : ℕ) : ℝ) + 1) / n) + 10 / n := by
  have hr := pfmiss_real hG h he
  unfold pfNr at hcard
  set i : ℝ := ((v : ℕ) : ℝ) + 1 with hi
  set j : ℝ := ((w : ℕ) : ℝ) + 1 with hj
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := w.isLt; omega)
  have hin : i ≤ n := by
    rw [hi]; exact_mod_cast (show (v : ℕ) + 1 ≤ n from v.isLt)
  have hj0 : 0 ≤ j := by positivity
  have hρn : ρ * n ≤ n := by nlinarith
  have key : ρ * n ^ 2 ≤ 2 * i * n - i ^ 2 + (j - i) ^ 2 + 10 * n := by nlinarith
  have e : pfF (i / n) (j / n) + 10 / n = (2 * i * n - i ^ 2 + (j - i) ^ 2 + 10 * n) / n ^ 2 := by
    unfold pfF; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- **(pfcap)**, second part: if moreover `G` is sparse and `i < L - 1`, then
`ρ ≤ F_s(i/n, j/n) + 10/n`. -/
theorem pfcap_sparse {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G)
    {v w : Fin n} (h : v < w) (he : (⟨(v, w), h⟩ : Edge n) ∉ G)
    (hiL : (v : ℕ) + 1 < pfL n - 1) {ρ : ℝ} (hρ : ρ ≤ 1) (hcard : ρ * pfNr n - 1 ≤ G.card) :
    ρ ≤ pfFs ((((v : ℕ) : ℝ) + 1) / n) ((((w : ℕ) : ℝ) + 1) / n) + 10 / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := w.isLt; omega)
  have hn0 : (0 : ℝ) < n := by linarith
  by_cases hy : (((w : ℕ) : ℝ) + 1) ≤ 0.46 * n
  · have hm : max ((((w : ℕ) : ℝ) + 1) / n - 0.46) 0 = 0 := by
      apply max_eq_right
      rw [sub_nonpos, div_le_iff₀ hn0]; linarith
    unfold pfFs
    rw [hm]
    simpa using pfcap hG h he hρ hcard
  · push Not at hy
    have hr := pfmiss_sparse hG hs h he hiL
    unfold pfNr at hcard
    have hLw : pfL n < (w : ℕ) + 1 := by
      have := pfL_le n
      exact_mod_cast (show (pfL n : ℝ) < ((w : ℕ) : ℝ) + 1 by linarith)
    have hvw : (v : ℕ) ≤ w := (Fin.lt_def.mp h).le
    rw [Nat.cast_choose_two ℝ ((w : ℕ) + 1 + 1 - pfL n), Nat.cast_sub (by omega),
      Nat.add_sub_add_right, Nat.cast_choose_two ℝ ((v : ℕ) + 1),
      Nat.cast_choose_two ℝ ((w : ℕ) - v), Nat.cast_sub hvw] at hr
    push_cast at hr
    set i : ℝ := ((v : ℕ) : ℝ) + 1 with hi
    set j : ℝ := ((w : ℕ) : ℝ) + 1 with hj
    set L : ℝ := (pfL n : ℝ) with hLdef
    have hL := pfL_le n
    rw [← hLdef] at hL
    have hin : i ≤ n := by
      rw [hi]; exact_mod_cast (show (v : ℕ) + 1 ≤ n from v.isLt)
    have hj0 : 0 ≤ j := by positivity
    have hρn : ρ * n ≤ n := by nlinarith
    have hjL : 0.46 * n ≤ j - L + 0.46 * n - 0.46 * n + L := by linarith
    have hsq : (j - 0.46 * n) ^ 2 ≤ (j + 1 - L) * (j - L) := by
      nlinarith
    have key : ρ * n ^ 2 ≤ 2 * i * n - i ^ 2 + (j - i) ^ 2 - (j - 0.46 * n) ^ 2 + 10 * n := by
      nlinarith
    have hm : max (j / n - 0.46) 0 = (j - 0.46 * n) / n := by
      rw [max_eq_left]
      · field_simp
      · rw [sub_nonneg, le_div_iff₀ hn0]; linarith
    have e : pfFs (i / n) (j / n) + 10 / n =
        (2 * i * n - i ^ 2 + (j - i) ^ 2 - (j - 0.46 * n) ^ 2 + 10 * n) / n ^ 2 := by
      unfold pfFs pfF; rw [hm]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-! ### Lemma `le:strips` (a) -/

/-- For `x ≤ 0.46`, `F_s(x, ·)` is nondecreasing on `[x, ∞)`. -/
lemma pfFs_mono {x y y' : ℝ} (hx : x ≤ 0.46) (hxy : x ≤ y) (hyy : y ≤ y') :
    pfFs x y ≤ pfFs x y' := by
  unfold pfFs pfF
  rcases le_total y 0.46 with h1 | h1 <;> rcases le_total y' 0.46 with h2 | h2
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show 0.46 - x ≤ 2 * y' - x - 0.46 by linarith)
      (show 0 ≤ 0.46 - x by linarith)]
  · have : y = y' := by linarith
    subst this; exact le_rfl
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hyy (show 0 ≤ 0.46 - x by linarith)]

/-- Along the line `y = c - δx`, `F_s` is a quadratic with leading coefficient `2δ` plus the
convex term `(δx - c + 0.46)₊²` (using `u₊² = u² - (-u)₊²`). -/
lemma pfFs_line_eq (c δ t : ℝ) :
    pfFs t (c - δ * t) = (2 * t - t ^ 2 + (c - δ * t - t) ^ 2 - (c - δ * t - 0.46) ^ 2) +
      (max (δ * t - (c - 0.46)) 0) ^ 2 := by
  unfold pfFs pfF
  rcases le_total (c - δ * t - 0.46) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Convexity of `F_s` along the line `y = c - δx` (`δ ≥ 0`), in chord form on `[0, a]`. -/
lemma pfFs_chord {a c δ x : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    a * pfFs x (c - δ * x) ≤ (a - x) * pfFs 0 (c - δ * 0) + x * pfFs a (c - δ * a) := by
  rw [pfFs_line_eq, pfFs_line_eq, pfFs_line_eq]
  set m0 := max (δ * 0 - (c - 0.46)) 0
  set ma := max (δ * a - (c - 0.46)) 0
  set mx := max (δ * x - (c - 0.46)) 0
  have hm0 : 0 ≤ m0 := le_max_right _ _
  have hma : 0 ≤ ma := le_max_right _ _
  have hmx : 0 ≤ mx := le_max_right _ _
  have h1 : a * mx ≤ (a - x) * m0 + x * ma := by
    have e1 := le_max_left (δ * 0 - (c - 0.46)) 0
    have e2 := le_max_left (δ * a - (c - 0.46)) 0
    have p1 : (a - x) * (δ * 0 - (c - 0.46)) ≤ (a - x) * m0 :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    have p2 : x * (δ * a - (c - 0.46)) ≤ x * ma := mul_le_mul_of_nonneg_left e2 hx0
    have p3 : 0 ≤ (a - x) * m0 := mul_nonneg (by linarith) hm0
    have p4 : 0 ≤ x * ma := mul_nonneg hx0 hma
    rcases le_total (δ * x - (c - 0.46)) 0 with h | h
    · have : mx = 0 := max_eq_right h
      rw [this]; linarith
    · have : mx = δ * x - (c - 0.46) := max_eq_left h
      rw [this]; nlinarith
  have h2 : (a * mx) ^ 2 ≤ ((a - x) * m0 + x * ma) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((a - x) * m0 + x * ma) ^ 2 + x * (a - x) * (m0 - ma) ^ 2 =
      a * ((a - x) * m0 ^ 2 + x * ma ^ 2) := by ring
  have h4 : 0 ≤ x * (a - x) * (m0 - ma) ^ 2 := by
    have : 0 ≤ x * (a - x) := mul_nonneg hx0 (by linarith)
    positivity
  have h5 : a * mx ^ 2 ≤ (a - x) * m0 ^ 2 + x * ma ^ 2 := by
    have : a * (a * mx ^ 2) ≤ a * ((a - x) * m0 ^ 2 + x * ma ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this ha
  have h6 : 0 ≤ 2 * δ * a * x * (a - x) := by
    have : 0 ≤ x * (a - x) := mul_nonneg hx0 (by linarith)
    have : 0 ≤ 2 * δ * a := by positivity
    nlinarith
  nlinarith

/-- Core real inequality for (a): a point below the line `y = b - s x + 0.01(a - x)` with
`x ≤ a - 10^9/n` has `F_s(x, y) + 10/n < 2a - a²`. -/
lemma strip_a_core {a b i j : ℝ} {n : ℝ} (ha : 0 < a) (ha' : a ≤ 0.46) (hab : a ≤ b)
    (hchord : 0.05 * a ≤ (2 * a - a ^ 2) - pfFs 0 (b + 0.01 * a)) (hn : 0 < n) (hi0 : 0 ≤ i)
    (hij : i ≤ j) (hiK : i ≤ a * n - 10 ^ 9)
    (hj : j ≤ b * n - (b - a) / a * i + 0.01 * (a * n - i)) :
    pfFs (i / n) (j / n) + 10 / n < 2 * a - a ^ 2 := by
  set c := b + 0.01 * a with hc
  set δ := (b - a) / a + 0.01 with hδdef
  have hδ : 0 ≤ δ := by
    have : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
    linarith
  set x := i / n with hx
  have hx0 : 0 ≤ x := div_nonneg hi0 hn.le
  have hxK : x ≤ a - 10 ^ 9 / n := by
    rw [hx, div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; linarith
  have hxa : x ≤ a := by
    have : 0 ≤ 10 ^ 9 / n := by positivity
    linarith
  have hxy : x ≤ j / n := div_le_div_of_nonneg_right hij hn.le
  have hyl : j / n ≤ c - δ * x := by
    rw [div_le_iff₀ hn]
    have e : (c - δ * x) * n = b * n - (b - a) / a * i + 0.01 * (a * n - i) := by
      rw [hc, hδdef, hx]; field_simp; ring
    linarith
  have hmono := pfFs_mono (by linarith) hxy hyl
  have hch := pfFs_chord (c := c) ha hδ hx0 hxa
  have hla : c - δ * a = a := by
    rw [hc, hδdef]; field_simp; ring
  have hFa : pfFs a (c - δ * a) = 2 * a - a ^ 2 := by
    rw [hla]; unfold pfFs pfF
    rw [max_eq_right (by linarith)]; ring
  rw [hFa, show c - δ * 0 = c by ring] at hch
  have h1 : a * pfFs x (c - δ * x) ≤ a * ((2 * a - a ^ 2) - 0.05 * (a - x)) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left h1 ha
  have h3 : 0.05 * (10 ^ 9 / n) > 10 / n := by
    rw [gt_iff_lt, mul_div_assoc', div_lt_div_iff_of_pos_right hn]; norm_num
  linarith

/-- **Lemma `le:strips` (a), general form.**  Let `0 < a ≤ 0.46`, `a ≤ b`, `s = (b-a)/a`, and
suppose the chord slope condition `F_s(a, a) - F_s(0, b + 0.01a) ≥ 0.05 a`.  A sparse shifted
graph with at least `(2a - a²)N - 1` edges contains every edge `ij` with `i ≤ an - 10^9` and
`i < j ≤ bn - si + 0.01(an - i)`. -/
theorem strips_a_gen {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 0.46) (hab : a ≤ b)
    (hchord : 0.05 * a ≤ (2 * a - a ^ 2) - pfFs 0 (b + 0.01 * a))
    {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G)
    (hcard : (2 * a - a ^ 2) * pfNr n - 1 ≤ G.card) {v w : Fin n} (h : v < w)
    (hi : (((v : ℕ) : ℝ) + 1) ≤ a * n - 10 ^ 9)
    (hj : (((w : ℕ) : ℝ) + 1) ≤
      b * n - (b - a) / a * (((v : ℕ) : ℝ) + 1) + 0.01 * (a * n - (((v : ℕ) : ℝ) + 1))) :
    (⟨(v, w), h⟩ : Edge n) ∈ G := by
  by_contra he
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by have := w.isLt; omega
    exact_mod_cast this
  have hiL : (v : ℕ) + 1 < pfL n - 1 := by
    have h1 := pfL_gt n
    have h2 : (((v : ℕ) : ℝ) + 1) + 1 + 1 < pfL n := by nlinarith
    have h3 : (v : ℕ) + 1 + 1 + 1 < pfL n := by exact_mod_cast h2
    omega
  have hρ : 2 * a - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - a)]
  have hcap := pfcap_sparse hG hs h he hiL hρ hcard
  have hij : (((v : ℕ) : ℝ) + 1) ≤ ((w : ℕ) : ℝ) + 1 := by
    have := (Fin.lt_def.mp h).le
    have : ((v : ℕ) : ℝ) ≤ (w : ℕ) := by exact_mod_cast this
    linarith
  have := strip_a_core ha ha' hab hchord hn0 (by positivity) hij hi hj
  linarith

lemma a0_bounds : 0.2928 < a0 ∧ a0 < 0.2929 := by
  unfold a0; constructor <;> linarith [b0_gt, b0_lt]

lemma astar_bounds : 0.2763 < astar ∧ astar < 0.2764 := by
  unfold astar; constructor <;> linarith [bstar_gt, bstar_lt]

lemma pfFs_zero {c : ℝ} (hc : 0.46 ≤ c) : pfFs 0 c = 0.46 * (2 * c - 0.46) := by
  unfold pfFs pfF
  rw [max_eq_left (by linarith)]; ring

/-- **Lemma `le:strips` (a).**  Let `(a, b)` be `(a₀, b₀)`, `(a_*, b_*)` or `(a₀, 0.74)` and
`s = (b-a)/a`.  A sparse shifted graph with at least `(2a - a²)N - 1` edges contains every edge
`ij` with `i ≤ an - K₀` (`K₀ = 10^9`) and `i < j ≤ bn - si + 0.01(an - i)`.  (Valid for every
`n`; the paper's `n ≥ n₀` is not needed.) -/
theorem strips_a {a b : ℝ}
    (hab : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar) ∨ (a = a0 ∧ b = 0.74))
    {G : Finset (Edge n)} (hG : IsShiftedE G) (hs : ¬ IsDenseE G)
    (hcard : (2 * a - a ^ 2) * pfNr n - 1 ≤ G.card) {v w : Fin n} (h : v < w)
    (hi : (((v : ℕ) : ℝ) + 1) ≤ a * n - 10 ^ 9)
    (hj : (((w : ℕ) : ℝ) + 1) ≤
      b * n - (b - a) / a * (((v : ℕ) : ℝ) + 1) + 0.01 * (a * n - (((v : ℕ) : ℝ) + 1))) :
    (⟨(v, w), h⟩ : Edge n) ∈ G := by
  have hb0 := b0_gt
  have hb0' := b0_lt
  have hbs := bstar_gt
  have hbs' := bstar_lt
  obtain ⟨ha1, ha2⟩ := a0_bounds
  obtain ⟨hs1, hs2⟩ := astar_bounds
  have ea0 : a0 = 1 - b0 := rfl
  have eas : astar = 1 - bstar := rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine strips_a_gen (by linarith) (by linarith) (by linarith) ?_ hG hs hcard h hi hj
    rw [pfFs_zero (by linarith), ea0]; nlinarith
  · refine strips_a_gen (by linarith) (by linarith) (by linarith) ?_ hG hs hcard h hi hj
    rw [pfFs_zero (by linarith), eas]; nlinarith
  · refine strips_a_gen (by linarith) (by linarith) (by linarith) ?_ hG hs hcard h hi hj
    rw [pfFs_zero (by linarith)]; nlinarith

/-! ### Lemma `le:strips` (b) -/

/-- Core real inequality for (b), scaled by `n²`. -/
lemma strip_b_core {b i j n : ℝ} (hb1 : 0.70 ≤ b) (hb2 : b ≤ 0.724) (hn : 0 < n) (hi : 0 ≤ i)
    (hL : 0.46 * n < j) (hj : j ≤ b * n - 0.99 * i - 100) :
    pfF (i / n) (j / n) + 10 / n < b ^ 2 := by
  set J := b * n - 0.99 * i with hJ
  have hbn1 : 0.70 * n ≤ b * n := mul_le_mul_of_nonneg_right hb1 hn.le
  have hbn2 : b * n ≤ 0.724 * n := mul_le_mul_of_nonneg_right hb2 hn.le
  have e1 : 2 * i * n - i ^ 2 + (j - i) ^ 2 =
      b ^ 2 * n ^ 2 + i * (2 * n - 3.98 * (b * n) + 2.9601 * i) - (J - j) * (J + j - 2 * i) := by
    rw [hJ]; ring
  have e2 : 2 * n - 3.98 * (b * n) + 2.9601 * i ≤ 0 := by linarith
  have e3 : i * (2 * n - 3.98 * (b * n) + 2.9601 * i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hi e2
  have e4 : 100 * (0.38 * n) ≤ (J - j) * (J + j - 2 * i) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have key : 2 * i * n - i ^ 2 + (j - i) ^ 2 + 10 * n < b ^ 2 * n ^ 2 := by
    rw [e1]; linarith
  have e : pfF (i / n) (j / n) + 10 / n = (2 * i * n - i ^ 2 + (j - i) ^ 2 + 10 * n) / n ^ 2 := by
    unfold pfF; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

/-- **Lemma `le:strips` (b), general form**: for `b ∈ [0.70, 0.724]`, a dense shifted graph with
at least `b²N - 1` edges contains every edge `ij` with `i < j ≤ bn - 0.99i - 100`. -/
theorem strips_b_gen {b : ℝ} (hb1 : 0.70 ≤ b) (hb2 : b ≤ 0.724)
    {G : Finset (Edge n)} (hG : IsShiftedE G) (hd : IsDenseE G)
    (hcard : b ^ 2 * pfNr n - 1 ≤ G.card) {v w : Fin n} (h : v < w)
    (hj : (((w : ℕ) : ℝ) + 1) ≤ b * n - 0.99 * (((v : ℕ) : ℝ) + 1) - 100) :
    (⟨(v, w), h⟩ : Edge n) ∈ G := by
  by_cases hwL : (w : ℕ) < pfL n
  · exact hd _ hwL
  by_contra he
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by have := w.isLt; omega
    exact_mod_cast this
  have hρ : b ^ 2 ≤ 1 := by nlinarith
  have hcap := pfcap hG h he hρ hcard
  have hjL : 0.46 * (n : ℝ) < ((w : ℕ) : ℝ) + 1 := by
    have h1 := pfL_gt n
    have h2 : (pfL n : ℝ) ≤ (w : ℕ) := by exact_mod_cast (not_lt.mp hwL)
    linarith
  have := strip_b_core hb1 hb2 hn0 (by positivity) hjL hj
  linarith

/-- **Lemma `le:strips` (b).**  Let `b ∈ {0.70, b₀, b_*}`.  A dense shifted graph with at least
`b²N - 1` edges contains every edge `ij` with `i < j ≤ bn - 0.99i - 100`.  (Valid for every `n`.) -/
theorem strips_b {b : ℝ} (hb : b = 0.70 ∨ b = b0 ∨ b = bstar)
    {G : Finset (Edge n)} (hG : IsShiftedE G) (hd : IsDenseE G)
    (hcard : b ^ 2 * pfNr n - 1 ≤ G.card) {v w : Fin n} (h : v < w)
    (hj : (((w : ℕ) : ℝ) + 1) ≤ b * n - 0.99 * (((v : ℕ) : ℝ) + 1) - 100) :
    (⟨(v, w), h⟩ : Edge n) ∈ G := by
  have hb0 := b0_gt
  have hb0' := b0_lt
  have hbs := bstar_gt
  have hbs' := bstar_lt
  have hb1 : 0.70 ≤ b := by rcases hb with rfl | rfl | rfl <;> linarith
  have hb2 : b ≤ 0.724 := by rcases hb with rfl | rfl | rfl <;> linarith
  exact strips_b_gen hb1 hb2 hG hd hcard h hj

end DetOrbit
