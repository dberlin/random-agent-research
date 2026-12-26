module

public import PachProject

/-! A sequence of forced rows and the projected distances remaining after the final colour deletion. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp Module
open scoped InnerProductSpace

variable {d : ℕ} {ι : Fin d → Type*}

/-- The index `a` records the number of good projected distances for each colour,
including colours chosen later. `W` is the actual span of the selected rows. -/
inductive ForcedRows (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (E : Fin d → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Finset (Fin d) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) → (Fin d → ℕ) → Prop where
  | nil : ForcedRows w v E t ∅ ⊥ 0
  | step {S W a} (prev : ForcedRows w v E t S W a) {i} (fresh : i ∉ S)
      (r : ι i) (pos : 0 < w i r) (G : Finset (Fin d)) (many : d < 1024 * G.card)
      (good : let x := toLp 2 (v i r)
              let z := Wᗮ.starProjection x
              let u := NormedSpace.normalize z
              t ≤ ‖z‖ ∧ ‖u‖ = 1 ∧ u ∈ Wᗮ ∧
                finrank ℝ (W ⊔ Submodule.span ℝ {x} : Submodule ℝ (EuclideanSpace ℝ (Fin d))) =
                  finrank ℝ W + 1 ∧
                ∀ k ∈ G, ∀ y ∈ W.map (E k).toEuclideanLin, t ≤ ‖(E k).toEuclideanLin u - y‖) :
      ForcedRows w v E t (insert i S) (W ⊔ Submodule.span ℝ {toLp 2 (v i r)})
        (fun k => a k + if k ∈ G then 1 else 0)

variable {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
    {E : Fin d → Matrix (Fin d) (Fin d) ℝ} {t : ℝ} {S : Finset (Fin d)}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {a : Fin d → ℕ}

theorem ForcedRows.dimension (f : ForcedRows w v E t S W a) : finrank ℝ W = S.card := by
  induction f with
  | nil => simp
  | step _ fresh _ _ _ _ good ih => rw [good.2.2.2.1, ih, card_insert_of_notMem fresh]

/-- Remove an arbitrary small set of colours, even one chosen after the rows. -/
theorem ForcedRows.incidences (f : ForcedRows w v E t S W a)
    (B : Finset (Fin d)) (hb : 2048 * B.card ≤ d) :
    S.card * d ≤ 2048 * ∑ i ∈ univ \ B, a i := by
  induction f with
  | nil => simp
  | @step S W a prev i fresh r pos G many good ih =>
    have cut : G.card ≤ (G \ B).card + B.card := by
      have h := card_le_card (show G ⊆ (G \ B) ∪ B by intro x hx; simp; tauto)
      exact h.trans (card_union_le _ _)
    have eq : ∑ k ∈ univ \ B, (if k ∈ G then 1 else 0 : ℕ) = (G \ B).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext k
      simp [and_comm]
    rw [sum_add_distrib, eq, card_insert_of_notMem fresh, Nat.succ_mul, Nat.mul_add]
    omega

variable [∀ i, Fintype (ι i)]

theorem exists_simultaneous_forced_rows (hd : 0 < d)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hmass : ∀ i, ∑ a, w i a ≤ 1)
    (hv : ∀ i a, 0 < w i a → ‖toLp 2 (v i a)‖ ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    {ε : ℝ} (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32)
    (H : Fin d → Matrix (Fin d) (Fin d) ℝ) (hH : ∀ i, (H i).PosSemidef) (b : ℝ) :
    let E := fun i => thinProjector (hH i).isHermitian b
    let M := (d : ℝ)⁻¹ • ∑ i, E i
    ∃ hM : M.IsHermitian,
      let l := ((univ.filter fun i =>
        1 / 8 ≤ hM.eigenvalues (Tuple.sort hM.eigenvalues i)).card : ℝ)
      let q := ⌈l / 64⌉₊
      ∃ S W a, ForcedRows w v E (√(l / d) / 32) S W a ∧ S.card = q ∧ finrank ℝ W = q ∧
        (2048 * q ≤ d → q * d ≤ 2048 * ∑ i ∈ univ \ S, a i) := by
  intro E M
  obtain ⟨hM, hL, hE, ht, havg⟩ := largeProjector_average H hH b
  let L := largeProjector hM (1 / 8)
  refine ⟨hM, ?_⟩
  change L.trace = _ at ht
  rw [← ht]
  let q := ⌈L.trace / 64⌉₊
  have build (n : ℕ) (hn : n ≤ q) :
      ∃ S W a, ForcedRows w v E (√(L.trace / d) / 32) S W a ∧ S.card = n := by
    induction n with
    | zero => exact ⟨_, _, _, .nil, rfl⟩
    | succ n ih =>
      obtain ⟨S, W, a, f, hs⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨i, fresh, r, pos, dist, unit, perp, dim, G, many, good⟩ :=
        exists_simultaneous_forced_step hd w v hw hmass hv hsum htotal hε E hE hL havg W S
          f.dimension.le (by rw [hs]; exact hn)
      exact ⟨_, _, _, f.step fresh r pos G many ⟨dist, unit, perp, dim, good⟩,
        by rw [card_insert_of_notMem fresh, hs]⟩
  obtain ⟨S, W, a, f, hs⟩ := build q le_rfl
  refine ⟨S, W, a, f, hs, f.dimension.trans hs, ?_⟩
  change 2048 * q ≤ d → q * d ≤ _
  rw [← hs]
  exact f.incidences S

end PachSelection
