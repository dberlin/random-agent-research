import EntGenDeficit

/-!
# Counting for Step 2 of the proof of Theorem 8 (bad sums)

* `owner`, `owner_mem`: the owner of a row is the first piece containing it.
* `discarded_rows`: the rows whose owner is a discarded piece (`2^{dim H_i} < δ 2^n/(8s)`) number
  fewer than `δ 2^n / 8`.
* `inv_cells_le`, `low_columns`: there are at most `2^{dim W}` column fibers, so the columns in
  fibers of relative density below `c` number fewer than `c 2^n`.
* `pair_count`: `∑_z |{x ∈ X : x + z ∈ Y, P x (x + z)}| = ∑_{x ∈ X} |{y ∈ Y : P x y}|`
  (every pair represents exactly one sum).
-/

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section

variable {n s : ℕ}

/-- The owner of `x`: the first piece containing it (`⟨0, hs⟩` if there is none). -/
def owner (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s) (x : Cube n) : Fin s := by
  classical
  exact if h : (univ.filter fun i => x + a i ∈ D i).Nonempty then
    (univ.filter fun i => x + a i ∈ D i).min' h else ⟨0, hs⟩

lemma owner_mem (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s) {x : Cube n}
    (hx : ∃ i, x + a i ∈ D i) : x + a (owner D a hs x) ∈ D (owner D a hs x) := by
  classical
  have hne : (univ.filter fun i => x + a i ∈ D i).Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have e : owner D a hs x = (univ.filter fun i => x + a i ∈ D i).min' hne := by
    unfold owner
    rw [dite_eq_left hne]
  rw [e]
  exact (mem_filter.mp (min'_mem _ hne)).2

/-- **Discarded owners.** -/
lemma discarded_rows (X : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n)
    (o : Cube n → Fin s) (ho : ∀ x ∈ X, x + a (o x) ∈ D (o x)) {δ : ℝ} (hδ : 0 < δ) :
    ((X.filter fun x => (2 : ℝ) ^ dim (D (o x)) < δ * 2 ^ n / (8 * s)).card : ℝ) <
      δ * 2 ^ n / 8 := by
  classical
  set R := X.filter fun x => (2 : ℝ) ^ dim (D (o x)) < δ * 2 ^ n / (8 * s)
  rcases R.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0]; simp; positivity
  set Dis := univ.filter fun i : Fin s => (2 : ℝ) ^ dim (D i) < δ * 2 ^ n / (8 * s)
  have hsub : R ⊆ Dis.biUnion fun i => cell univ (D i) (a i) := by
    intro x hx
    obtain ⟨hxX, hxd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨o x, mem_filter.mpr ⟨mem_univ _, hxd⟩,
      mem_cell.mpr ⟨mem_univ _, ho x hxX⟩⟩
  have hne : Dis.Nonempty := ⟨o x0, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx0).2⟩⟩
  have h1 : (R.card : ℝ) ≤ ∑ i ∈ Dis, (2 : ℝ) ^ dim (D i) := by
    have := (card_le_card hsub).trans card_biUnion_le
    calc (R.card : ℝ) ≤ ((∑ i ∈ Dis, (cell univ (D i) (a i)).card : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = ∑ i ∈ Dis, (2 : ℝ) ^ dim (D i) := by
          push_cast
          exact sum_congr rfl fun i _ => by rw [cell_all]; push_cast; rfl
  have h2 : ∑ i ∈ Dis, (2 : ℝ) ^ dim (D i) < ∑ _i ∈ Dis, δ * 2 ^ n / (8 * s) :=
    sum_lt_sum_of_nonempty hne fun i hi => (mem_filter.mp hi).2
  have hs0 : (0 : ℝ) < s := by
    have : 0 < s := Fin.pos (o x0)
    exact_mod_cast this
  have h3 : ∑ _i ∈ Dis, δ * 2 ^ n / (8 * s) ≤ δ * 2 ^ n / 8 := by
    rw [sum_const, nsmul_eq_mul]
    have hc : (Dis.card : ℝ) ≤ s := by
      have := card_le_univ Dis
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [show δ * 2 ^ n / 8 = s * (δ * 2 ^ n / (8 * s)) by field_simp]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

/-- There are at most `2^n / 2^{dim U}` cells: `2^{dim U} ∑_{y ∈ Y} 1/|cell y| ≤ 2^n`. -/
lemma inv_cells_le (Y : Finset (Cube n)) (U : Space n) :
    (2 : ℝ) ^ dim U * ∑ y ∈ Y, 1 / ((cell Y U y).card : ℝ) ≤ 2 ^ n := by
  have e1 : (2 : ℝ) ^ dim U * ∑ y ∈ Y, 1 / ((cell Y U y).card : ℝ) =
      ∑ y ∈ Y, ∑ x ∈ cell univ U y, 1 / ((cell Y U x).card : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have h : ∀ x ∈ cell univ U y, 1 / ((cell Y U x).card : ℝ) = 1 / (cell Y U y).card :=
      fun x hx => by rw [cell_eq Y (mem_cell.mp hx).2]
    rw [sum_congr rfl h, sum_const, cell_all, nsmul_eq_mul]
    push_cast; ring
  rw [e1, sum_comm' (t' := univ) (s' := fun x => cell Y U x)]
  · calc ∑ x, ∑ _y ∈ cell Y U x, 1 / ((cell Y U x).card : ℝ)
        ≤ ∑ _x : Cube n, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          rw [sum_const, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (cell Y U x).card with h0 | hpos
          · rw [h0]; simp
          · rw [mul_one_div, div_self (by exact_mod_cast hpos.ne')]
      _ = 2 ^ n := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_cube]
  · intro y x
    simp only [mem_cell, mem_univ, true_and]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨⟨hy, by rwa [add_comm]⟩, trivial⟩
    · rintro ⟨⟨hy, h⟩, _⟩; exact ⟨hy, by rwa [add_comm]⟩

/-- **Columns in sparse fibers.** -/
lemma low_columns (Y : Finset (Cube n)) (U : Space n) {c : ℝ} (hc : 0 < c) :
    ((Y.filter fun y => ((cell Y U y).card : ℝ) < c * 2 ^ dim U).card : ℝ) < c * 2 ^ n := by
  set Lo := Y.filter fun y => ((cell Y U y).card : ℝ) < c * 2 ^ dim U
  rcases Lo.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp; positivity
  have h1 : (Lo.card : ℝ) < ∑ y ∈ Lo, c * 2 ^ dim U * (1 / ((cell Y U y).card : ℝ)) := by
    have : (Lo.card : ℝ) = ∑ _y ∈ Lo, (1 : ℝ) := by simp
    rw [this]
    refine sum_lt_sum_of_nonempty hne fun y hy => ?_
    obtain ⟨hyY, hlt⟩ := mem_filter.mp hy
    have hp := cell_pos U hyY
    rw [mul_one_div, lt_div_iff₀ hp, one_mul]
    exact hlt
  have h2 : ∑ y ∈ Lo, c * 2 ^ dim U * (1 / ((cell Y U y).card : ℝ)) ≤
      c * (2 ^ dim U * ∑ y ∈ Y, 1 / ((cell Y U y).card : ℝ)) := by
    rw [← mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => by positivity)
  have h3 := mul_le_mul_of_nonneg_left (inv_cells_le Y U) hc.le
  linarith

/-- **Pairs and sums.** -/
lemma pair_count (X Y : Finset (Cube n)) (P : Cube n → Cube n → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ z, ((X.filter fun x => x + z ∈ Y ∧ P x (x + z)).card : ℝ) =
      ∑ x ∈ X, ((Y.filter fun y => P x y).card : ℝ) := by
  simp_rw [card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have t := sum_translate (fun y => if y ∈ Y ∧ P x y then (1 : ℝ) else 0) x
  rw [t, ← sum_filter, ← sum_filter]
  congr 1
  ext y
  simp

end
end AffineCoverRank.Flats
