import CutState

/-! Representation gap under all cuts, from actual row owners. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n s : ℕ}

/-- No disjointness assumption is needed for the coverage lower bound.
Choosing disjoint owners is useful only for the upper bound on total weight. -/
theorem CutState.gap {Y E : Finset (Cube n)} {K : Fin s → Space n} {a : Fin s → Cube n}
    {α budget τ : ℝ} {W : Space n} {z : Cube n} {I : Finset (Fin s)}
    (state : CutState Y K a α budget W z I E) (hα : 0 ≤ α) (hb : 0 ≤ budget) (ht : τ ≤ budget)
    (X : Finset (Cube n)) (owner : Fin s → Finset (Cube n))
    (cover : ∀ x ∈ X, ∃ i, x ∈ owner i) (pieces : ∀ i x, x ∈ owner i → x+a i ∈ perp (K i))
    (y : Cube n) (hy : y+z ∈ perp W) :
    ((X.filter fun x => x+y ∈ Y).card : ℝ) ≤ α * 2^n + s * budget +
      ∑ i ∈ I, (owner i).card * accepts Y (K i) τ (y+a i) := by
  classical
  let S := X.filter fun x => x+y ∈ Y
  let lost := S.filter fun x => x+y ∈ E
  let T (i : Fin s) := (owner i).filter fun x => x+y ∈ Y \ E
  have bound : (lost.card : ℝ) ≤ α * 2^n := by
    have h : lost.card ≤ (Y ∩ E).card := by
      apply card_le_card_of_injOn (fun x => x+y)
      · intro x hx
        obtain ⟨hs,he⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨(mem_filter.mp hs).2,he⟩
      · exact fun x _ x' _ eq => add_right_cancel eq
    have c : (E.card : ℝ) ≤ 2^n := by
      have ce := card_le_univ E
      rw [show Fintype.card (Cube n) = 2^n by simp [ZMod.card]] at ce
      exact_mod_cast ce
    exact ((Nat.cast_le.mpr h).trans state.excluded).trans (mul_le_mul_of_nonneg_left c hα)
  have sub : S ⊆ lost ∪ univ.biUnion T := by
    intro x hx
    obtain ⟨hX,hY⟩ := mem_filter.mp hx
    by_cases he : x+y ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨i,hi⟩ := cover x hX
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨hY,he⟩⟩⟩)
  have cost (i : Fin s) : ((T i).card : ℝ) ≤ budget +
      if i ∈ I then (owner i).card * accepts Y (K i) τ (y+a i) else 0 := by
    have fit : (T i).card ≤ (cell (Y \ E) (perp (K i)) (y+a i)).card := by
      apply card_le_card_of_injOn (fun x => x+y)
      · intro x hx
        obtain ⟨ho,hh⟩ := mem_filter.mp hx
        refine mem_cell.mpr ⟨hh,?_⟩
        rw [← add_assoc,add_assoc x y y,add_self_cube,add_zero]
        exact pieces _ _ ho
      · exact fun x _ x' _ eq => add_right_cancel eq
    by_cases hi : i ∈ I
    · rw [if_pos hi,accepts]
      split
      · rw [mul_one]
        exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (le_add_of_nonneg_left hb)
      · next h =>
        rw [mul_zero,add_zero]
        have incl : cell (Y \ E) (perp (K i)) (y+a i) ⊆ cell Y (perp (K i)) (y+a i) :=
          fun _ hx => mem_cell.mpr ⟨(mem_sdiff.mp (mem_cell.mp hx).1).1,(mem_cell.mp hx).2⟩
        exact (Nat.cast_le.mpr (fit.trans (card_le_card incl))).trans ((lt_of_not_ge h).le.trans ht)
    · rw [if_neg hi,add_zero]
      exact (Nat.cast_le.mpr fit).trans (state.small i hi y hy)
  have counts := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := univ) (t := T)) _))
  have basic : (S.card : ℝ) ≤ lost.card + ∑ i, ((T i).card : ℝ) := by exact_mod_cast counts
  refine basic.trans ((add_le_add bound (sum_le_sum fun i _ => cost i)).trans_eq ?_)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_assoc]

/-- Lemma 14 at the paper's cut and acceptance thresholds. It suffices to
reserve one eighth each for the sparse columns and all low-count pieces. -/
theorem CutState.gap_floor {Y E : Finset (Cube n)} {K : Fin s → Space n} {a : Fin s → Cube n}
    {δ : ℝ} {W : Space n} {z : Cube n} {I : Finset (Fin s)}
    (state : CutState Y K a (δ/8) (δ * 2^n / (8*s)) W z I E)
    (hs : 1 ≤ s) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (X : Finset (Cube n)) (owner : Fin s → Finset (Cube n))
    (cover : ∀ x ∈ X, ∃ i, x ∈ owner i) (pieces : ∀ i x, x ∈ owner i → x+a i ∈ perp (K i))
    (floor : ∀ y, δ * 2 ^ n ≤ ((X.filter fun x => x + y ∈ Y).card : ℝ))
    (y : Cube n) (hy : y+z ∈ perp W) :
    δ/2 * 2^n ≤ ∑ i ∈ I, (owner i).card * accepts Y (K i) (δ^2 * 2^n / (128*s)) (y+a i) := by
  have pos : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have threshold : δ^2 * 2^n / (128*s) ≤ δ * 2^n / (8*s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show δ^2 ≤ 16*δ by nlinarith)
      (by positivity : 0 ≤ (2:ℝ)^n * s)]
  have g := state.gap (by positivity) (by positivity) threshold X owner cover pieces y hy
  rw [show (s:ℝ) * (δ * 2^n / (8*s)) = δ * 2^n / 8 by field_simp] at g
  linarith only [g,floor y,show 0 ≤ δ * 2^n by positivity]

end
end AffineCoverRank.Flats
