import ProjectionCharge

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ}

private def keep (I : Finset (Fin n)) : Cube n →ₗ[ZMod 2] Cube n where
  toFun x j := if j ∈ I then x j else 0
  map_add' x y := by ext j; by_cases h : j ∈ I <;> simp [h]
  map_smul' a x := by ext j; by_cases h : j ∈ I <;> simp [h]

private lemma keep_tr (I : Finset (Fin n)) (x : Cube n) (j : Fin n) :
    tr (keep I) x j = if j ∈ I then x j else 0 := by
  change (∑ i, x i * (if i ∈ I then (Pi.single j 1 : Cube n) i else 0)) = _
  rw [sum_eq_single j]
  · by_cases hj : j ∈ I <;> simp [hj]
  · intro i _ hij
    simp [hij]
  · simp

private lemma keep_count (S : Finset (Cube n)) (I : Finset (Fin n)) :
    (S.image fun x => fun j : I => x j.val).card ≤ (S.image (tr (keep I))).card := by
  let proj := fun (x : Cube n) (j : I) => x j.val
  refine le_trans (card_le_card (t := (S.image (tr (keep I))).image proj) ?_) card_image_le
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,funext fun j => ?_⟩
  exact (keep_tr _ _ _).trans (ite_eq_left j.property)

/-- A coordinate's load is the mass of owners whose pieces fix it. -/
def literalLoad (J : Fin s → Finset (Fin n)) (a : Fin s → ℝ) (j : Fin n) : ℝ :=
  ∑ i ∈ univ.filter (fun i => j ∈ J i), a i

/-- Removing every owner touching `I` preserves half the floor. Their surviving
rows admit all the shifts needed for the projection charge. -/
theorem literal_charge (f : Cube n → ℝ) (hS : (wsupp f).Nonempty) (X Y : Finset (Cube n))
    (J : Fin s → Finset (Fin n)) (b : Fin s → Cube n) (O : Fin s → Finset (Cube n))
    (covers : ∀ x ∈ X, ∃ i, x ∈ O i)
    (owns : ∀ i, ∀ x ∈ O i, ∀ j ∈ J i, x j = b i j)
    (whole : ∀ i (x : Cube n), (∀ j ∈ J i, x j = b i j) → x ∈ X)
    {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (I : Finset (Fin n))
    (small : (∑ j ∈ I, literalLoad J (fun i => (O i).card / (2:ℝ)^n) j) ≤ δ / 2) :
    logb 2 (((wsupp f).image fun x => fun j : I => x j.val).card : ℝ) ≤
      logb 2 (2 * (tbl f X Y).rank / δ) := by
  classical
  let hit := fun j => univ.filter fun i => j ∈ J i
  let lost := I.biUnion fun j => (hit j).biUnion O
  let U := X \ lost
  have price : (lost.card : ℝ) ≤ δ / 2 * 2^n := by
    have cost : lost.card ≤ ∑ j ∈ I, ∑ i ∈ hit j, (O i).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    apply (Nat.cast_le.mpr cost : (lost.card : ℝ) ≤ _).trans
    push_cast
    rw [← div_le_iff₀ (by positivity), sum_div]
    simp_rw [sum_div]
    exact small
  have residual (z) : δ / 2 * 2^n ≤ ((U.filter fun x => x+z ∈ Y).card : ℝ) := by
    have sub : X.filter (fun x => x+z ∈ Y) ⊆ (U.filter fun x => x+z ∈ Y) ∪ lost := by
      intro x hx
      by_cases hl : x ∈ lost
      · exact mem_union_right _ hl
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hl⟩,hy⟩)
    have h := (floor z).trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _)))
    rw [Nat.cast_add] at h
    linarith only [price,h]
  have stable : ∀ x ∈ U, ∀ t, x + keep I t ∈ X := by
    intro x hx t
    obtain ⟨hx,hl⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi⟩ := covers x hx
    apply whole i
    intro j hj
    have outside : j ∉ I := fun hj' => hl (mem_biUnion.mpr ⟨j,hj',mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,hi⟩⟩)
    simp [keep, outside, owns i x hi j hj]
  have rank := projection_charge f (keep I) X U Y (by positivity) residual stable
  apply logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr (hS.image _)))
  refine (Nat.cast_le.mpr (keep_count (wsupp f) I)).trans ?_
  rw [le_div_iff₀ hδ]
  linarith only [rank]

end
end AffineCoverRank.Flats
