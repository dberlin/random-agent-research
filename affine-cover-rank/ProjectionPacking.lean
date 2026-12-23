import Walsh

namespace AffineCoverRank.Flats
open Finset

variable {n : ℕ}

private noncomputable def projBits (S : Finset (Cube n)) (I : Finset (Fin n)) : ℝ :=
  Real.logb 2 ((S.image fun x => fun j : I => x j.val).card : ℝ)

private lemma projBits_le_card {S : Finset (Cube n)} (hS : S.Nonempty) (I : Finset (Fin n)) :
    projBits S I ≤ I.card := by
  have hcard := card_le_univ (S.image fun x => fun j : I => x j.val)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  have hp := card_pos.mpr (hS.image fun x => fun j : I => x j.val)
  have htwo : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  calc
    projBits S I ≤ Real.logb 2 ((2 : ℝ) ^ I.card) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hcard)
    _ = I.card := by rw [Real.logb_pow, htwo, mul_one]

/-- The two restrictions determine the restriction to the union. -/
private lemma projBits_union {S : Finset (Cube n)} (hS : S.Nonempty) (I J : Finset (Fin n)) :
    projBits S (I ∪ J) ≤ projBits S I + projBits S J := by
  let P (K : Finset (Fin n)) := S.image fun x => fun j : K => x j.val
  let splitProj (x : ↥(I ∪ J) → ZMod 2) :=
    (fun j : I => x ⟨j.val, mem_union_left J j.property⟩,
     fun j : J => x ⟨j.val, mem_union_right I j.property⟩)
  have hcard : (P (I ∪ J)).card ≤ ((P I) ×ˢ (P J)).card := by
    apply card_le_card_of_injOn splitProj
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hy, mem_image_of_mem _ hy⟩
    · intro x _ y _ e
      funext j
      rcases mem_union.mp j.property with hi | hj
      · exact congrFun (congrArg Prod.fst e) ⟨j.val, hi⟩
      · exact congrFun (congrArg Prod.snd e) ⟨j.val, hj⟩
  rw [card_product] at hcard
  have hp (K : Finset (Fin n)) : 0 < ((P K).card : ℝ) := by
    exact_mod_cast card_pos.mpr (hS.image fun x => fun j : K => x j.val)
  change Real.logb 2 ((P (I ∪ J)).card : ℝ) ≤
    Real.logb 2 ((P I).card : ℝ) + Real.logb 2 ((P J).card : ℝ)
  rw [← Real.logb_mul (hp I).ne' (hp J).ne']
  exact Real.logb_le_logb_of_le (by norm_num) (hp _) (by exact_mod_cast hcard)

/-- A singleton costs at most one bit even when its load exceeds the charge threshold.
Otherwise accumulate coordinates until the load first reaches `δ / 4`. -/
private lemma extract_projection {S : Finset (Cube n)} (hS : S.Nonempty)
    (c : Fin n → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R)
    (charge : ∀ I : Finset (Fin n), (∑ j ∈ I, c j) ≤ δ / 2 → projBits S I ≤ R)
    (T : Finset (Fin n)) (hT : δ / 4 ≤ ∑ j ∈ T, c j) :
    ∃ I ⊆ T, δ / 4 ≤ ∑ j ∈ I, c j ∧ projBits S I ≤ R := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty] at hT; linarith
  | @insert i T hi ih =>
    by_cases h : δ / 4 ≤ c i
    · refine ⟨{i}, singleton_subset_iff.mpr (mem_insert_self _ _), by simpa using h,
        (projBits_le_card hS _).trans ?_⟩
      simpa using hR
    by_cases ht : δ / 4 ≤ ∑ j ∈ T, c j
    · obtain ⟨I, hI, hload, hbits⟩ := ih ht
      exact ⟨I, hI.trans (subset_insert _ _), hload, hbits⟩
    refine ⟨insert i T, Subset.rfl, hT, charge _ ?_⟩
    rw [sum_insert hi]
    linarith

private lemma pack_projections {S : Finset (Cube n)} (hS : S.Nonempty)
    (c : Fin n → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (hc : ∀ i, 0 ≤ c i)
    (charge : ∀ I : Finset (Fin n), (∑ j ∈ I, c j) ≤ δ / 2 → projBits S I ≤ R)
    (T : Finset (Fin n)) :
    projBits S T ≤ R * (1 + 4 * (∑ j ∈ T, c j) / δ) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : (∑ j ∈ T, c j) ≤ δ / 2
    · have hsum := sum_nonneg (s := T) (fun i _ => hc i)
      refine (charge _ ht).trans ?_
      rw [mul_add, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨I, hI, hload, hbits⟩ := extract_projection hS c hδ hR charge T (by linarith)
    have hne : I.Nonempty := by
      by_contra! hempty
      rw [hempty, sum_empty] at hload
      linarith
    have hgap : 1 + 4 * (∑ j ∈ T \ I, c j) / δ ≤ 4 * (∑ j ∈ T, c j) / δ := by
      rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hδ, ← sum_sdiff hI]
      linarith
    calc
      projBits S T ≤ projBits S (T \ I) + projBits S I := by
        simpa only [sdiff_union_of_subset hI] using projBits_union hS (T \ I) I
      _ ≤ R * (1 + 4 * (∑ j ∈ T \ I, c j) / δ) + R :=
        add_le_add (ih _ (sdiff_ssubset hI hne)) hbits
      _ = R * (1 + (1 + 4 * (∑ j ∈ T \ I, c j) / δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hgap]) hR0

/-- Projection packing for Theorem 3. -/

lemma projection_packing {n : ℕ} (S : Finset (Cube n)) (c : Fin n → ℝ) {δ D s R L : ℝ}
    (hδ : 0 < δ) (hR : 1 ≤ R) (hc : ∀ i, 0 ≤ c i)
    (light : ∑ j ∈ univ.filter (fun j => c j ≤ D / s), c j ≤ L)
    (heavy : ((univ.filter (fun j => D / s < c j)).card : ℝ) ≤ s / D * (2 * L + 8))
    (hS : S.Nonempty)
    (charge : ∀ I : Finset (Fin n), (∑ j ∈ I, c j) ≤ δ / 2 →
      Real.logb 2 ((S.image fun x => fun j : I => x j.val).card : ℝ) ≤ R) :
    Real.logb 2 (S.card : ℝ) ≤ s / D * (2 * L + 8) + 2 * L / δ + R * (1 + 4 * L / δ) := by
  let H := univ.filter (fun j => D / s < c j)
  let T := univ.filter (fun j => c j ≤ D / s)
  have hcover : H ∪ T = univ := by
    ext j
    simp [H, T, lt_or_ge]
  have hfull : (S.image fun x => fun j : ↥(univ : Finset (Fin n)) => x j.val).card = S.card := by
    apply card_image_iff.mpr
    intro x _ y _ e
    funext j
    exact congrFun e ⟨j, mem_univ j⟩
  have hL : 0 ≤ L := (sum_nonneg (fun i _ => hc i)).trans light
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  calc
    Real.logb 2 (S.card : ℝ) = projBits S (H ∪ T) := by rw [hcover, projBits, hfull]
    _ ≤ projBits S H + projBits S T := projBits_union hS H T
    _ ≤ s / D * (2 * L + 8) + R * (1 + 4 * (∑ j ∈ T, c j) / δ) :=
      add_le_add ((projBits_le_card hS H).trans heavy) (pack_projections hS c hδ hR hc charge T)
    _ ≤ _ := add_le_add (le_add_of_nonneg_right (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left light (by norm_num)) hδ.le)) hR0)

end AffineCoverRank.Flats
