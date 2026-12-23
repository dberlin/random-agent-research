import Covers
import Walsh

namespace AffineCoverRank.Flats

open Finset

/-- The number of completions of a consistent partial assignment on the binary cube. -/
theorem literal_count {n : ℕ} (J : Finset (Fin n)) (b : Cube n) :
    (univ.filter fun x : Cube n => ∀ j ∈ J, x j = b j).card * 2 ^ J.card = 2 ^ n := by
  have h : (univ.filter fun x : Cube n => ∀ j ∈ J, x j = b j).card =
      (univ : Finset (↥(Jᶜ) → ZMod 2)).card := by
    refine card_bij (fun x _ j => x j.val) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      funext j
      by_cases hj : j ∈ J
      · exact ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm
      · exact congrFun hxy ⟨j, mem_compl.mpr hj⟩
    · intro y _
      refine ⟨fun j => if hj : j ∈ J then b j else y ⟨j, mem_compl.mpr hj⟩, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, fun _ hj => dite_eq_left hj⟩
      · funext j
        exact dite_eq_right (mem_compl.mp j.property)
  rw [h, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, ← pow_add,
    card_compl_add_card, Fintype.card_fin]

variable {n s : ℕ}

/-- Select a minimum-denominator owner and discard all owners sharing any of its
light coordinates. Even this stronger exclusion costs at most one unit of weight. -/
private theorem compatible_selection (J : Fin s → Finset (Fin n)) (L : Finset (Fin n))
    (b : Fin s → Cube n) (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t)
    (load : ∀ j ∈ L, ∑ i ∈ univ.filter (fun i => j ∈ J i), a i ≤ t)
    (S : Finset (Fin s)) (pos : ∀ i ∈ S, 0 < a i) :
    ∃ T ⊆ S, ∃ y : Cube n, (∀ i ∈ T, ∀ j ∈ J i ∩ L, y j = b i j) ∧
      ∑ i ∈ S, a i / (a i + (J i ∩ L).card * t) ≤ (T.card : ℝ) := by
  let d (i : Fin s) := a i + (J i ∩ L).card * t
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Subset.rfl, 0, by simp⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image S d hS
    let N := S.filter fun k => k = i ∨ ∃ j ∈ J i ∩ L, j ∈ J k
    have hiN : i ∈ N := mem_filter.mpr ⟨hi, Or.inl rfl⟩
    have hNS : N ⊆ S := filter_subset _ _
    have pay : ∑ k ∈ N, a k ≤ d i := by
      calc
        _ ≤ ∑ k ∈ N, ((if k = i then a i else 0) +
              ∑ j ∈ J i ∩ L, if j ∈ J k then a k else 0) := by
          refine sum_le_sum fun k hk => ?_
          rcases (mem_filter.mp hk).2 with rfl | ⟨j, hj, hjk⟩
          · rw [ite_eq_left rfl]
            exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ite_nonneg (ha _) le_rfl)
          · apply le_add_of_nonneg_of_le (ite_nonneg (ha _) le_rfl)
            exact (ite_eq_left hjk).symm.le.trans
              (single_le_sum (f := fun j => if j ∈ J k then a k else 0)
                (fun _ _ => ite_nonneg (ha _) le_rfl) hj)
        _ ≤ a i + ∑ _j ∈ J i ∩ L, t := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left hiN, sum_comm]
          refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
          rw [← sum_filter]
          apply le_trans _ (load j (mem_inter.mp hj).2)
          exact sum_le_sum_of_subset_of_nonneg
            (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩) (fun k _ _ => ha k)
        _ = d i := by rw [sum_const, nsmul_eq_mul]
    have hd : 0 < d i := add_pos_of_pos_of_nonneg (pos i hi) (by positivity)
    have cost : ∑ k ∈ N, a k / d k ≤ 1 := by
      calc
        _ ≤ ∑ k ∈ N, a k / d i :=
          sum_le_sum fun k hk => div_le_div_of_nonneg_left (ha k) hd (hmin k (hNS hk))
        _ ≤ 1 := by rw [← sum_div]; exact (div_le_one hd).mpr pay
    obtain ⟨T, hT, y, hy, hcard⟩ := ih (S \ N) (sdiff_ssubset hNS ⟨i, hiN⟩)
      (fun k hk => pos k (mem_sdiff.mp hk).1)
    have hsub : T ⊆ S := hT.trans sdiff_subset
    have hin : i ∉ T := fun h => (mem_sdiff.mp (hT h)).2 hiN
    refine ⟨insert i T, insert_subset hi hsub, fun j => if j ∈ J i ∩ L then b i j else y j,
      ?_, ?_⟩
    · intro k hk j hj
      rcases mem_insert.mp hk with rfl | hk
      · exact ite_eq_left hj
      · have hn : j ∉ J i ∩ L := fun h => (mem_sdiff.mp (hT hk)).2
          (mem_filter.mpr ⟨hsub hk, Or.inr ⟨j, h, (mem_inter.mp hj).1⟩⟩)
        exact (ite_eq_right hn).trans (hy k hk j hj)
    · rw [← sum_sdiff hNS, card_insert_of_notMem hin, Nat.cast_add, Nat.cast_one]
      exact add_le_add hcard cost

/-- Average the compatible selections over the non-light coordinates. We use
full cube points, since the unused light coordinates give a common multiplicity. -/
private theorem survivor_bound (J : Fin s → Finset (Fin n)) (L : Finset (Fin n))
    (b : Fin s → Cube n) (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i)
    {t B : ℝ} (ht : 0 ≤ t)
    (load : ∀ j ∈ L, ∑ i ∈ univ.filter (fun i => j ∈ J i), a i ≤ t)
    (I : Finset (Fin s)) (pos : ∀ i ∈ I, 0 < a i)
    (mass : ∀ i, a i * 2 ^ (J i).card ≤ 1)
    (overlap : ∀ x : Cube n, ((univ.filter fun i => ∀ j ∈ J i, x j = b i j).card : ℝ) ≤ B) :
    ∑ i ∈ I, a i ^ 2 * 2 ^ (J i ∩ L).card / (a i + (J i ∩ L).card * t) ≤ B := by
  let V (i : Fin s) := univ.filter fun x : Cube n => ∀ j ∈ J i \ L, x j = b i j
  let w (i : Fin s) := a i / (a i + (J i ∩ L).card * t)
  have pointwise (x : Cube n) : ∑ i ∈ I.filter (fun i => x ∈ V i), w i ≤ B := by
    obtain ⟨T, hT, y, hy, hsize⟩ := compatible_selection J L b a ha ht load
      (I.filter fun i => x ∈ V i) (fun i hi => pos i (mem_filter.mp hi).1)
    let z : Cube n := fun j => if j ∈ L then y j else x j
    have hsub : T ⊆ univ.filter (fun i => ∀ j ∈ J i, z j = b i j) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
      by_cases hjL : j ∈ L
      · exact (ite_eq_left hjL).trans (hy i hi j (mem_inter.mpr ⟨hj, hjL⟩))
      · have hx := (mem_filter.mp (mem_filter.mp (hT hi)).2).2
        exact (ite_eq_right hjL).trans (hx j (mem_sdiff.mpr ⟨hj, hjL⟩))
    exact hsize.trans ((Nat.cast_le.mpr (card_le_card hsub)).trans (overlap z))
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ n by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ I, ((V i).card : ℝ) * w i := by
      refine sum_le_sum fun i hi => ?_
      have pow : ((V i).card : ℝ) * 2 ^ (J i \ L).card = 2 ^ n := by
        exact_mod_cast literal_count (J i \ L) (b i)
      have hw : 0 ≤ w i := by unfold w; have := pos i hi; positivity
      calc
        _ = (a i * 2 ^ (J i).card) * (((V i).card : ℝ) * w i) := by
          rw [← pow, ← card_sdiff_add_card_inter (J i) L, pow_add]
          unfold w
          ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (mass i)
    _ = ∑ x : Cube n, ∑ i ∈ I.filter (fun i => x ∈ V i), w i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have he : univ.filter (fun x => x ∈ V i) = V i := by ext; simp
      rw [← sum_filter, he, sum_const, nsmul_eq_mul]
    _ ≤ ∑ _x : Cube n, B := sum_le_sum fun x _ => pointwise x
    _ = B * 2 ^ n := by rw [sum_const, nsmul_eq_mul, card_univ, card_cube, mul_comm]

/-- **Light coordinates (Lemma 12).** -/
theorem light_load (J : Fin s → Finset (Fin n)) (b : Fin s → Cube n) (a : Fin s → ℝ)
    {D B : ℝ} (hs : 1 ≤ s) (hD : 1 ≤ D) (hB : 1 ≤ B) (ha : ∀ i, 0 ≤ a i)
    (ha1 : ∑ i, a i ≤ 1) (mass : ∀ i, a i * 2 ^ (J i).card ≤ 1)
    (overlap : ∀ x : Cube n, ((univ.filter fun i => ∀ j ∈ J i, x j = b i j).card : ℝ) ≤ B) :
    ∑ j ∈ univ.filter (fun j => (∑ i ∈ univ.filter (fun i => j ∈ J i), a i) ≤ D / s),
      (∑ i ∈ univ.filter (fun i => j ∈ J i), a i) ≤ (⌈2 * Real.logb 2 (3 * B * D)⌉₊ : ℝ) + 6 := by
  let L := univ.filter (fun j => (∑ i ∈ univ.filter (fun i => j ∈ J i), a i) ≤ D / s)
  let m (i : Fin s) := (J i ∩ L).card
  let I := univ.filter fun i => 0 < a i
  have pos : ∀ i ∈ I, 0 < a i := fun _ hi => (mem_filter.mp hi).2
  have hI : ∑ i ∈ I, a i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => ha i)).trans ha1
  have hsI : (I.card : ℝ) ≤ s := by
    exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin s)
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  have hsum : (∑ j ∈ L, ∑ i ∈ univ.filter (fun i => j ∈ J i), a i) =
      ∑ i ∈ I, a i * m i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    have hdrop : ∑ i ∈ I, a i * m i = ∑ i, a i * m i := by
      refine sum_filter_of_ne (fun i _ hi => (ha i).lt_of_ne (fun h => ?_))
      exact hi (by rw [← h, zero_mul])
    rw [hdrop]
    refine sum_congr rfl fun i _ => ?_
    have he : L.filter (fun j => j ∈ J i) = J i ∩ L := by ext; simp [and_comm]
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  apply tail_sum I a m pos hI hsI hs0 hD hB
  simp_rw [mul_div_assoc _ D (s : ℝ)]
  exact survivor_bound J L b a ha (show 0 ≤ D / s by positivity)
    (fun _ hj => (mem_filter.mp hj).2) I pos mass overlap

end AffineCoverRank.Flats
