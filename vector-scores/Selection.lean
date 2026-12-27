module

public import Mathlib

@[expose] public section

namespace VectorScores

open Finset

/-! ### Elementary counting helpers -/

private lemma sum_card_filter_comm {ι κ : Type} (s : Finset ι) (t : Finset κ) (r : ι → κ → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a)).card = ∑ b ∈ t, (s.filter (fun a => r a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma card_pairs_eq {α : Type} (adj : α → α → Prop) [DecidableRel adj] (W : Finset α) :
    ((W ×ˢ W).filter fun p => adj p.1 p.2).card = ∑ v ∈ W, (W.filter (adj v)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_product]

private lemma card_filter_mem_le {α β : Type} [DecidableEq α] [DecidableEq β] (grp : α → β)
    (U : Finset α) (F : Finset β) (B : ℕ)
    (hB : ∀ g, (U.filter fun v => grp v = g).card ≤ B) :
    (U.filter fun v => grp v ∈ F).card ≤ F.card * B := by
  have hsub : (U.filter fun v => grp v ∈ F) ⊆ F.biUnion (fun g => U.filter fun v => grp v = g) := by
    intro v hv
    simp only [mem_filter, mem_biUnion] at hv ⊢
    exact ⟨grp v, hv.2, hv.1, rfl⟩
  calc (U.filter fun v => grp v ∈ F).card
      ≤ (F.biUnion (fun g => U.filter fun v => grp v = g)).card := card_le_card hsub
    _ ≤ ∑ g ∈ F, (U.filter fun v => grp v = g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ F, B := sum_le_sum fun g _ => hB g
    _ = F.card * B := by simp

/-- Greedy choice of `j` elements in distinct groups, avoiding the groups in `F`. -/
private lemma greedy {α β : Type} [DecidableEq α] [DecidableEq β] (grp : α → β) (B : ℕ)
    (hBpos : 0 < B) (U : Finset α)
    (hB : ∀ g, (U.filter fun v => grp v = g).card ≤ B) :
    ∀ (j : ℕ) (F : Finset β), (j + F.card) * B ≤ U.card →
      ∃ S ⊆ U, S.card = j ∧ Set.InjOn grp S ∧ ∀ v ∈ S, grp v ∉ F := by
  intro j
  induction j with
  | zero => intro F _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    intro F hF
    have h1 : (U.filter fun v => grp v ∈ F).card < U.card := by
      have h2 := card_filter_mem_le grp U F B hB
      have h3 : (j + 1 + F.card) * B = j * B + B + F.card * B := by ring
      have h4 := Nat.zero_le (j * B)
      omega
    obtain ⟨v, hvU, hvF⟩ : ∃ v ∈ U, grp v ∉ F := by
      by_contra hcon
      push Not at hcon
      have h5 : U.filter (fun v => grp v ∈ F) = U := filter_true_of_mem hcon
      rw [h5] at h1
      exact lt_irrefl _ h1
    obtain ⟨S, hSU, hSc, hSinj, hSF⟩ := ih (insert (grp v) F) (by
      have h6 := card_insert_le (grp v) F
      have h7 : (j + (insert (grp v) F).card) * B ≤ (j + 1 + F.card) * B :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans h7 hF)
    have hvS : v ∉ S := fun h => hSF v h (mem_insert_self _ _)
    refine ⟨insert v S, insert_subset hvU hSU, by rw [card_insert_of_notMem hvS, hSc], ?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hvS)]
      refine ⟨hSinj, ?_⟩
      rintro ⟨u, hu, huv⟩
      exact hSF u hu (by rw [huv]; exact mem_insert_self _ _)
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hvF
      · exact fun h => hSF u hu (mem_insert_of_mem h)

private lemma exists_enum {α : Type} (A : Finset α) {ℓ : ℕ} (h : A.card = ℓ) :
    ∃ X : Fin ℓ → α, (∀ i, X i ∈ A) ∧ Function.Injective X :=
  ⟨fun i => ((A.equivFinOfCardEq h).symm i : α), fun i => ((A.equivFinOfCardEq h).symm i).2,
    fun _ _ hij => (A.equivFinOfCardEq h).symm.injective (Subtype.ext hij)⟩

/-- Averaging with a scale factor. -/
private lemma exists_scaled {ι : Type} (s : Finset ι) (f : ι → ℕ) (a G N : ℕ)
    (hs : s.card ≤ N) (hN : 0 < N) (hG : 0 < G) (h : G * N ≤ a * ∑ i ∈ s, f i) :
    ∃ i ∈ s, G ≤ a * f i := by
  by_contra hcon
  push Not at hcon
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [sum_empty, mul_zero] at h
    have := Nat.mul_pos hG hN
    omega
  · have h1 : ∑ i ∈ s, a * f i < ∑ _i ∈ s, G := sum_lt_sum_of_nonempty hne hcon
    rw [← mul_sum, sum_const, smul_eq_mul] at h1
    have h2 : s.card * G ≤ N * G := Nat.mul_le_mul_right _ hs
    have h3 : G * N = N * G := mul_comm _ _
    omega

/-- At least half of the subsets of a set of size at least `2ℓ` have size at least `ℓ`. -/
private lemma half_powerset {α : Type} [DecidableEq α] (S : Finset α) (ℓ : ℕ)
    (h : 2 * ℓ ≤ S.card) :
    2 ^ S.card ≤ 2 * (S.powerset.filter fun A => ℓ ≤ A.card).card := by
  have hsplit := card_filter_add_card_filter_not (s := S.powerset)
    (fun A => ℓ ≤ A.card)
  rw [card_powerset] at hsplit
  have hle : (S.powerset.filter fun A => ¬ ℓ ≤ A.card).card
      ≤ (S.powerset.filter fun A => ℓ ≤ A.card).card := by
    refine card_le_card_of_injOn (fun A => S \ A) ?_ ?_
    · intro A hA
      have hA' := mem_filter.mp (mem_coe.mp hA)
      have hAS : A ⊆ S := mem_powerset.mp hA'.1
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩)
      rw [card_sdiff_of_subset hAS]
      have := hA'.2
      omega
    · intro A hA A' hA' hEq
      have hAS : A ⊆ S := mem_powerset.mp (mem_filter.mp (mem_coe.mp hA)).1
      have hAS' : A' ⊆ S := mem_powerset.mp (mem_filter.mp (mem_coe.mp hA')).1
      have hEq' : S \ A = S \ A' := hEq
      rw [← Finset.sdiff_sdiff_eq_self hAS, ← Finset.sdiff_sdiff_eq_self hAS', hEq']
  omega

private lemma avoid_count {α : Type} [DecidableEq α] (S : Finset α) (N : α → Prop)
    [DecidablePred N] (ℓ : ℕ) (h : 2 * ℓ ≤ (S.filter fun u => ¬ N u).card) :
    2 ^ (S.filter fun u => ¬ N u).card
      ≤ 2 * ((S.powerset.filter fun A => ℓ ≤ A.card).filter fun A => ∀ u ∈ A, ¬ N u).card := by
  refine le_trans (half_powerset _ ℓ h) (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro A hA
  have hA' := mem_filter.mp hA
  have hAS := mem_powerset.mp hA'.1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun u hu =>
    (mem_filter.mp (hAS hu)).1, hA'.2⟩, fun u hu => (mem_filter.mp (hAS hu)).2⟩

/-! ### Numerical estimates -/

private lemma two_pow_aux : ∀ j : ℕ, 100 ≤ j → 10 ^ 9 * (2 * j + 2) ^ 8 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : (12 * (2 * (j + 1) + 2)) ^ 8 ≤ (13 * (2 * j + 2)) ^ 8 :=
      Nat.pow_le_pow_left (by omega) 8
    rw [mul_pow, mul_pow] at h1
    have h2 : 12 ^ 8 * (2 * (j + 1) + 2) ^ 8 ≤ 12 ^ 8 * (2 * (2 * j + 2) ^ 8) := by
      refine le_trans h1 ?_
      have : (13 : ℕ) ^ 8 ≤ 12 ^ 8 * 2 := by norm_num
      calc 13 ^ 8 * (2 * j + 2) ^ 8 ≤ 12 ^ 8 * 2 * (2 * j + 2) ^ 8 :=
            Nat.mul_le_mul_right _ this
        _ = 12 ^ 8 * (2 * (2 * j + 2) ^ 8) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (show 0 < 12 ^ 8 by norm_num)
    calc 10 ^ 9 * (2 * (j + 1) + 2) ^ 8 ≤ 10 ^ 9 * (2 * (2 * j + 2) ^ 8) :=
          Nat.mul_le_mul_left _ h3
      _ = 2 * (10 ^ 9 * (2 * j + 2) ^ 8) := by ring
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (j + 1) := by ring

private lemma two_pow_half {k : ℕ} (hk : 200 ≤ k) : 10 ^ 9 * k ^ 8 ≤ 2 ^ (k / 2) := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 8))
    (two_pow_aux (k / 2) (by omega))
  omega

private lemma num1 {k d : ℕ} (hk : 200 ≤ k) (hdk : d ≤ 4 * k ^ 2) :
    3 * 2 ^ (k / 16 + 1) * ((48 * d * k) ^ 2 + 2 * (48 * d * k)) < 2 ^ k := by
  have hk0 : 0 < k ^ 8 := by positivity
  have ht : 48 * d * k ≤ 192 * k ^ 3 := by
    calc 48 * d * k ≤ 48 * (4 * k ^ 2) * k := by gcongr
      _ = 192 * k ^ 3 := by ring
  have h1 : (48 * d * k) ^ 2 + 2 * (48 * d * k) ≤ 110592 * k ^ 8 := by
    have ha : (48 * d * k) ^ 2 ≤ (192 * k ^ 3) ^ 2 := Nat.pow_le_pow_left ht 2
    have hb : (192 * k ^ 3) ^ 2 = 36864 * k ^ 6 := by ring
    have hc : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hd : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h2 := two_pow_half hk
  have h3 : 2 ^ (k / 16) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 * 2 ^ (k / 16 + 1) * ((48 * d * k) ^ 2 + 2 * (48 * d * k))
      ≤ 3 * 2 ^ (k / 16 + 1) * (110592 * k ^ 8) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (k / 16) * (663552 * k ^ 8) := by ring
    _ < 2 ^ (k / 16) * (10 ^ 9 * k ^ 8) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        apply Nat.mul_lt_mul_of_pos_right (by norm_num) hk0
    _ ≤ 2 ^ (k / 16) * 2 ^ (k / 2) := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ k := h3

private lemma num2 {k d : ℕ} (hk : 200 ≤ k) (hdk : d ≤ 4 * k ^ 2) :
    5 * 2 ^ (k / 20 + 2) * (7 * (16 * d * k) + 1) ≤ 2 ^ k := by
  have ht : 16 * d * k ≤ 64 * k ^ 3 := by
    calc 16 * d * k ≤ 16 * (4 * k ^ 2) * k := by gcongr
      _ = 64 * k ^ 3 := by ring
  have h1 : 7 * (16 * d * k) + 1 ≤ 449 * k ^ 8 := by
    have hd : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hk0 : 0 < k ^ 8 := by positivity
    omega
  have h2 := two_pow_half hk
  have h3 : 2 ^ (k / 20) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 5 * 2 ^ (k / 20 + 2) * (7 * (16 * d * k) + 1)
      ≤ 5 * 2 ^ (k / 20 + 2) * (449 * k ^ 8) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (k / 20) * (8980 * k ^ 8) := by ring
    _ ≤ 2 ^ (k / 20) * (10 ^ 9 * k ^ 8) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        norm_num
    _ ≤ 2 ^ (k / 20) * 2 ^ (k / 2) := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ k := h3

/-! ### Step 1: the low-degree set -/

private lemma card_lowdeg {α : Type} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (W : Finset α) {n d : ℕ} (hd : 1 ≤ d) (hW : 5 * n ≤ 12 * W.card)
    (hP : 3 * (10 ^ 7 * d) * ((W ×ˢ W).filter fun p => adj p.1 p.2).card ≤ 56 * n ^ 2) :
    n ≤ 3 * (W.filter fun v => (W.filter (adj v)).card ≤ n / (10 ^ 4 * d)).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  rw [card_pairs_eq] at hP
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = n / (10 ^ 4 * d) := ⟨_, rfl⟩
  rw [← hτ]
  have hsplit := card_filter_add_card_filter_not (s := W) (fun v => (W.filter (adj v)).card ≤ τ)
  obtain ⟨C, hC⟩ : ∃ C, C = W.filter fun v => ¬ (W.filter (adj v)).card ≤ τ := ⟨_, rfl⟩
  rw [← hC] at hsplit
  have h1 : C.card * (τ + 1) ≤ ∑ v ∈ W, (W.filter (adj v)).card := by
    calc C.card * (τ + 1) = C.card • (τ + 1) := (smul_eq_mul _ _).symm
      _ ≤ ∑ v ∈ C, (W.filter (adj v)).card := card_nsmul_le_sum _ _ _ (fun v hv => by
          rw [hC] at hv
          have := (mem_filter.mp hv).2
          omega)
      _ ≤ _ := sum_le_sum_of_subset (by rw [hC]; exact filter_subset _ _)
  have h2 : n < 10 ^ 4 * d * (τ + 1) := by
    rw [hτ]; exact Nat.lt_mul_div_succ n (Nat.mul_pos (by norm_num) hd)
  have h3 : 3000 * (C.card * n) ≤ 56 * n * n := by
    calc 3000 * (C.card * n) ≤ 3000 * (C.card * (10 ^ 4 * d * (τ + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2.le)
      _ = 3 * (10 ^ 7 * d) * (C.card * (τ + 1)) := by ring
      _ ≤ 3 * (10 ^ 7 * d) * ∑ v ∈ W, (W.filter (adj v)).card := Nat.mul_le_mul_left _ h1
      _ ≤ 56 * n ^ 2 := hP
      _ = 56 * n * n := by ring
  have h4 : 3000 * C.card ≤ 56 * n := by
    have h5 : (3000 * C.card) * n ≤ (56 * n) * n := by rw [mul_assoc]; exact h3
    exact Nat.le_of_mul_le_mul_right h5 hn
  omega

/-! ### Step 2: counting tuples -/

private lemma sum_T_eq {α : Type} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (D : Finset α) (t : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin t => D), (D.filter fun v => ∀ i, ¬ adj v (x i)).card
      = ∑ v ∈ D, (D.filter fun u => ¬ adj v u).card ^ t := by
  have e : ∑ x ∈ Fintype.piFinset (fun _ : Fin t => D),
      (D.filter fun v => ∀ i, ¬ adj v (x i)).card
      = ∑ v ∈ D, ((Fintype.piFinset (fun _ : Fin t => D)).filter
          fun x => ∀ i, ¬ adj v (x i)).card :=
    sum_card_filter_comm _ D (fun (x : Fin t → α) v => ∀ i, ¬ adj v (x i))
  rw [e]
  refine sum_congr rfl fun v _ => ?_
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext x
  simp only [mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private lemma moment_lower {α : Type} (D : Finset α) (e : α → ℕ) (t' : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hsum : r * (D.card : ℝ) ^ 2 ≤ ∑ v ∈ D, (e v : ℝ)) :
    r ^ (t' + 1) * (D.card : ℝ) ^ (t' + 2) ≤ ∑ v ∈ D, (e v : ℝ) ^ (t' + 1) := by
  rcases Nat.eq_zero_or_pos D.card with h0 | hpos
  · rw [h0]
    have : D = ∅ := card_eq_zero.mp h0
    simp [this]
  · have hM : (0 : ℝ) < D.card := by exact_mod_cast hpos
    have h1 := pow_sum_div_card_le_sum_pow (s := D) (f := fun v => (e v : ℝ))
      (fun v _ => Nat.cast_nonneg _) t'
    have h2 : (r * (D.card : ℝ) ^ 2) ^ (t' + 1) ≤ (∑ v ∈ D, (e v : ℝ)) ^ (t' + 1) :=
      pow_le_pow_left₀ (by positivity) hsum _
    calc r ^ (t' + 1) * (D.card : ℝ) ^ (t' + 2)
        = (r * (D.card : ℝ) ^ 2) ^ (t' + 1) / (D.card : ℝ) ^ t' := by
          rw [eq_div_iff (by positivity)]; ring
      _ ≤ (∑ v ∈ D, (e v : ℝ)) ^ (t' + 1) / (D.card : ℝ) ^ t' := by gcongr
      _ ≤ _ := h1

private lemma pow_bound (c : ℝ) (hc0 : 0 ≤ c) (hc : 1536 * c ≤ 1) (k d : ℕ) (hd : 1 ≤ d) :
    (1 : ℝ) ≤ 2 ^ (k / 16 + 1) * (1 - c / d) ^ (d * (48 * k)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hcd : c / d ≤ c := div_le_self hc0 (by exact_mod_cast hd)
  have hb1 : 1 - c ≤ (1 - c / d) ^ d := by
    have h := one_add_mul_le_pow (a := -(c / d)) (by linarith) d
    have e : 1 + (d : ℝ) * -(c / d) = 1 - c := by field_simp; ring
    rw [e, ← sub_eq_add_neg] at h
    exact h
  have hb2 : (1 / 2 : ℝ) ≤ (1 - c) ^ 768 := by
    have h : 1 + ((768 : ℕ) : ℝ) * -c ≤ (1 + -c) ^ 768 :=
      one_add_mul_le_pow (by linarith) 768
    rw [← sub_eq_add_neg] at h
    refine le_trans ?_ h
    push_cast
    linarith
  have h1c0 : 0 ≤ 1 - c := by linarith
  have h1c1 : 1 - c ≤ 1 := by linarith
  have hchain : (1 / 2 : ℝ) ^ (k / 16 + 1) ≤ (1 - c / d) ^ (d * (48 * k)) := by
    calc (1 / 2 : ℝ) ^ (k / 16 + 1) ≤ ((1 - c) ^ 768) ^ (k / 16 + 1) :=
          pow_le_pow_left₀ (by norm_num) hb2 _
      _ = (1 - c) ^ (768 * (k / 16 + 1)) := (pow_mul _ _ _).symm
      _ ≤ (1 - c) ^ (48 * k) := pow_le_pow_of_le_one h1c0 h1c1 (by omega)
      _ ≤ ((1 - c / d) ^ d) ^ (48 * k) := pow_le_pow_left₀ h1c0 hb1 _
      _ = (1 - c / d) ^ (d * (48 * k)) := (pow_mul _ _ _).symm
  calc (1 : ℝ) = 2 ^ (k / 16 + 1) * (1 / 2) ^ (k / 16 + 1) := by
        rw [← mul_pow]; norm_num
    _ ≤ _ := by gcongr

private lemma sum_T_lower {α : Type} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (D : Finset α) (k d t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : t = d * (48 * k))
    (hPD : 3 * (10 ^ 7 * d) * (∑ v ∈ D, (D.filter (adj v)).card) ≤ 504 * D.card ^ 2) :
    D.card ^ (t + 1) ≤ 2 ^ (k / 16 + 1) * ∑ v ∈ D, (D.filter fun u => ¬ adj v u).card ^ t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by
    have : 1 ≤ d * (48 * k) := Nat.mul_pos hd (by omega)
    omega⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 504 / (3 * 10 ^ 7) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc1 : 1536 * c ≤ 1 := by rw [hc]; norm_num
  have hcd : c / d ≤ c := div_le_self hc0 (by exact_mod_cast hd)
  have hr : (0 : ℝ) ≤ 1 - c / d := by linarith
  have hNat : ∑ v ∈ D, (D.filter fun u => ¬ adj v u).card + ∑ v ∈ D, (D.filter (adj v)).card
      = D.card * D.card := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v _ => ?_
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hR : (∑ v ∈ D, ((D.filter fun u => ¬ adj v u).card : ℝ))
      + ∑ v ∈ D, ((D.filter (adj v)).card : ℝ) = (D.card : ℝ) * D.card := by
    exact_mod_cast hNat
  have hPR : 3 * (10 ^ 7 * (d : ℝ)) * (∑ v ∈ D, ((D.filter (adj v)).card : ℝ))
      ≤ 504 * (D.card : ℝ) ^ 2 := by exact_mod_cast hPD
  have hA : ∑ v ∈ D, ((D.filter (adj v)).card : ℝ) ≤ c / d * (D.card : ℝ) ^ 2 := by
    have e : c / d * (D.card : ℝ) ^ 2 - ∑ v ∈ D, ((D.filter (adj v)).card : ℝ)
        = (504 * (D.card : ℝ) ^ 2
            - 3 * (10 ^ 7 * (d : ℝ)) * ∑ v ∈ D, ((D.filter (adj v)).card : ℝ))
          / (3 * 10 ^ 7 * d) := by
      rw [hc]; field_simp
    have h0 : 0 ≤ c / d * (D.card : ℝ) ^ 2 - ∑ v ∈ D, ((D.filter (adj v)).card : ℝ) := by
      rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  have hsum : (1 - c / d) * (D.card : ℝ) ^ 2
      ≤ ∑ v ∈ D, (((D.filter fun u => ¬ adj v u).card : ℕ) : ℝ) := by
    have hsq : (D.card : ℝ) ^ 2 = D.card * D.card := sq _
    rw [sub_mul, one_mul]
    linarith
  have hm := moment_lower D (fun v => (D.filter fun u => ¬ adj v u).card) t' (1 - c / d) hr hsum
  have hp := pow_bound c hc0 hc1 k d hd
  rw [← ht] at hp
  have key : (D.card : ℝ) ^ (t' + 1 + 1)
      ≤ 2 ^ (k / 16 + 1) * ∑ v ∈ D, ((D.filter fun u => ¬ adj v u).card : ℝ) ^ (t' + 1) := by
    calc (D.card : ℝ) ^ (t' + 1 + 1) = 1 * (D.card : ℝ) ^ (t' + 2) := by ring
      _ ≤ 2 ^ (k / 16 + 1) * (1 - c / d) ^ (t' + 1) * (D.card : ℝ) ^ (t' + 2) := by gcongr
      _ = 2 ^ (k / 16 + 1) * ((1 - c / d) ^ (t' + 1) * (D.card : ℝ) ^ (t' + 2)) := by ring
      _ ≤ _ := by gcongr
  exact_mod_cast key

/-! ### Step 3: tuples with a repeated group -/

private lemma card_collide {α β : Type} [DecidableEq α] [DecidableEq β] (grp : α → β)
    (D : Finset α) (B : ℕ) (hB : ∀ g, (D.filter fun v => grp v = g).card ≤ B) (t : ℕ)
    (i j : Fin t) (hij : i ≠ j) :
    ((Fintype.piFinset fun _ : Fin t => D).filter fun x => grp (x i) = grp (x j)).card * D.card
      ≤ B * D.card ^ t := by
  have htgt : ((D ×ˢ Fintype.piFinset fun _ : Fin t => D).filter
      fun p : α × (Fin t → α) => grp p.1 = grp (p.2 i)).card ≤ B * D.card ^ t := by
    calc _ = ∑ y ∈ Fintype.piFinset fun _ : Fin t => D,
          (D.filter fun u => grp u = grp (y i)).card := by
          simp only [card_filter]; rw [sum_product_right]
      _ ≤ ∑ _y ∈ Fintype.piFinset fun _ : Fin t => D, B := sum_le_sum fun y _ => hB _
      _ = B * D.card ^ t := by
          rw [sum_const, Fintype.card_piFinset_const, smul_eq_mul, mul_comm]
  rw [← card_product]
  refine le_trans (card_le_card_of_injOn
    (fun p : (Fin t → α) × α => (p.1 j, Function.update p.1 j p.2)) ?_ ?_) htgt
  · rintro ⟨x, a⟩ hp
    have hp' := mem_product.mp (mem_coe.mp hp)
    have hx := mem_filter.mp hp'.1
    have hxD := Fintype.mem_piFinset.mp hx.1
    refine mem_coe.mpr (mem_filter.mpr
      ⟨mem_product.mpr ⟨hxD j, Fintype.mem_piFinset.mpr ?_⟩, ?_⟩)
    · intro l
      by_cases hl : l = j
      · subst hl; simpa using hp'.2
      · simpa [Function.update_of_ne hl] using hxD l
    · show grp (x j) = grp (Function.update x j a i)
      rw [Function.update_of_ne hij]; exact hx.2.symm
  · rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ h
    have h1 : x j = x' j := congrArg Prod.fst h
    have h2 : Function.update x j a = Function.update x' j a' := congrArg Prod.snd h
    have ha : a = a' := by simpa using congrFun h2 j
    have hx : x = x' := by
      funext l
      by_cases hl : l = j
      · subst hl; exact h1
      · have h3 := congrFun h2 l
        rwa [Function.update_of_ne hl, Function.update_of_ne hl] at h3
    rw [hx, ha]

private lemma card_noninj {α β : Type} [DecidableEq α] [DecidableEq β] (grp : α → β)
    (D : Finset α) (B : ℕ) (hB : ∀ g, (D.filter fun v => grp v = g).card ≤ B) (t : ℕ) :
    ((Fintype.piFinset fun _ : Fin t => D).filter
      fun x => ¬ Function.Injective (grp ∘ x)).card * D.card ≤ t ^ 2 * B * D.card ^ t := by
  obtain ⟨I, hI⟩ : ∃ I, I = (univ : Finset (Fin t × Fin t)).filter fun p => p.1 ≠ p.2 :=
    ⟨_, rfl⟩
  have hsub : ((Fintype.piFinset fun _ : Fin t => D).filter
      fun x => ¬ Function.Injective (grp ∘ x)) ⊆ I.biUnion fun p =>
        (Fintype.piFinset fun _ : Fin t => D).filter fun x => grp (x p.1) = grp (x p.2) := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hni := hx'.2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    exact mem_biUnion.mpr ⟨(a, b), by rw [hI]; exact mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_filter.mpr ⟨hx'.1, hab⟩⟩
  have hIcard : I.card ≤ t ^ 2 := by
    rw [hI]
    refine le_trans (card_filter_le _ _) ?_
    simp [sq]
  calc _ ≤ (∑ p ∈ I, ((Fintype.piFinset fun _ : Fin t => D).filter
          fun x => grp (x p.1) = grp (x p.2)).card) * D.card :=
        Nat.mul_le_mul_right _ (le_trans (card_le_card hsub) card_biUnion_le)
    _ = ∑ p ∈ I, ((Fintype.piFinset fun _ : Fin t => D).filter
          fun x => grp (x p.1) = grp (x p.2)).card * D.card := sum_mul _ _ _
    _ ≤ ∑ _p ∈ I, B * D.card ^ t := sum_le_sum fun p hp =>
        card_collide grp D B hB t p.1 p.2 (by rw [hI] at hp; exact (mem_filter.mp hp).2)
    _ = I.card * (B * D.card ^ t) := by rw [sum_const, smul_eq_mul]
    _ ≤ t ^ 2 * (B * D.card ^ t) := Nat.mul_le_mul_right _ hIcard
    _ = t ^ 2 * B * D.card ^ t := (mul_assoc _ _ _).symm

private lemma pick {ι : Type} (s : Finset ι) (bad : ι → Prop) [DecidablePred bad] (f : ι → ℕ)
    (M E R Mt : ℕ) (hs : s.card = Mt) (hf : ∀ x ∈ s, f x ≤ M)
    (htotal : Mt * M ≤ E * ∑ x ∈ s, f x) (hbad : (s.filter bad).card * M ≤ R * Mt)
    (hER : E * R < M) (hMt : 0 < Mt) :
    ∃ x ∈ s, ¬ bad x ∧ M ≤ E * (f x + R) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, rfl⟩ : ∃ K, M = K + E * R + 1 := ⟨M - E * R - 1, by omega⟩
  have hsplit := sum_filter_add_sum_filter_not s bad f
  have h1 : ∑ x ∈ s.filter bad, f x ≤ R * Mt := by
    refine le_trans ?_ hbad
    calc ∑ x ∈ s.filter bad, f x ≤ ∑ _x ∈ s.filter bad, (K + E * R + 1) :=
          sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h2 : E * ∑ x ∈ s.filter (fun x => ¬ bad x), f x ≤ Mt * K := by
    rw [mul_sum]
    calc ∑ x ∈ s.filter (fun x => ¬ bad x), E * f x
        ≤ ∑ _x ∈ s.filter (fun x => ¬ bad x), K :=
          sum_le_sum fun x hx => by
            have h5 := hcon x (mem_filter.mp hx).1 (mem_filter.mp hx).2
            rw [mul_add] at h5; omega
      _ = (s.filter fun x => ¬ bad x).card * K := by rw [sum_const, smul_eq_mul]
      _ ≤ Mt * K := Nat.mul_le_mul_right _ (hs ▸ card_filter_le _ _)
  have h3 : E * ∑ x ∈ s, f x ≤ E * (R * Mt) + Mt * K := by
    rw [← hsplit, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
  have h4 : Mt * (K + E * R + 1) = E * (R * Mt) + Mt * K + Mt := by ring
  omega

/-! ### Steps 1-4: the first two lists -/

private lemma stageA {α β : Type} [DecidableEq α] [DecidableEq β]
    (grp : α → β) (adj : α → α → Prop) [DecidableRel adj] (hsymm : ∀ a b, adj a b → adj b a)
    (W : Finset α) {k d : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2)
    (hgrp : ∀ g, (W.filter fun v => grp v = g).card ≤ 2 ^ k)
    (hW : 5 * 4 ^ k ≤ 12 * W.card)
    (hP : 3 * (10 ^ 7 * d) * ((W ×ˢ W).filter fun p => adj p.1 p.2).card ≤ 56 * (4 ^ k) ^ 2) :
    ∃ X' Y' : Finset α, X' ⊆ W ∧ Y' ⊆ W ∧ X'.card = 48 * d * k ∧ Y'.card = 48 * d * k ∧
      (∀ u ∈ X' ∪ Y', (W.filter (adj u)).card ≤ 4 ^ k / (10 ^ 4 * d)) ∧
      Set.InjOn grp X' ∧ Set.InjOn grp Y' ∧ (∀ u ∈ X', ∀ v ∈ Y', grp u ≠ grp v) ∧
      ∀ u ∈ X', ∀ v ∈ Y', ¬ adj u v := by
  obtain ⟨D, hDdef⟩ :
      ∃ D, D = W.filter fun v => (W.filter (adj v)).card ≤ 4 ^ k / (10 ^ 4 * d) := ⟨_, rfl⟩
  have hDW : D ⊆ W := by rw [hDdef]; exact filter_subset _ _
  have hDdeg : ∀ v ∈ D, (W.filter (adj v)).card ≤ 4 ^ k / (10 ^ 4 * d) := by
    intro v hv; rw [hDdef] at hv; exact (mem_filter.mp hv).2
  have hM : 4 ^ k ≤ 3 * D.card := by rw [hDdef]; exact card_lowdeg adj W hd hW hP
  have hDgrp : ∀ g, (D.filter fun v => grp v = g).card ≤ 2 ^ k := fun g =>
    le_trans (card_le_card (filter_subset_filter _ hDW)) (hgrp g)
  have hPD : 3 * (10 ^ 7 * d) * (∑ v ∈ D, (D.filter (adj v)).card) ≤ 504 * D.card ^ 2 := by
    have h1 : ∑ v ∈ D, (D.filter (adj v)).card
        ≤ ((W ×ˢ W).filter fun p => adj p.1 p.2).card := by
      rw [card_pairs_eq]
      calc ∑ v ∈ D, (D.filter (adj v)).card ≤ ∑ v ∈ D, (W.filter (adj v)).card :=
            sum_le_sum fun v _ => card_le_card (filter_subset_filter _ hDW)
        _ ≤ ∑ v ∈ W, (W.filter (adj v)).card := sum_le_sum_of_subset hDW
    have h2 : (4 ^ k) ^ 2 ≤ (3 * D.card) ^ 2 := Nat.pow_le_pow_left hM 2
    calc _ ≤ 3 * (10 ^ 7 * d) * ((W ×ˢ W).filter fun p => adj p.1 p.2).card :=
          Nat.mul_le_mul_left _ h1
      _ ≤ 56 * (4 ^ k) ^ 2 := hP
      _ ≤ 56 * (3 * D.card) ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 504 * D.card ^ 2 := by ring
  obtain ⟨t, ht⟩ : ∃ t, t = 48 * d * k := ⟨_, rfl⟩
  rw [← ht]
  have htdk : t = d * (48 * k) := by rw [ht]; ring
  have hB4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hBpos : 0 < 2 ^ k := by positivity
  have hMpos : 0 < D.card := by
    have : 0 < 4 ^ k := by positivity
    omega
  have htotal : D.card ^ t * D.card ≤ 2 ^ (k / 16 + 1) *
      ∑ x ∈ Fintype.piFinset (fun _ : Fin t => D),
        (D.filter fun v => ∀ i, ¬ adj v (x i)).card := by
    rw [← pow_succ, sum_T_eq]
    exact sum_T_lower adj D k d t hd (by omega) htdk hPD
  have hbad := card_noninj grp D (2 ^ k) hDgrp t
  have hnum := num1 hk hdk
  rw [← ht] at hnum
  have hER : 2 ^ (k / 16 + 1) * ((t ^ 2 + 2 * t) * 2 ^ k) < D.card := by
    have h1 : 3 * 2 ^ (k / 16 + 1) * (t ^ 2 + 2 * t) * 2 ^ k < 2 ^ k * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right hnum hBpos
    have h2 : 3 * 2 ^ (k / 16 + 1) * (t ^ 2 + 2 * t) * 2 ^ k
        = 3 * (2 ^ (k / 16 + 1) * ((t ^ 2 + 2 * t) * 2 ^ k)) := by ring
    omega
  have hER' : 2 ^ (k / 16 + 1) * (t ^ 2 * 2 ^ k) < D.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) hER
  obtain ⟨x, hx, hxinj, hxT⟩ := pick (Fintype.piFinset fun _ : Fin t => D)
    (fun x => ¬ Function.Injective (grp ∘ x))
    (fun x => (D.filter fun v => ∀ i, ¬ adj v (x i)).card) D.card (2 ^ (k / 16 + 1))
    (t ^ 2 * 2 ^ k) (D.card ^ t) (Fintype.card_piFinset_const D t)
    (fun x _ => card_filter_le _ _) htotal hbad hER' (pow_pos hMpos t)
  have hinj : Function.Injective (grp ∘ x) := not_not.mp hxinj
  have hxD := Fintype.mem_piFinset.mp hx
  obtain ⟨T, hT⟩ : ∃ T, T = D.filter fun v => ∀ i, ¬ adj v (x i) := ⟨_, rfl⟩
  have hxT' : D.card ≤ 2 ^ (k / 16 + 1) * (T.card + t ^ 2 * 2 ^ k) := by rw [hT]; exact hxT
  have hTD : T ⊆ D := by rw [hT]; exact filter_subset _ _
  have hTbig : (t + (univ.image (grp ∘ x)).card) * 2 ^ k ≤ T.card := by
    have hF : (univ.image (grp ∘ x)).card ≤ t := by
      refine le_trans card_image_le ?_; simp
    by_contra hlt
    push Not at hlt
    have h1 : T.card < (t + t) * 2 ^ k :=
      lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (by omega))
    have h2 : T.card + t ^ 2 * 2 ^ k ≤ (t ^ 2 + 2 * t) * 2 ^ k := by
      have h4 : (t ^ 2 + 2 * t) * 2 ^ k = t ^ 2 * 2 ^ k + (t + t) * 2 ^ k := by ring
      omega
    have h3 := Nat.mul_le_mul_left (2 ^ (k / 16 + 1)) h2
    omega
  obtain ⟨Y', hY'T, hY'c, hY'inj, hY'F⟩ := greedy grp (2 ^ k) hBpos T
    (fun g => le_trans (card_le_card (filter_subset_filter _ hTD)) (hDgrp g)) t _ hTbig
  refine ⟨univ.image x, Y', ?_, fun v hv => hDW (hTD (hY'T hv)), ?_, hY'c, ?_, ?_,
    hY'inj, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact hDW (hxD i)
  · rw [card_image_of_injective _ hinj.of_comp, card_univ, Fintype.card_fin]
  · intro u hu
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      exact hDdeg _ (hxD i)
    · exact hDdeg _ (hTD (hY'T hu))
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hu)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hv)
    rw [hinj huv]
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact hY'F v hv (mem_image.mpr ⟨i, mem_univ _, huv⟩)
  · intro u hu v hv h
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    have hvT := hY'T hv
    rw [hT] at hvT
    exact (mem_filter.mp hvT).2 i (hsymm _ _ h)

/-! ### Steps 5-7: sub-selection and the third list -/

private lemma stageB {α β : Type} [DecidableEq α] [DecidableEq β]
    (grp : α → β) (adj : α → α → Prop) [DecidableRel adj] (hsymm : ∀ a b, adj a b → adj b a)
    (W : Finset α) {k d : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2)
    (hgrp : ∀ g, (W.filter fun v => grp v = g).card ≤ 2 ^ k)
    (hW : 5 * 4 ^ k ≤ 12 * W.card)
    (X' Y' : Finset α) (hX : X'.card = 48 * d * k) (hY : Y'.card = 48 * d * k)
    (hdeg : ∀ u ∈ X' ∪ Y', (W.filter (adj u)).card ≤ 4 ^ k / (10 ^ 4 * d)) :
    ∃ A ⊆ X', ∃ A' ⊆ Y', ∃ S ⊆ W, A.card = 16 * d * k ∧ A'.card = 16 * d * k ∧
      S.card = 16 * d * k + 1 ∧ Set.InjOn grp S ∧ (∀ v ∈ S, grp v ∉ (X' ∪ Y').image grp) ∧
      ∀ v ∈ S, (∀ u ∈ A, ¬ adj v u) ∧ ∀ u ∈ A', ¬ adj v u := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 16 * d * k := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 4 ^ k / (10 ^ 4 * d) := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = k / 20 := ⟨_, rfl⟩
  rw [← hτ] at hdeg
  rw [← hℓ]
  have hX3 : X'.card = 3 * ℓ := by rw [hX, hℓ]; ring
  have hY3 : Y'.card = 3 * ℓ := by rw [hY, hℓ]; ring
  have ht0ℓ : t0 ≤ ℓ := by
    have h1 : k ≤ 16 * d * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  have hBpos : 0 < 2 ^ k := by positivity
  have hcol : ∀ Z : Finset α, (∀ u ∈ Z, (W.filter (adj u)).card ≤ τ) →
      ∑ v ∈ W, (Z.filter (adj v)).card ≤ Z.card * τ := by
    intro Z hZ
    rw [sum_card_filter_comm W Z adj]
    calc ∑ u ∈ Z, (W.filter fun v => adj v u).card ≤ ∑ _u ∈ Z, τ := sum_le_sum fun u hu =>
          le_trans (card_le_card fun v hv => by
            have hv' := mem_filter.mp hv
            exact mem_filter.mpr ⟨hv'.1, hsymm _ _ hv'.2⟩) (hZ u hu)
      _ = Z.card * τ := by rw [sum_const, smul_eq_mul]
  have hsumc : ∑ v ∈ W, ((X'.filter (adj v)).card + (Y'.filter (adj v)).card)
      ≤ 6 * ℓ * τ := by
    rw [sum_add_distrib]
    have h1 := hcol X' (fun u hu => hdeg u (mem_union_left _ hu))
    have h2 := hcol Y' (fun u hu => hdeg u (mem_union_right _ hu))
    rw [hX3] at h1; rw [hY3] at h2
    have h3 : 6 * ℓ * τ = 3 * ℓ * τ + 3 * ℓ * τ := by ring
    omega
  obtain ⟨Good, hGood⟩ : ∃ G, G = W.filter fun v =>
      (X'.filter (adj v)).card + (Y'.filter (adj v)).card ≤ t0 := ⟨_, rfl⟩
  have hGW : Good ⊆ W := by rw [hGood]; exact filter_subset _ _
  have hsplit := card_filter_add_card_filter_not (s := W)
    (fun v => (X'.filter (adj v)).card + (Y'.filter (adj v)).card ≤ t0)
  rw [← hGood] at hsplit
  obtain ⟨Bad, hBad⟩ : ∃ Bd, Bd = W.filter fun v =>
      ¬ ((X'.filter (adj v)).card + (Y'.filter (adj v)).card ≤ t0) := ⟨_, rfl⟩
  rw [← hBad] at hsplit
  have hbad1 : Bad.card * (t0 + 1) ≤ 6 * ℓ * τ := by
    refine le_trans ?_ hsumc
    calc Bad.card * (t0 + 1) = Bad.card • (t0 + 1) := (smul_eq_mul _ _).symm
      _ ≤ ∑ v ∈ Bad, ((X'.filter (adj v)).card + (Y'.filter (adj v)).card) :=
          card_nsmul_le_sum _ _ _ fun v hv => by
            rw [hBad] at hv
            have := (mem_filter.mp hv).2
            omega
      _ ≤ _ := sum_le_sum_of_subset (by rw [hBad]; exact filter_subset _ _)
  have hτn : τ * (10 ^ 4 * d) ≤ 4 ^ k := by rw [hτ]; exact Nat.div_mul_le_self _ _
  have hbad2 : Bad.card * 10 ^ 4 ≤ 1920 * 4 ^ k := by
    have hk20 : k ≤ 20 * (t0 + 1) := by omega
    have h : (d * k) * (Bad.card * 10 ^ 4) ≤ (d * k) * (1920 * 4 ^ k) := by
      calc (d * k) * (Bad.card * 10 ^ 4)
          ≤ (d * (20 * (t0 + 1))) * (Bad.card * 10 ^ 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk20)
        _ = 20 * 10 ^ 4 * d * (Bad.card * (t0 + 1)) := by ring
        _ ≤ 20 * 10 ^ 4 * d * (6 * ℓ * τ) := Nat.mul_le_mul_left _ hbad1
        _ = 1920 * (d * k) * (τ * (10 ^ 4 * d)) := by rw [hℓ]; ring
        _ ≤ 1920 * (d * k) * 4 ^ k := Nat.mul_le_mul_left _ hτn
        _ = (d * k) * (1920 * 4 ^ k) := by ring
    exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by omega) (by omega))
  have hGoodbig : 4 ^ k ≤ 5 * Good.card := by
    norm_num at hbad2
    omega
  obtain ⟨PX, hPX⟩ : ∃ PX, PX = X'.powerset.filter fun A => ℓ ≤ A.card := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ PY, PY = Y'.powerset.filter fun A => ℓ ≤ A.card := ⟨_, rfl⟩
  have hAdm : (PX ×ˢ PY).card ≤ 2 ^ (6 * ℓ) := by
    rw [card_product, hPX, hPY]
    calc _ ≤ X'.powerset.card * Y'.powerset.card :=
          Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
      _ = 2 ^ (6 * ℓ) := by
          rw [card_powerset, card_powerset, hX3, hY3, ← pow_add]; congr 1; ring
  have hgoodv : ∀ v ∈ Good, 2 ^ (6 * ℓ) ≤ 2 ^ (t0 + 2) *
      ((PX ×ˢ PY).filter fun p => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u).card := by
    intro v hv
    rw [hGood] at hv
    have hc := (mem_filter.mp hv).2
    have hsX := card_filter_add_card_filter_not (s := X') (adj v)
    have hsY := card_filter_add_card_filter_not (s := Y') (adj v)
    have hcX := avoid_count X' (adj v) ℓ (by omega)
    have hcY := avoid_count Y' (adj v) ℓ (by omega)
    rw [← hPX] at hcX
    rw [← hPY] at hcY
    have hsub : (PX.filter fun A => ∀ u ∈ A, ¬ adj v u) ×ˢ
        (PY.filter fun A => ∀ u ∈ A, ¬ adj v u)
        ⊆ (PX ×ˢ PY).filter fun p => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u := by
      intro p hp
      have hp' := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp'.1).1, (mem_filter.mp hp'.2).1⟩,
        (mem_filter.mp hp'.1).2, (mem_filter.mp hp'.2).2⟩
    have hcard := card_le_card hsub
    rw [card_product] at hcard
    calc 2 ^ (6 * ℓ) ≤ 2 ^ ((X'.filter fun u => ¬ adj v u).card
            + (Y'.filter fun u => ¬ adj v u).card + t0) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ t0 * (2 ^ (X'.filter fun u => ¬ adj v u).card
            * 2 ^ (Y'.filter fun u => ¬ adj v u).card) := by
          rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ t0 * ((2 * (PX.filter fun A => ∀ u ∈ A, ¬ adj v u).card)
            * (2 * (PY.filter fun A => ∀ u ∈ A, ¬ adj v u).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hcX hcY)
      _ = 2 ^ (t0 + 2) * ((PX.filter fun A => ∀ u ∈ A, ¬ adj v u).card
            * (PY.filter fun A => ∀ u ∈ A, ¬ adj v u).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  have hcomm : ∑ v ∈ Good,
      ((PX ×ˢ PY).filter fun p => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u).card
      = ∑ p ∈ PX ×ˢ PY,
        (Good.filter fun v => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u).card :=
    sum_card_filter_comm Good (PX ×ˢ PY)
      (fun v p => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u)
  have hsum : Good.card * 2 ^ (6 * ℓ) ≤ 2 ^ (t0 + 2) * ∑ p ∈ PX ×ˢ PY,
      (Good.filter fun v => (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u).card := by
    rw [← hcomm, mul_sum]
    calc Good.card * 2 ^ (6 * ℓ) = ∑ _v ∈ Good, 2 ^ (6 * ℓ) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hgoodv
  have hGpos : 0 < Good.card := by
    have : 0 < 4 ^ k := by positivity
    omega
  obtain ⟨p, hp, hpQ⟩ := exists_scaled (PX ×ˢ PY) _ (2 ^ (t0 + 2)) Good.card (2 ^ (6 * ℓ))
    hAdm (by positivity) hGpos hsum
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Good.filter fun v =>
      (∀ u ∈ p.1, ¬ adj v u) ∧ ∀ u ∈ p.2, ¬ adj v u := ⟨_, rfl⟩
  have hpQ' : Good.card ≤ 2 ^ (t0 + 2) * Q.card := by rw [hQ]; exact hpQ
  have hQW : Q ⊆ W := by rw [hQ]; exact (filter_subset _ _).trans hGW
  have hp1 : p.1 ∈ PX := (mem_product.mp hp).1
  have hp2 : p.2 ∈ PY := (mem_product.mp hp).2
  rw [hPX] at hp1
  rw [hPY] at hp2
  have hp1' := mem_filter.mp hp1
  have hp2' := mem_filter.mp hp2
  have hFcard : ((X' ∪ Y').image grp).card ≤ 6 * ℓ := by
    have h1 := card_image_le (s := X' ∪ Y') (f := grp)
    have h2 := card_union_le X' Y'
    omega
  have hnum := num2 hk hdk
  rw [← hℓ, ← ht0] at hnum
  have hQbig : (ℓ + 1 + ((X' ∪ Y').image grp).card) * 2 ^ k ≤ Q.card := by
    have h1 : (ℓ + 1 + ((X' ∪ Y').image grp).card) * 2 ^ k ≤ (7 * ℓ + 1) * 2 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (5 * 2 ^ (t0 + 2)) * ((7 * ℓ + 1) * 2 ^ k) ≤ (5 * 2 ^ (t0 + 2)) * Q.card := by
      calc (5 * 2 ^ (t0 + 2)) * ((7 * ℓ + 1) * 2 ^ k)
          = (5 * 2 ^ (t0 + 2) * (7 * ℓ + 1)) * 2 ^ k := by ring
        _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hnum
        _ = 4 ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 5 * Good.card := hGoodbig
        _ ≤ 5 * (2 ^ (t0 + 2) * Q.card) := Nat.mul_le_mul_left _ hpQ'
        _ = (5 * 2 ^ (t0 + 2)) * Q.card := by ring
    exact le_trans h1 (Nat.le_of_mul_le_mul_left h2 (by positivity))
  obtain ⟨S, hSQ, hSc, hSinj, hSF⟩ := greedy grp (2 ^ k) hBpos Q
    (fun g => le_trans (card_le_card (filter_subset_filter _ hQW)) (hgrp g)) (ℓ + 1) _ hQbig
  obtain ⟨A, hAsub, hAc⟩ := exists_subset_card_eq hp1'.2
  obtain ⟨A', hA'sub, hA'c⟩ := exists_subset_card_eq hp2'.2
  refine ⟨A, hAsub.trans (mem_powerset.mp hp1'.1), A', hA'sub.trans (mem_powerset.mp hp2'.1),
    S, hSQ.trans hQW, hAc, hA'c, hSc, hSinj, hSF, ?_⟩
  intro v hv
  have hvQ := hSQ hv
  rw [hQ] at hvQ
  have hvQ' := (mem_filter.mp hvQ).2
  exact ⟨fun u hu => hvQ'.1 u (hAsub hu), fun u hu => hvQ'.2 u (hA'sub hu)⟩

/-! ### The selection theorem -/

theorem exists_three_lists {α β : Type} [DecidableEq α] [DecidableEq β]
    (grp : α → β) (adj : α → α → Prop) [DecidableRel adj] (hsymm : ∀ a b, adj a b → adj b a)
    (W : Finset α) {k d ℓ : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2)
    (hℓ : ℓ = 16 * d * k)
    (hgrp : ∀ g, (W.filter fun v => grp v = g).card ≤ 2 ^ k)
    (hW : 5 * 4 ^ k ≤ 12 * W.card)
    (hP : 3 * (10 ^ 7 * d) * ((W ×ˢ W).filter fun p => adj p.1 p.2).card ≤ 56 * (4 ^ k) ^ 2) :
    ∃ (X Y Z : Fin ℓ → α) (s : α),
      (∀ i, X i ∈ W) ∧ (∀ i, Y i ∈ W) ∧ (∀ i, Z i ∈ W) ∧ s ∈ W ∧
      Function.Injective (fun i : (Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ) ⊕ Unit =>
        grp (Sum.elim (Sum.elim X (Sum.elim Y Z)) (fun _ => s) i)) ∧
      ∀ i j, ¬ adj (X i) (Y j) ∧ ¬ adj (X i) (Z j) ∧ ¬ adj (Y i) (Z j) := by
  subst hℓ
  obtain ⟨X', Y', hXW, hYW, hXc, hYc, hdeg, hXinj, hYinj, hXYg, hXYa⟩ :=
    stageA grp adj hsymm W hk hd hdk hgrp hW hP
  obtain ⟨A, hAX, A', hAY, S, hSW, hAc, hA'c, hSc, hSinj, hSF, hSadj⟩ :=
    stageB grp adj hsymm W hk hd hdk hgrp hW X' Y' hXc hYc hdeg
  obtain ⟨s, hs⟩ : S.Nonempty := card_pos.mp (by omega)
  have hZc : (S.erase s).card = 16 * d * k := by rw [card_erase_of_mem hs, hSc]; omega
  obtain ⟨X, hXA, hXi⟩ := exists_enum A hAc
  obtain ⟨Y, hYA, hYi⟩ := exists_enum A' hA'c
  obtain ⟨Z, hZS, hZi⟩ := exists_enum (S.erase s) hZc
  have hZS' : ∀ i, Z i ∈ S := fun i => mem_of_mem_erase (hZS i)
  have hgX : ∀ i, grp (X i) ∈ (X' ∪ Y').image grp := fun i =>
    mem_image_of_mem _ (mem_union_left _ (hAX (hXA i)))
  have hgY : ∀ i, grp (Y i) ∈ (X' ∪ Y').image grp := fun i =>
    mem_image_of_mem _ (mem_union_right _ (hAY (hYA i)))
  have key : ∀ u v, grp u ∈ (X' ∪ Y').image grp → v ∈ S → grp u ≠ grp v :=
    fun u v hu hv h => hSF v hv (h ▸ hu)
  refine ⟨X, Y, Z, s, fun i => hXW (hAX (hXA i)), fun i => hYW (hAY (hYA i)),
    fun i => hSW (hZS' i), hSW hs, ?_, ?_⟩
  · have hX1 : Function.Injective (grp ∘ X) := fun i j h =>
      hXi (hXinj (mem_coe.mpr (hAX (hXA i))) (mem_coe.mpr (hAX (hXA j))) h)
    have hY1 : Function.Injective (grp ∘ Y) := fun i j h =>
      hYi (hYinj (mem_coe.mpr (hAY (hYA i))) (mem_coe.mpr (hAY (hYA j))) h)
    have hZ1 : Function.Injective (grp ∘ Z) := fun i j h =>
      hZi (hSinj (mem_coe.mpr (hZS' i)) (mem_coe.mpr (hZS' j)) h)
    show Function.Injective (grp ∘ Sum.elim (Sum.elim X (Sum.elim Y Z)) (fun _ => s))
    rw [Sum.comp_elim, Sum.comp_elim, Sum.comp_elim]
    refine Function.Injective.sumElim
      (Function.Injective.sumElim hX1 (Function.Injective.sumElim hY1 hZ1 ?_) ?_)
      (Function.injective_of_subsingleton _) ?_
    · intro a b h
      exact key _ _ (hgY a) (hZS' b) h
    · rintro a (b | b) h
      · exact hXYg _ (hAX (hXA a)) _ (hAY (hYA b)) h
      · exact key _ _ (hgX a) (hZS' b) h
    · rintro (a | a | a) _ h
      · exact key _ _ (hgX a) hs h
      · exact key _ _ (hgY a) hs h
      · exact (mem_erase.mp (hZS a)).1 (hSinj (mem_coe.mpr (hZS' a)) (mem_coe.mpr hs) h)
  · intro i j
    exact ⟨hXYa _ (hAX (hXA i)) _ (hAY (hYA j)),
      fun h => (hSadj _ (hZS' j)).1 _ (hXA i) (hsymm _ _ h),
      fun h => (hSadj _ (hZS' j)).2 _ (hYA i) (hsymm _ _ h)⟩

end VectorScores
