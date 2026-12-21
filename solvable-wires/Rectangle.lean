-- Copied from the companion project `depth-three-wires/Rectangle.lean` (same repository).
import Mathlib

/-!
# Large rectangles carry many labels; diagonal matrices over a finite ring

Sections 4 and 5 of the paper, in a purely combinatorial form.
-/

namespace DepthThree

/-- The column label: for each index `i`, the parity of `∑ⱼ s i j ∧ t i j`. -/
def label {k q : ℕ} (s t : Fin k → Fin q → Bool) : Fin k → Bool :=
  fun i => decide (Odd (Finset.univ.filter (fun j => s i j = true ∧ t i j = true)).card)

/-- Number of subsets of `Fin k` with at most `a` elements. -/
def smallSets (k a : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ a)).card

/-! ### Signs and characters -/

/-- The sign `(-1)^b` of a boolean, as an integer. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The character `χ_S(y) = ∏_{i ∈ S} (-1)^{y i}`. -/
def chi {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Bool) : ℤ := ∏ i ∈ S, sgn (y i)

lemma abs_chi {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Bool) : |chi S y| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  simp [abs_sgn]

lemma sgn_label {k q : ℕ} (s t : Fin k → Fin q → Bool) (i : Fin k) :
    sgn (label s t i) = ∏ j, sgn (s i j && t i j) := by
  have h : ∀ j, sgn (s i j && t i j) = if (s i j = true ∧ t i j = true) then (-1 : ℤ) else 1 := by
    intro j
    cases s i j <;> cases t i j <;> simp [sgn]
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold label sgn
  by_cases hodd : Odd (Finset.univ.filter (fun j => s i j = true ∧ t i j = true)).card
  · simp [hodd, hodd.neg_one_pow]
  · simp [hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]

/-- Orthogonality of characters: `∑_S χ_S(y) χ_S(z) = 2^k [y = z]`. -/
lemma sum_chi_mul_chi {k : ℕ} (y z : Fin k → Bool) :
    ∑ S : Finset (Fin k), chi S y * chi S z = if y = z then 2 ^ k else 0 := by
  have h : ∑ S : Finset (Fin k), chi S y * chi S z =
      ∏ i : Fin k, (1 + sgn (y i) * sgn (z i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    unfold chi
    rw [Finset.prod_mul_distrib]
  rw [h]
  split_ifs with hyz
  · subst hyz
    simp only [sgn_mul_self]
    norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyz
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    revert hi
    cases y i <;> cases z i <;> simp [sgn]

/-- Summing a product of two characters of labels over all row inputs. -/
lemma sum_chi_label {k q : ℕ} (S : Finset (Fin k)) (t t' : Fin k → Fin q → Bool) :
    ∑ s : Fin k → Fin q → Bool, chi S (label s t) * chi S (label s t') =
      if (∀ i ∈ S, t i = t' i) then 2 ^ (q * k) else 0 := by
  classical
  let h : Fin k → Fin q → Bool → ℤ := fun i j b =>
    if i ∈ S then sgn (b && t i j) * sgn (b && t' i j) else 1
  have h1 : ∀ s : Fin k → Fin q → Bool,
      chi S (label s t) * chi S (label s t') = ∏ i, ∏ j, h i j (s i j) := by
    intro s
    unfold chi
    rw [← Finset.prod_mul_distrib, ← Fintype.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [h, hi, ite_true]
      rw [sgn_label, sgn_label, ← Finset.prod_mul_distrib]
    · simp [h, hi]
  simp only [h1]
  rw [← Fintype.prod_sum (fun i (r : Fin q → Bool) => ∏ j, h i j (r j))]
  have h2 : ∀ i, ∑ r : Fin q → Bool, ∏ j, h i j (r j) = ∏ j, ∑ b : Bool, h i j b := by
    intro i
    rw [Fintype.prod_sum]
  simp only [h2]
  have h3 : ∀ i j, ∑ b : Bool, h i j b =
      if i ∈ S then (if t i j = t' i j then 2 else 0) else 2 := by
    intro i j
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [h, hi, ite_true]
      cases t i j <;> cases t' i j <;> simp [sgn]
    · simp [h, hi]
  simp only [h3]
  split_ifs with hag
  · have : ∀ i j, (if i ∈ S then (if t i j = t' i j then (2 : ℤ) else 0) else 2) = 2 := by
      intro i j
      by_cases hi : i ∈ S
      · simp [hi, hag i hi]
      · simp [hi]
    simp only [this]
    simp [pow_mul]
  · push Not at hag
    obtain ⟨i, hi, hne⟩ := hag
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hi, hj]

/-- Number of `t'` agreeing with `t` on all rows in `S`. -/
lemma card_agree {k q : ℕ} (S : Finset (Fin k)) (t : Fin k → Fin q → Bool) :
    ((Finset.univ : Finset (Fin k → Fin q → Bool)).filter
      (fun t' => ∀ i ∈ S, t i = t' i)).card = 2 ^ (q * (k - S.card)) := by
  classical
  rw [Finset.card_filter]
  have h1 : ∀ t' : Fin k → Fin q → Bool,
      (if (∀ i ∈ S, t i = t' i) then 1 else 0 : ℕ) =
        ∏ i, (if (i ∈ S → t i = t' i) then 1 else 0 : ℕ) := by
    intro t'
    rw [Fintype.prod_boole]
    by_cases hh : ∀ i ∈ S, t i = t' i <;> simp [hh]
  simp only [h1]
  rw [← Fintype.prod_sum (fun i (r : Fin q → Bool) => (if (i ∈ S → t i = r) then 1 else 0 : ℕ))]
  have h2 : ∀ i, ∑ r : Fin q → Bool, (if (i ∈ S → t i = r) then 1 else 0 : ℕ) =
      if i ∈ S then 1 else 2 ^ q := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← pow_mul]
  congr 1
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

lemma pow_arith (q' k c : ℕ) (hc : c ≤ k) :
    (2 : ℤ) ^ (2 * q' * (k - c)) * 4 ^ (q' * c) = 2 ^ (2 * q' * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_sub_cancel_left, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Lindsey's lemma for the character `χ_S` of the label map. -/
lemma lindsey {k q' : ℕ} (S : Finset (Fin k)) (A B : Finset (Fin k → Fin (2 * q') → Bool)) :
    (∑ s ∈ A, ∑ t ∈ B, chi S (label s t)) ^ 2 * 4 ^ (q' * S.card) ≤
      (A.card : ℤ) * B.card * 4 ^ (2 * q' * k) := by
  classical
  have h1 : (∑ s ∈ A, ∑ t ∈ B, chi S (label s t)) ^ 2 ≤
      (A.card : ℤ) * ∑ s ∈ A, (∑ t ∈ B, chi S (label s t)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ s ∈ A, (∑ t ∈ B, chi S (label s t)) ^ 2 ≤
      ∑ s : Fin k → Fin (2 * q') → Bool, (∑ t ∈ B, chi S (label s t)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ s : Fin k → Fin (2 * q') → Bool, (∑ t ∈ B, chi S (label s t)) ^ 2 =
      ∑ t ∈ B, ∑ t' ∈ B, ∑ s : Fin k → Fin (2 * q') → Bool,
        chi S (label s t) * chi S (label s t') := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
  have h4 : ∑ t ∈ B, ∑ t' ∈ B, ∑ s : Fin k → Fin (2 * q') → Bool,
        chi S (label s t) * chi S (label s t') ≤
      (B.card : ℤ) * (2 ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k)) := by
    have h5 : ∀ t ∈ B, ∑ t' ∈ B, ∑ s : Fin k → Fin (2 * q') → Bool,
        chi S (label s t) * chi S (label s t') ≤
        (2 : ℤ) ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k) := by
      intro t _
      simp only [sum_chi_label]
      calc ∑ t' ∈ B, (if (∀ i ∈ S, t i = t' i) then (2 : ℤ) ^ (2 * q' * k) else 0)
          ≤ ∑ t' : Fin k → Fin (2 * q') → Bool,
              (if (∀ i ∈ S, t i = t' i) then (2 : ℤ) ^ (2 * q' * k) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
            intro t' _ _
            split_ifs
            · positivity
            · exact le_refl _
        _ = (2 : ℤ) ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k) := by
            rw [← Finset.sum_filter, Finset.sum_const, card_agree, nsmul_eq_mul]
            push_cast
            rfl
    calc ∑ t ∈ B, ∑ t' ∈ B, ∑ s : Fin k → Fin (2 * q') → Bool,
          chi S (label s t) * chi S (label s t')
        ≤ ∑ _t ∈ B, (2 : ℤ) ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k) :=
          Finset.sum_le_sum h5
      _ = (B.card : ℤ) * (2 ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSk : S.card ≤ k := by simpa using Finset.card_le_univ S
  have h6 : (2 : ℤ) ^ (2 * q' * k) * 2 ^ (2 * q' * k) = 4 ^ (2 * q' * k) := by
    rw [← mul_pow]; norm_num
  have hA : (0 : ℤ) ≤ A.card := Nat.cast_nonneg _
  have h4pos : (0 : ℤ) ≤ 4 ^ (q' * S.card) := by positivity
  calc (∑ s ∈ A, ∑ t ∈ B, chi S (label s t)) ^ 2 * 4 ^ (q' * S.card)
      ≤ ((A.card : ℤ) * ((B.card : ℤ) * (2 ^ (2 * q' * (k - S.card)) * 2 ^ (2 * q' * k)))) *
          4 ^ (q' * S.card) := by
        apply mul_le_mul_of_nonneg_right _ h4pos
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA)
        exact h2.trans (h3.le.trans h4)
    _ = (A.card : ℤ) * B.card * ((2 : ℤ) ^ (2 * q' * (k - S.card)) * 4 ^ (q' * S.card) *
          2 ^ (2 * q' * k)) := by ring
    _ = (A.card : ℤ) * B.card * 4 ^ (2 * q' * k) := by
        rw [pow_arith q' k S.card hSk, h6]

/-- A rectangle `A × B` that is large (relative to `M`) attains many labels. -/
theorem rectangle_labels {k q' a M : ℕ} (A B : Finset (Fin k → Fin (2 * q') → Bool))
    (hAB : 4 ^ (2 * q' * k) ≤ A.card * B.card * M ^ 2) (hM1 : 1 ≤ M)
    (hM : M * 2 ^ k ≤ 2 ^ (q' * (a + 1))) :
    2 ^ k ≤ (smallSets k a + 1) * ((A ×ˢ B).image (fun p => label p.1 p.2)).card := by
  classical
  set P : ℕ := A.card * B.card with hP
  have hPpos : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · rw [h0, zero_mul] at hAB
      have : 0 < 4 ^ (2 * q' * k) := by positivity
      omega
    · exact hpos
  have hcardAB : (A ×ˢ B).card = P := Finset.card_product A B
  let T : Finset (Fin k) → ℤ := fun S => ∑ p ∈ A ×ˢ B, chi S (label p.1 p.2)
  -- trivial bound
  have hTtriv : ∀ S, |T S| ≤ (P : ℤ) := by
    intro S
    calc |T S| ≤ ∑ p ∈ A ×ˢ B, |chi S (label p.1 p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ = (P : ℤ) := by simp [abs_chi, hcardAB]
  -- bound for large sets
  have hTlarge : ∀ S : Finset (Fin k), a < S.card → |T S| * 2 ^ k ≤ (P : ℤ) := by
    intro S hS
    have hT : T S = ∑ s ∈ A, ∑ t ∈ B, chi S (label s t) := Finset.sum_product _ _ _
    have hL := lindsey S A B
    rw [← hT] at hL
    have hAB' : (4 : ℤ) ^ (2 * q' * k) ≤ (P : ℤ) * (M : ℤ) ^ 2 := by exact_mod_cast hAB
    have hP0 : (0 : ℤ) ≤ P := Nat.cast_nonneg _
    have hM0 : (0 : ℤ) < M := by exact_mod_cast hM1
    have hsq : (|T S| * 2 ^ (q' * S.card)) ^ 2 ≤ ((P : ℤ) * M) ^ 2 := by
      have e1 : (|T S| * 2 ^ (q' * S.card)) ^ 2 = T S ^ 2 * 4 ^ (q' * S.card) := by
        rw [mul_pow, sq_abs, ← pow_mul, mul_comm (q' * S.card) 2, pow_mul]
        norm_num
      rw [e1]
      calc T S ^ 2 * 4 ^ (q' * S.card) ≤ (A.card : ℤ) * B.card * 4 ^ (2 * q' * k) := hL
        _ = (P : ℤ) * 4 ^ (2 * q' * k) := by rw [hP]; push_cast; ring
        _ ≤ (P : ℤ) * ((P : ℤ) * (M : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hAB' hP0
        _ = ((P : ℤ) * M) ^ 2 := by ring
    have hle : |T S| * 2 ^ (q' * S.card) ≤ (P : ℤ) * M := by
      have := abs_le_of_sq_le_sq hsq (mul_nonneg hP0 hM0.le)
      rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))] at this
    have hM' : (M : ℤ) * 2 ^ k ≤ 2 ^ (q' * S.card) := by
      have h1 : M * 2 ^ k ≤ 2 ^ (q' * S.card) :=
        hM.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hS))
      exact_mod_cast h1
    have h2 : |T S| * 2 ^ k * M ≤ (P : ℤ) * M := by
      calc |T S| * 2 ^ k * M = |T S| * ((M : ℤ) * 2 ^ k) := by ring
        _ ≤ |T S| * 2 ^ (q' * S.card) := mul_le_mul_of_nonneg_left hM' (abs_nonneg _)
        _ ≤ (P : ℤ) * M := hle
    exact le_of_mul_le_mul_right h2 hM0
  -- point bound
  have hpoint : ∀ z : Fin k → Bool,
      (2 : ℤ) ^ k * (((A ×ˢ B).filter (fun p => label p.1 p.2 = z)).card : ℤ) =
        ∑ S : Finset (Fin k), chi S z * T S := by
    intro z
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ p : (Fin k → Fin (2 * q') → Bool) × (Fin k → Fin (2 * q') → Bool),
        ∑ S : Finset (Fin k), chi S z * chi S (label p.1 p.2) =
          if label p.1 p.2 = z then 2 ^ k else 0 := by
      intro p
      rw [sum_chi_mul_chi]
      simp only [eq_comm]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : ∀ z : Fin k → Bool,
      2 ^ k * ((A ×ˢ B).filter (fun p => label p.1 p.2 = z)).card ≤ (smallSets k a + 1) * P := by
    intro z
    have h2k : (0 : ℤ) < 2 ^ k := by positivity
    have hP0 : (0 : ℤ) ≤ P := Nat.cast_nonneg _
    have hterm : ∀ S : Finset (Fin k), (2 : ℤ) ^ k * (chi S z * T S) ≤
        if S.card ≤ a then (2 : ℤ) ^ k * P else P := by
      intro S
      have h1 : chi S z * T S ≤ |T S| := by
        calc chi S z * T S ≤ |chi S z * T S| := le_abs_self _
          _ = |T S| := by rw [abs_mul, abs_chi, one_mul]
      split_ifs with hS
      · exact mul_le_mul_of_nonneg_left (h1.trans (hTtriv S)) h2k.le
      · have h3 := hTlarge S (by omega)
        calc (2 : ℤ) ^ k * (chi S z * T S) ≤ 2 ^ k * |T S| :=
              mul_le_mul_of_nonneg_left h1 h2k.le
          _ = |T S| * 2 ^ k := mul_comm _ _
          _ ≤ P := h3
    have hmain : (2 : ℤ) ^ k * ((2 : ℤ) ^ k *
        (((A ×ˢ B).filter (fun p => label p.1 p.2 = z)).card : ℤ)) ≤
        (2 : ℤ) ^ k * (((smallSets k a : ℤ) + 1) * P) := by
      rw [hpoint z, Finset.mul_sum]
      calc ∑ S : Finset (Fin k), (2 : ℤ) ^ k * (chi S z * T S)
          ≤ ∑ S : Finset (Fin k), (if S.card ≤ a then (2 : ℤ) ^ k * P else P) :=
            Finset.sum_le_sum (fun S _ => hterm S)
        _ = (smallSets k a : ℤ) * ((2 : ℤ) ^ k * P) +
            (((Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ S.card ≤ a)).card : ℤ)
              * P := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            rfl
        _ ≤ (smallSets k a : ℤ) * ((2 : ℤ) ^ k * P) + (2 : ℤ) ^ k * P := by
            have hc : (((Finset.univ : Finset (Finset (Fin k))).filter
                (fun S => ¬ S.card ≤ a)).card : ℤ) ≤ (2 : ℤ) ^ k := by
              have : ((Finset.univ : Finset (Finset (Fin k))).filter
                  (fun S => ¬ S.card ≤ a)).card ≤ 2 ^ k := by
                calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_filter_le _ _
                  _ = 2 ^ k := by simp
              exact_mod_cast this
            have := mul_le_mul_of_nonneg_right hc hP0
            linarith
        _ = (2 : ℤ) ^ k * (((smallSets k a : ℤ) + 1) * P) := by ring
    have := le_of_mul_le_mul_left hmain h2k
    exact_mod_cast this
  -- sum over the image
  have hsumP : P = ∑ z ∈ (A ×ˢ B).image (fun p => label p.1 p.2),
      ((A ×ˢ B).filter (fun p => label p.1 p.2 = z)).card := by
    rw [← hcardAB]
    exact Finset.card_eq_sum_card_image _ _
  have hfinal : 2 ^ k * P ≤
      (smallSets k a + 1) * ((A ×ˢ B).image (fun p => label p.1 p.2)).card * P := by
    calc 2 ^ k * P = ∑ z ∈ (A ×ˢ B).image (fun p => label p.1 p.2),
          2 ^ k * ((A ×ˢ B).filter (fun p => label p.1 p.2 = z)).card := by
          rw [← Finset.mul_sum, ← hsumP]
      _ ≤ ∑ _z ∈ (A ×ˢ B).image (fun p => label p.1 p.2), (smallSets k a + 1) * P :=
          Finset.sum_le_sum (fun z _ => hcount z)
      _ = (smallSets k a + 1) * ((A ×ˢ B).image (fun p => label p.1 p.2)).card * P := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_right hfinal hPpos

/-- Elementary bound on the number of small sets. -/
theorem smallSets_bound (k : ℕ) : 3 ^ k * smallSets k (k / 4) ≤ 3 ^ (k / 4) * 4 ^ k := by
  unfold smallSets
  have h4 : ∑ S : Finset (Fin k), (1 : ℕ) ^ S.card * 3 ^ (Fintype.card (Fin k) - S.card) =
      (1 + 3) ^ Fintype.card (Fin k) := Fintype.sum_pow_mul_eq_add_pow (Fin k) 1 3
  simp only [Fintype.card_fin, one_pow, one_mul] at h4
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ k / 4), 3 ^ k * 1
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ k / 4),
          3 ^ (k / 4) * 3 ^ (k - S.card) := by
        apply Finset.sum_le_sum
        intro S hS
        have hS' : S.card ≤ k / 4 := (Finset.mem_filter.mp hS).2
        rw [mul_one, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ S : Finset (Fin k), 3 ^ (k / 4) * 3 ^ (k - S.card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 3 ^ (k / 4) * 4 ^ k := by rw [← Finset.mul_sum, h4]

/-- A matrix over a finite commutative ring that is a sum of `|I|` outer products, vanishes off
the diagonal and is nonzero on the diagonal, has at most `|I| log₂ |R|` rows. -/
theorem diagonal_bound {X I R : Type} [Fintype X] [Fintype I] [CommRing R] [Fintype R]
    (u v : I → X → R)
    (hoff : ∀ x y, x ≠ y → ∑ i, u i x * v i y = 0)
    (hdiag : ∀ x, ∑ i, u i x * v i x ≠ 0) :
    2 ^ Fintype.card X ≤ Fintype.card R ^ Fintype.card I := by
  classical
  let Φ : (X → Bool) → (I → R) := fun β i => ∑ y, (if β y then (1 : R) else 0) * v i y
  have key : ∀ β x, ∑ i, u i x * Φ β i =
      (if β x then (1 : R) else 0) * ∑ i, u i x * v i x := by
    intro β x
    simp only [Φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ i, u i x * ((if β y then (1 : R) else 0) * v i y) =
        (if β y then (1 : R) else 0) * ∑ i, u i x * v i y := by
      intro y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [h1]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
    · intro y _ hy
      rw [hoff x y (Ne.symm hy), mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hinj : Function.Injective Φ := by
    intro β β' h
    funext x
    have h1 := key β x
    have h2 := key β' x
    rw [h, h2] at h1
    have hd := hdiag x
    cases hb : β x <;> cases hb' : β' x
    · rfl
    · rw [hb, hb'] at h1
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, zero_mul] at h1
      exact absurd h1 hd
    · rw [hb, hb'] at h1
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, zero_mul] at h1
      exact absurd h1.symm hd
    · rfl
  have hcard := Fintype.card_le_of_injective Φ hinj
  simpa [Fintype.card_fun, Fintype.card_bool] using hcard

end DepthThree
