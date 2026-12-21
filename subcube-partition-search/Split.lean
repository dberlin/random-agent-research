import Mathlib
import Basic

/-!
# The split lemma

Let `c : ι → Term n` be a family of subcubes and `S` a finite set of indices such that every
point of the cube lies in exactly one cell `c j`, `j ∈ S`.  If `S` has `M ≥ 2` elements and
`0 < q ≤ 1` satisfies `q ^ (M - 1) ≤ 1 / M`, then some coordinate `i` has
`q ^ a_i + q ^ b_i ≤ 1`, where `a_i` (resp. `b_i`) is the number of cells requiring `false`
(resp. `true`) at `i`.

The proof is by contradiction with a product measure: if every coordinate fails, choose on each
coordinate a probability `w i β` for the value `β` which is strictly below
`q ^ (number of cells requiring the opposite value)`.  Every cell conflicts with each of the
other `M - 1` cells on some coordinate, so every cell has measure `< q ^ (M - 1) ≤ 1 / M`, and
the `M` cells cannot have total measure `1`.
-/

namespace SubcubeSearch

open scoped Classical

variable {n : ℕ} {ι : Type}

/-- The number of cells in `S` requiring the value `β` at coordinate `i`. -/
noncomputable def cnt (c : ι → Term n) (S : Finset ι) (i : Fin n) (β : Bool) : ℕ :=
  (S.filter (fun j => c j i = some β)).card

/-- Two distinct cells of a partition conflict on some coordinate fixed by both. -/
theorem exists_conflict (c : ι → Term n) (S : Finset ι)
    (hP : ∀ x, ∃! j, j ∈ S ∧ Sat x (c j)) {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hkj : k ≠ j) :
    ∃ i γ, c j i = some γ ∧ c k i = some (!γ) := by
  by_contra hcon
  push Not at hcon
  let x : Fin n → Bool := fun i => match c j i with
    | some γ => γ
    | none => (c k i).getD false
  have hxj : Sat x (c j) := by
    intro i b hb
    simp only [x, hb]
  have hxk : Sat x (c k) := by
    intro i b hb
    cases hji : c j i with
    | none => simp only [x, hji, hb, Option.getD_some]
    | some γ =>
      have h := hcon i γ hji
      simp only [x, hji]
      rw [hb] at h
      cases b <;> cases γ <;> simp_all
  obtain ⟨j0, _, huniq⟩ := hP x
  exact hkj ((huniq k ⟨hk, hxk⟩).trans (huniq j ⟨hj, hxj⟩).symm)

/-- The measure of a subcube under a product measure is the product of the weights of its
fixed coordinates. -/
theorem sum_cell (w : Fin n → Bool → ℝ) (hw : ∀ i, w i false + w i true = 1) (T : Term n) :
    ∑ x : Fin n → Bool, (if Sat x T then ∏ i, w i (x i) else 0) =
      ∏ i, (match T i with
        | none => 1
        | some γ => w i γ) := by
  have h1 : ∀ x : Fin n → Bool, (if Sat x T then ∏ i, w i (x i) else 0) =
      ∏ i, (if (∀ b, T i = some b → x i = b) then w i (x i) else 0) := by
    intro x
    by_cases hx : Sat x T
    · rw [ite_eq_left hx]
      apply Finset.prod_congr rfl
      intro i _
      rw [ite_eq_left (hx i)]
    · rw [ite_eq_right hx]
      unfold Sat at hx
      push Not at hx
      obtain ⟨i, b, hb, hne⟩ := hx
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ite_eq_right]
      intro h
      exact hne (h b hb)
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (β : Bool) => if (∀ b, T i = some b → β = b) then w i β else 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases hT : T i with
  | none =>
    simp only [reduceCtorEq, false_imp_iff, implies_true, ite_true]
    linarith [hw i]
  | some γ => cases γ <;> simp

/-- **Split lemma.** -/
theorem exists_split (c : ι → Term n) (S : Finset ι)
    (hP : ∀ x, ∃! j, j ∈ S ∧ Sat x (c j)) (hM : 2 ≤ S.card)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hqM : q ^ (S.card - 1) ≤ 1 / (S.card : ℝ)) :
    ∃ i : Fin n, q ^ cnt c S i false + q ^ cnt c S i true ≤ 1 := by
  by_contra hne
  push Not at hne
  -- the weights of the product measure
  let w : Fin n → Bool → ℝ := fun i β => (1 - q ^ cnt c S i β + q ^ cnt c S i (!β)) / 2
  have hA0 : ∀ i β, 0 < q ^ cnt c S i β := fun i β => pow_pos hq0 _
  have hA1 : ∀ i β, q ^ cnt c S i β ≤ 1 := fun i β => pow_le_one₀ hq0.le hq1
  have hw_sum : ∀ i, w i false + w i true = 1 := by
    intro i
    simp only [w, Bool.not_false, Bool.not_true]
    ring
  have hw_pos : ∀ i β, 0 < w i β := by
    intro i β
    have h1 := hA0 i (!β)
    have h2 := hA1 i β
    simp only [w]
    linarith
  have hw_lt : ∀ i β, w i β < q ^ cnt c S i (!β) := by
    intro i β
    have h := hne i
    simp only [w]
    cases β <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  -- total measure of the cells is one
  have hcover : ∑ j ∈ S, ∑ x : Fin n → Bool, (if Sat x (c j) then ∏ i, w i (x i) else 0) = 1 := by
    rw [Finset.sum_comm]
    have htot : ∑ x : Fin n → Bool, ∏ i, w i (x i) = 1 := by
      rw [← Fintype.prod_sum]
      apply Finset.prod_eq_one
      intro i _
      rw [Fintype.sum_bool]
      linarith [hw_sum i]
    rw [← htot]
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨j0, ⟨hj0S, hj0⟩, huniq⟩ := hP x
    rw [Finset.sum_eq_single j0]
    · rw [ite_eq_left hj0]
    · intro j hjS hjne
      rw [ite_eq_right]
      intro hs
      exact hjne (huniq j ⟨hjS, hs⟩)
    · intro h
      exact absurd hj0S h
  -- each cell has measure below `1 / M`
  have hbound : ∀ j ∈ S,
      ∑ x : Fin n → Bool, (if Sat x (c j) then ∏ i, w i (x i) else 0) < 1 / (S.card : ℝ) := by
    intro j hj
    rw [sum_cell w hw_sum (c j)]
    let E : Fin n → ℕ := fun i =>
      (S.filter (fun k => ∃ γ, c j i = some γ ∧ c k i = some (!γ))).card
    have hE : ∀ i γ, c j i = some γ → E i = cnt c S i (!γ) := by
      intro i γ h
      simp only [E, cnt, h, Option.some.injEq, exists_eq_left']
    have hfac : ∀ i, (match c j i with
        | none => (1 : ℝ)
        | some γ => w i γ) ≤ q ^ E i := by
      intro i
      cases hT : c j i with
      | none =>
        have : E i = 0 := by simp [E, hT]
        simp [this]
      | some γ =>
        rw [hE i γ hT]
        exact (hw_lt i γ).le
    have hfac_pos : ∀ i, 0 < (match c j i with
        | none => (1 : ℝ)
        | some γ => w i γ) := by
      intro i
      cases hT : c j i with
      | none => exact one_pos
      | some γ => exact hw_pos i γ
    obtain ⟨k, hkS, hkj⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) j
    obtain ⟨i0, γ0, hj0, hk0⟩ := exists_conflict c S hP hj hkS hkj
    have hstrict : (match c j i0 with
        | none => (1 : ℝ)
        | some γ => w i0 γ) < q ^ E i0 := by
      rw [hE i0 γ0 hj0, hj0]
      exact hw_lt i0 γ0
    have hsumE : S.card - 1 ≤ ∑ i, E i := by
      have h1 : ∑ i, E i = ∑ k ∈ S, ∑ i : Fin n,
          if (∃ γ, c j i = some γ ∧ c k i = some (!γ)) then 1 else 0 := by
        simp only [E, Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      have h2 : (S.erase j).card ≤ ∑ k ∈ S.erase j, ∑ i : Fin n,
          if (∃ γ, c j i = some γ ∧ c k i = some (!γ)) then 1 else 0 := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
        obtain ⟨i, γ, h1, h2⟩ := exists_conflict c S hP hj hkS hkj
        calc 1 = if (∃ γ, c j i = some γ ∧ c k i = some (!γ)) then 1 else 0 := by
              rw [ite_eq_left ⟨γ, h1, h2⟩]
          _ ≤ _ := Finset.single_le_sum
              (f := fun i => if (∃ γ, c j i = some γ ∧ c k i = some (!γ)) then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [Finset.card_erase_of_mem hj] at h2
      exact h2.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset j S))
    calc ∏ i, (match c j i with
          | none => (1 : ℝ)
          | some γ => w i γ) < ∏ i, q ^ E i :=
          Finset.prod_lt_prod₀ (fun i _ => hfac_pos i) (fun i _ => hfac i)
            ⟨i0, Finset.mem_univ _, hstrict⟩
      _ = q ^ ∑ i, E i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ q ^ (S.card - 1) := pow_le_pow_of_le_one hq0.le hq1 hsumE
      _ ≤ 1 / (S.card : ℝ) := hqM
  have hlt : ∑ j ∈ S, ∑ x : Fin n → Bool, (if Sat x (c j) then ∏ i, w i (x i) else 0) <
      ∑ _j ∈ S, 1 / (S.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hbound
  rw [hcover, Finset.sum_const, nsmul_eq_mul] at hlt
  have hS0 : (S.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    exact ne_of_gt this
  have : (S.card : ℝ) * (1 / (S.card : ℝ)) = 1 := by field_simp
  linarith

end SubcubeSearch
