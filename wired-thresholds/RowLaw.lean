import Basic

/-!
# Simultaneously balanced rows

Use disjoint blocks of twelve, each split into four triples. In each triple
we will omit one position and toggle the other two together. For a binary
character, at least one of the three omissions makes this toggle invisible.
Thus each character has at least one good pattern out of 81 on *every*
block. Counting assignments of patterns replaces sampling a permutation.
-/

namespace WiredThresholds
open Finset
open scoped BigOperators
noncomputable section

/-- Weight in the target cyclic group. -/
def weight {X : Type} [Fintype X] (x : X → ZMod 2) : ZMod 5 := ∑ i, (x i).val

abbrev Pattern := Fin 4 → Fin 3

/-- Every request specifies one acceptable pattern per block. One layout
hits all requests, even when different requests need different blocks. -/
theorem tuple_layout {M : Type} [Fintype M] {J : ℕ}
    (good : M → Fin J → Pattern) (h : Fintype.card M * 80 ^ J < 81 ^ J) :
    ∃ layout : Fin J → Pattern, ∀ m, ∃ i, layout i = good m i := by
  classical
  have hc : Fintype.card Pattern = 81 := by simp [Pattern]
  have hc' (p : Pattern) : Fintype.card {x : Pattern // x ≠ p} = 80 := by
    rw [Fintype.card_subtype_compl (fun x => x = p)]
    simp [hc]
  by_contra! hn
  choose miss hmiss using hn
  let pack (a : Fin J → Pattern) : Σ m : M, ∀ i, {x : Pattern // x ≠ good m i} :=
    ⟨miss a, fun i => ⟨a i, hmiss a i⟩⟩
  have hinj : Function.Injective pack := by
    let unpack (p : Σ m : M, ∀ i, {x : Pattern // x ≠ good m i}) : Fin J → Pattern :=
      fun i => (p.2 i).val
    exact Function.LeftInverse.injective (g := unpack) (fun _ => rfl)
  have hcpack := Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_pi_const, hc, Fintype.card_sigma] at hcpack
  simp only [Fintype.card_pi, hc', prod_const, card_univ, Fintype.card_fin, sum_const,
    smul_eq_mul] at hcpack
  exact h.not_ge hcpack

section Layout
variable {X : Type} [Fintype X] [DecidableEq X] {J : ℕ}

abbrev Block (J : ℕ) := Fin J × Fin 4 × Fin 3

private def toggle (e : Block J ↪ X) (i : Fin J) (j : Fin 4) (c : Fin 3) : X → ZMod 2 :=
  ∑ k : Fin 3, if k = c then 0 else Pi.single (e (i,j,k)) 1

private def piece (e : Block J ↪ X) (i : Fin J) (p : Pattern) (z : ZMod 5) : X → ZMod 2 :=
  ∑ j : Fin 4, if j.val < z.val then toggle e i j (p j) else 0

private def encode (e : Block J ↪ X) (a : Fin J → Pattern) (u : Fin J → ZMod 5) : X → ZMod 2 :=
  ∑ i, piece e i (a i) (u i)

omit [Fintype X] in
private lemma encode_at (e : Block J ↪ X) (a : Fin J → Pattern) (u : Fin J → ZMod 5)
    (i : Fin J) (j : Fin 4) (k : Fin 3) :
    encode e a u (e (i,j,k)) = if j.val < (u i).val ∧ k ≠ a i j then 1 else 0 := by
  simp [encode, piece, toggle, e.injective.eq_iff, ite_apply, Pi.single_apply, ite_and]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · split
      · rw [sum_eq_single k]
        · simp
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      · rfl
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private lemma piece_weight (p : Pattern) (z : ZMod 5) :
    (∑ j : Fin 4, ∑ k : Fin 3,
      (((if j.val < z.val ∧ k ≠ p j then 1 else 0 : ZMod 2)).val : ZMod 5)) = 2 * z := by
  have pair (j : Fin 4) : (∑ k : Fin 3,
      (((if j.val < z.val ∧ k ≠ p j then 1 else 0 : ZMod 2)).val : ZMod 5)) =
      if j.val < z.val then 2 else 0 := by
    by_cases h : j.val < z.val
    · simp only [h, true_and, ite_true]
      generalize p j = c
      fin_cases c <;> decide
    · simp [h]
  simp_rw [pair]
  fin_cases z <;> decide

private lemma encode_weight (e : Block J ↪ X) (a : Fin J → Pattern) (u : Fin J → ZMod 5) :
    weight (encode e a u) = 2 * ∑ i, u i := by
  unfold weight
  rw [← sum_subset (subset_univ (univ.image e)) ?_, sum_image e.injective.injOn,
    Fintype.sum_prod_type, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [encode_at]
    exact piece_weight _ _
  · intro x _ hx
    simp only [mem_image, mem_univ, true_and, not_exists] at hx
    have hx' (i : Block J) : x ≠ e i := Ne.symm (hx i)
    simp [encode, piece, toggle, hx', ite_apply]

omit [Fintype X] [DecidableEq X] in
private lemma pair_neutral (χ : AddChar (X → ZMod 2) ℂ) (x y z : X → ZMod 2) :
    χ (y + z) = 1 ∨ χ (x + z) = 1 ∨ χ (x + y) = 1 := by
  have sq (w : X → ZMod 2) : χ w = 1 ∨ χ w = -1 := by
    have hw : w + w = 0 := by
      ext i
      exact (show ∀ v : ZMod 2, v + v = 0 by decide) (w i)
    apply sq_eq_one_iff.mp
    rw [pow_two, ← χ.map_add_eq_mul, hw, χ.map_zero_eq_one]
  simp only [χ.map_add_eq_mul]
  rcases sq x with h|h <;> rcases sq y with g|g <;> rcases sq z with f|f <;> simp [h,g,f]

omit [Fintype X] in
private lemma good_pattern (χ : AddChar (X → ZMod 2) ℂ) (e : Block J ↪ X) (i : Fin J) :
    ∃ p : Pattern, ∀ z, χ (piece e i p z) = 1 := by
  have neutral (j : Fin 4) : ∃ c, χ (toggle e i j c) = 1 := by
    let v (k : Fin 3) : X → ZMod 2 := Pi.single (e (i,j,k)) 1
    rcases pair_neutral χ (v 0) (v 1) (v 2) with h | h | h
    · exact ⟨0, by simpa [toggle, Fin.sum_univ_succ, v] using h⟩
    · exact ⟨1, by simpa [toggle, Fin.sum_univ_succ, v] using h⟩
    · exact ⟨2, by simpa [toggle, Fin.sum_univ_succ, v] using h⟩
  choose p hp using neutral
  refine ⟨p, fun z => ?_⟩
  unfold piece
  induction (univ : Finset (Fin 4)) using Finset.induction_on with
  | empty => rw [sum_empty, χ.map_zero_eq_one]
  | @insert j s hj ih =>
    rw [sum_insert hj, χ.map_add_eq_mul, ih, mul_one]
    split <;> first | exact hp j | exact χ.map_zero_eq_one

omit [Fintype X] in
private lemma ignore_piece (e : Block J ↪ X) (a : Fin J → Pattern) (i : Fin J)
    (χ : AddChar (X → ZMod 2) ℂ) (hi : ∀ z, χ (piece e i (a i) z) = 1)
    (u : Fin J → ZMod 5) (δ : ZMod 5) :
    χ (encode e a (u + Pi.single i δ)) = χ (encode e a u) := by
  have eq (v : Fin J → ZMod 5) : χ (encode e a v) =
      χ (∑ l ∈ univ.erase i, piece e l (a l) (v l)) := by
    rw [encode, ← add_sum_erase _ _ (mem_univ i), χ.map_add_eq_mul, hi, one_mul]
  rw [eq, eq]
  apply congrArg χ
  refine sum_congr rfl fun l hl => ?_
  simp [(mem_erase.mp hl).1]

private lemma complex_balance (j i : Fin J) (r s : ZMod 5) (term : (Fin J → ZMod 5) → ℂ)
    (ignored : ∀ u δ, term (u + Pi.single i δ) = term u) :
    (𝔼 u, term (axisLaw j r u)) = 𝔼 u, term (axisLaw j s u) := by
  have equal (g : ℂ → ℝ) :
      (𝔼 u, g (term (axisLaw j r u))) = 𝔼 u, g (term (axisLaw j s u)) := by
    simpa only [Fintype.sum_unique] using axisLaw_balance j r s
      (fun (_ : Unit) u => g (term u)) (fun _ => ⟨i, fun u δ => congrArg g (ignored u δ)⟩)
  apply Complex.ext
  · rw [Complex.re_expect, Complex.re_expect]
    exact equal Complex.re
  · rw [Complex.im_expect, Complex.im_expect]
    exact equal Complex.im
/-- One common sampler for all requested characters and all residues. -/
theorem balanced_characters {M : Type} [Fintype M] (χ : M → AddChar (X → ZMod 2) ℂ)
    (hJ : 0 < J) (hk : J * 12 ≤ Fintype.card X) (h : Fintype.card M * 80 ^ J < 81 ^ J) :
    ∃ sample : ZMod 5 → (Fin J → ZMod 5) → X → ZMod 2,
      (∀ r u, weight (sample r u) = r) ∧
      ∀ r s m, (𝔼 u, χ m (sample r u)) = 𝔼 u, χ m (sample s u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Block J) (β := X)
    (by simpa [Block, Fintype.card_prod] using hk)
  choose good hg using fun m i => good_pattern (χ m) e i
  obtain ⟨a, ha⟩ := tuple_layout good h
  let j : Fin J := ⟨0, hJ⟩
  refine ⟨fun r u => encode e a (axisLaw j r u), fun r u => ?_, fun r s m => ?_⟩
  · rw [encode_weight, axisLaw_residue]
  obtain ⟨i, hi⟩ := ha m
  apply complex_balance j i r s (fun u => χ m (encode e a u))
  apply ignore_piece
  rw [hi]
  exact hg m i

end Layout

/-- A light score is any sum of real functions of small binary sketches.
Fourier expansion needs only one family of characters for all columns. -/
theorem balanced_light {X Y I : Type} [Fintype X] [Fintype I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    (P : ∀ i, (X → ZMod 2) →+ V i) (f : ∀ i, Y → V i → ℝ)
    {J : ℕ} (hJ : 0 < J) (hk : J * 12 ≤ Fintype.card X)
    (h : (∑ i, Fintype.card (V i)) * 80 ^ J < 81 ^ J) :
    ∃ sample : ZMod 5 → (Fin J → ZMod 5) → X → ZMod 2,
      (∀ r u, weight (sample r u) = r) ∧
      ∀ r s y, (𝔼 u, ∑ i, f i y (P i (sample r u))) =
        𝔼 u, ∑ i, f i y (P i (sample s u)) := by
  classical
  let M := Σ i, AddChar (V i) ℂ
  let χ (m : M) := m.2.compAddMonoidHom (P m.1)
  have hc : Fintype.card M * 80 ^ J < 81 ^ J := by
    simpa only [M, Fintype.card_sigma, AddChar.card_eq] using h
  obtain ⟨sample, hw, hm⟩ := balanced_characters χ hJ hk hc
  refine ⟨sample, hw, fun r s y => ?_⟩
  rw [expect_sum_comm, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  apply Complex.ofReal_injective
  let F (y : Y) (z : V i) : ℂ := f i y z
  have expand (t : ZMod 5) : ((𝔼 u, f i y (P i (sample t u))) : ℂ) =
      ∑ c : AddChar (V i) ℂ, coeff F c y * (𝔼 u, χ ⟨i,c⟩ (sample t u)) := by
    simp_rw [mul_expect]
    rw [← expect_sum_comm]
    exact expect_congr rfl fun u _ => (residue_inversion F y (P i (sample t u))).symm
  rw [Complex.ofReal_expect, Complex.ofReal_expect, expand, expand]
  exact sum_congr rfl fun c _ => congrArg (coeff F c y * ·) (hm r s ⟨i,c⟩)
end
end WiredThresholds
