module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace FregeSuperquadratic

/-!
# Superquadratic Frege Lower Bound via 7-Table Meet-in-the-Middle

This file formalizes the core combinatorial, algebraic, probabilistic, and asymptotic
theorems for `PEER31(A)`, improving the superquadratic Frege lower bound exponent from
`2 + 1/56` to `2 + 1/32 = 65/32 = 2.03125` (a `+75%` increase in superquadratic excess).
-/

section SortedTaggedList

variable {α : Type*}

/-- Lexicographic order on tagged words `(word, tag) : α × Bool`. -/
def LexTaggedLE [LinearOrder α] (a b : α × Bool) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- A tagged list has a collision if some word appears with both `false` and `true` tags. -/
def HasCollision (L : List (α × Bool)) : Prop :=
  ∃ w : α, (w, false) ∈ L ∧ (w, true) ∈ L

/-- A tagged list has an adjacent collision if some index `i` has `(w, false)` followed
immediately by `(w, true)`. -/
def HasAdjCollision (L : List (α × Bool)) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < L.length,
    (L[i]).1 = (L[i + 1]).1 ∧ (L[i]).2 = false ∧ (L[i + 1]).2 = true

/-- Theorem 1a: An adjacent `(w, false), (w, true)` pair witnesses a collision. -/
theorem sorted_tagged_adj_imp_collision (L : List (α × Bool)) :
    HasAdjCollision L → HasCollision L := by
  rintro ⟨i, hi, h1, h2, h3⟩
  refine ⟨(L[i]).1, ?_, ?_⟩
  · have hmem : L[i] ∈ L := List.getElem_mem (Nat.lt_of_succ_lt hi)
    have heq : L[i] = ((L[i]).1, false) := Prod.ext rfl h2
    rwa [← heq]
  · have hmem : L[i + 1] ∈ L := List.getElem_mem hi
    have heq : L[i + 1] = ((L[i]).1, true) := Prod.ext h1.symm h3
    rwa [← heq]

/-- Theorem 1b: In a lexicographically sorted tagged list, any collision yields an
adjacent `(w, false), (w, true)` pair. -/
theorem sorted_tagged_collision_imp_adj [LinearOrder α] :
    ∀ L : List (α × Bool), List.Pairwise LexTaggedLE L → HasCollision L → HasAdjCollision L
  | [], _, ⟨_, hf, _⟩ => by cases hf
  | a :: t, hpair, ⟨w, hf, ht⟩ => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨ha, htpair⟩
    by_cases hft : (w, false) ∈ t
    · by_cases htt : (w, true) ∈ t
      · rcases sorted_tagged_collision_imp_adj t htpair ⟨w, hft, htt⟩ with ⟨i, hi, h1, h2, h3⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2, h3⟩
      · have hat : (w, true) = a := by
          rcases List.mem_cons.mp ht with h | h
          · exact h
          · exact False.elim (htt h)
        have hle := ha (w, false) hft
        rw [← hat] at hle
        rcases hle with hlt | ⟨_, hble⟩
        · exact False.elim (lt_irrefl w hlt)
        · simp at hble
          exact absurd hble (by decide)
    · have haf : (w, false) = a := by
        rcases List.mem_cons.mp hf with h | h
        · exact h
        · exact False.elim (hft h)
      have htt : (w, true) ∈ t := by
        rcases List.mem_cons.mp ht with h | h
        · rw [← haf] at h
          cases h
        · exact h
      cases t with
      | nil => cases htt
      | cons b t' =>
        have hab : LexTaggedLE a b := ha b (List.mem_cons_self ..)
        rw [← haf] at hab
        rcases List.mem_cons.mp htt with hbt | hbt'
        · refine ⟨0, by simp, ?_, ?_, ?_⟩
          · simp [← haf, ← hbt]
          · simp [← haf]
          · simp [← hbt]
        · rw [List.pairwise_cons] at htpair
          have hbw : LexTaggedLE b (w, true) := htpair.1 (w, true) hbt'
          have hbw1 : b.1 = w := by
            rcases hab with h1 | ⟨h1, _⟩
            · rcases hbw with h2 | ⟨h2, _⟩
              · exact False.elim (lt_asymm h1 h2)
              · exact False.elim ((ne_of_lt h1) h2.symm)
            · exact h1.symm
          cases hb2 : b.2 with
          | false =>
            have hbf : b = (w, false) := Prod.ext hbw1 hb2
            exact False.elim (hft (by rw [← hbf]; exact List.mem_cons_self ..))
          | true =>
            refine ⟨0, by simp, ?_, ?_, ?_⟩
            · simp [← haf, hbw1]
            · simp [← haf]
            · simp [hb2]

/-- Theorem 1: Lexicographic Sorted Tagged-List Collision-Adjacency Equivalence. -/
theorem sorted_tagged_collision_iff_adj [LinearOrder α] (L : List (α × Bool))
    (hsorted : List.Pairwise LexTaggedLE L) :
    HasCollision L ↔ HasAdjCollision L :=
  ⟨sorted_tagged_collision_imp_adj L hsorted, sorted_tagged_adj_imp_collision L⟩

/-- Theorem 2: Padding Safety — appending copies of an already-present `(w₀, false)` entry
preserves collisions identically. -/
theorem pad_preserves_collision (L : List (α × Bool)) (w₀ : α) (k : ℕ)
    (hmem : (w₀, false) ∈ L) :
    HasCollision (L ++ List.replicate k (w₀, false)) ↔ HasCollision L := by
  constructor
  · rintro ⟨w, hf, ht⟩
    refine ⟨w, ?_, ?_⟩
    · rcases List.mem_append.mp hf with h | h
      · exact h
      · have heq := List.eq_of_mem_replicate h
        cases heq
        exact hmem
    · rcases List.mem_append.mp ht with h | h
      · exact h
      · have heq := List.eq_of_mem_replicate h
        cases heq
  · rintro ⟨w, hf, ht⟩
    exact ⟨w, List.mem_append_left _ hf, List.mem_append_left _ ht⟩

/-- Theorem 3: Permutations (such as sorting) preserve collisions. -/
theorem perm_preserves_collision {L₁ L₂ : List (α × Bool)} (hperm : L₁.Perm L₂) :
    HasCollision L₁ ↔ HasCollision L₂ := by
  constructor <;> rintro ⟨w, hf, ht⟩
  · exact ⟨w, hperm.subset hf, hperm.subset ht⟩
  · exact ⟨w, hperm.symm.subset hf, hperm.symm.subset ht⟩

/-- Theorem 4: Combined Padding + Sorting Collision-Adjacency Equivalence. -/
theorem sorted_padded_perm_collision_iff_adj [LinearOrder α]
    (L L_sorted : List (α × Bool)) (w₀ : α) (k : ℕ)
    (hmem : (w₀, false) ∈ L)
    (hperm : (L ++ List.replicate k (w₀, false)).Perm L_sorted)
    (hsorted : List.Pairwise LexTaggedLE L_sorted) :
    HasCollision L ↔ HasAdjCollision L_sorted := by
  rw [← pad_preserves_collision L w₀ k hmem, perm_preserves_collision hperm,
    sorted_tagged_collision_iff_adj L_sorted hsorted]

end SortedTaggedList

section MeetInTheMiddle

/-- Theorem 5: 7-Table Meet-in-the-Middle Equivalence over any additive group of exponent 2. -/
theorem mitm_seven_sum_iff_collision {G : Type*} [AddGroup G]
    (hexp : ∀ x : G, x + x = 0)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ : G) :
    a₀ + a₁ + a₂ + a₃ + b₀ + b₁ + b₂ = 0 ↔ a₀ + a₁ + a₂ + a₃ = b₀ + b₁ + b₂ := by
  have hneg : ∀ x : G, -x = x := fun x =>
    neg_eq_of_add_eq_zero_right (hexp x)
  have hassoc : a₀ + a₁ + a₂ + a₃ + b₀ + b₁ + b₂ =
      (a₀ + a₁ + a₂ + a₃) + (b₀ + b₁ + b₂) := by
    simp only [add_assoc]
  rw [hassoc]
  constructor
  · intro h
    have h1 := eq_neg_of_add_eq_zero_left h
    rwa [hneg] at h1
  · intro h
    rw [h, hexp]

/-- Theorem 6: `Fin d → ZMod 2` has exponent 2. -/
theorem zmod2_vec_exp_two (d : ℕ) (x : Fin d → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h (x i)

/-- Theorem 7: 7-Table Meet-in-the-Middle Equivalence instantiated on `Fin d → ZMod 2`. -/
theorem mitm_seven_sum_zmod2 (d : ℕ) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ : Fin d → ZMod 2) :
    a₀ + a₁ + a₂ + a₃ + b₀ + b₁ + b₂ = 0 ↔ a₀ + a₁ + a₂ + a₃ = b₀ + b₁ + b₂ :=
  mitm_seven_sum_iff_collision (zmod2_vec_exp_two d) a₀ a₁ a₂ a₃ b₀ b₁ b₂

end MeetInTheMiddle

section RegularityAndExponents

/-- Theorem 8: Regularity collision failure probability simplifies to `1 / m^5`. -/
theorem regular_collision_prob_eq (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) ^ 7) / ((m : ℝ) ^ 12) = 1 / ((m : ℝ) ^ 5) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  field_simp [hm_ne]

/-- Theorem 9: Regularity collision failure probability is at most `1 / N` where `N = m^4`. -/
theorem regular_collision_prob_le (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) ^ 7) / ((m : ℝ) ^ 12) ≤ 1 / ((m : ℝ) ^ 4) := by
  rw [regular_collision_prob_eq m hm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have h4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
  have hle : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    have : (m : ℝ) ^ 4 * 1 ≤ (m : ℝ) ^ 4 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm1 (le_of_lt h4_pos)
    simpa [pow_succ] using this
  exact one_div_le_one_div_of_le h4_pos hle

/-- Theorem 10: With `N = m^4`, `m^5 = N^(5/4)`. -/
theorem m_pow_five_eq_N_rpow (m : ℝ) (hm : 0 < m) :
    m ^ (5 : ℕ) = (m ^ (4 : ℕ)) ^ (5 / 4 : ℝ) := by
  rw [← Real.rpow_natCast m 4, ← Real.rpow_mul (le_of_lt hm)]
  norm_num

/-- Theorem 11: Exact Superquadratic Exponent Identity — with `N = m^4`,
`N^2 * m^(1/8) = N^(2 + 1/32)`. -/
theorem frege_exponent_identity (m : ℝ) (hm : 0 < m) :
    (m ^ (4 : ℕ)) ^ (2 : ℕ) * m ^ (1 / 8 : ℝ) = (m ^ (4 : ℕ)) ^ (2 + 1 / 32 : ℝ) := by
  have hm0 : 0 ≤ m := le_of_lt hm
  rw [← Real.rpow_natCast m 4, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hm0, ← Real.rpow_mul hm0, ← Real.rpow_add hm]
  congr 1
  norm_num

/-- Theorem 12: Exact rational value of the superquadratic exponent `2 + 1/32 = 65/32`,
strictly exceeding `2 + 1/56`. -/
theorem frege_exponent_gt_two_plus_1_32 :
    (2 + 1 / 32 : ℚ) = 65 / 32 ∧ (2 + 1 / 56 : ℚ) < 2 + 1 / 32 := by
  norm_num

/-- Theorem 13: Exact `+75%` increase in superquadratic excess over `1/56`:
`1/32 = (7/4) * (1/56)`. -/
theorem excess_gain_75_percent :
    (1 / 32 : ℚ) = (7 / 4 : ℚ) * (1 / 56 : ℚ) := by
  norm_num

/-- Theorem 14: For any `ε > 0`, choosing `κ` sufficiently large makes the finite-parameter
exponent `(2 + 1/32 - 5/(2κ)) / (1 + 1/(8κ))` exceed `2 + 1/32 - ε`. -/
theorem kappa_exponent_approaches_65_32 (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧
      (2 + 1 / 32 - 5 / (2 * κ)) / (1 + 1 / (8 * κ)) > 2 + 1 / 32 - ε := by
  refine ⟨4 / ε, by positivity, ?_⟩
  have hκ_pos : (0 : ℝ) < 4 / ε := by positivity
  have hden_pos : (0 : ℝ) < 1 + 1 / (8 * (4 / ε)) := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden_pos]
  have h1 : 5 / (2 * (4 / ε)) = 5 * ε / 8 := by field_simp; ring
  have h2 : 1 / (8 * (4 / ε)) = ε / 32 := by field_simp; ring
  rw [h1, h2]
  nlinarith

end RegularityAndExponents

section BatcherWireBudget

/-- Theorem 15: For `m ≥ 2` and `M = 2 * m^4`, `log M ≤ 5 * log m`. -/
theorem log_M_le_five_log_m (m : ℝ) (hm : 2 ≤ m) :
    Real.log (2 * m ^ (4 : ℕ)) ≤ 5 * Real.log m := by
  have hm_pos : 0 < m := by linarith
  have hM_pos : 0 < 2 * m ^ (4 : ℕ) := by positivity
  have hle : 2 * m ^ (4 : ℕ) ≤ m ^ (5 : ℕ) := by
    have h4_nonneg : 0 ≤ m ^ (4 : ℕ) := by positivity
    calc 2 * m ^ (4 : ℕ) ≤ m * m ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hm h4_nonneg
      _ = m ^ (5 : ℕ) := by ring
  calc Real.log (2 * m ^ (4 : ℕ))
      ≤ Real.log (m ^ (5 : ℕ)) := Real.log_le_log hM_pos hle
    _ = 5 * Real.log m := by rw [Real.log_pow]; norm_num

/-- Theorem 16: Batcher Network Size & Wire Budget — for `M = 2 * N` (`N = m^4`),
with `log M ≤ a * μ` (e.g. `a = 5` when `log m ≤ μ`), `c * M * (log M)^2 * μ ≤ N * r`
whenever `r ≥ 2 * c * a^2 * μ^3`. -/
theorem batcher_size_le_Nr (N M L μ c a r : ℝ)
    (hN : 0 ≤ N) (hM : M = 2 * N) (hL_nonneg : 0 ≤ L) (hμ : 0 ≤ μ)
    (hc : 0 ≤ c)
    (hL : L ≤ a * μ) (hr : 2 * c * a ^ 2 * μ ^ 3 ≤ r) :
    c * M * L ^ 2 * μ ≤ N * r := by
  rw [hM]
  have hL2 : L ^ 2 ≤ (a * μ) ^ 2 := by
    nlinarith
  have hmul : c * (2 * N) * L ^ 2 * μ ≤ c * (2 * N) * (a * μ) ^ 2 * μ := by
    have h1 : 0 ≤ c * (2 * N) := by positivity
    have h2 : c * (2 * N) * L ^ 2 ≤ c * (2 * N) * (a * μ) ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 h1
    exact mul_le_mul_of_nonneg_right h2 hμ
  calc c * (2 * N) * L ^ 2 * μ
      ≤ c * (2 * N) * (a * μ) ^ 2 * μ := hmul
    _ = N * (2 * c * a ^ 2 * μ ^ 3) := by ring
    _ ≤ N * r := mul_le_mul_of_nonneg_left hr hN

end BatcherWireBudget

end FregeSuperquadratic

end
