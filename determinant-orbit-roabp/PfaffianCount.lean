module

public import Mathlib

@[expose] public section

/-!
# Combinatorial lemmas for the Pfaffian part

* `card_states`: the row-order program for the Pfaffian has, after `k` complete rows, one
  register for each set `S ⊆ {k+1, …, n}` of already covered later vertices with `|S| ≤ k` and
  `|S| ≡ k (mod 2)`; their number is `D n k = ∑_{t ≤ k, t ≡ k} binom (n-k) t`.
* `choose_le_D`, `D_le_two_pow`: `binom (n-k) k ≤ D n k ≤ 2^(n-k)`.
* `D_ten`: the values `D 10 k`, `k = 0, …, 9`, checked by `decide`.
* `disjoint_eq_sum_downset`: on a deletion-closed family (a downset) `𝒟` of finite sets, the
  disjointness matrix factors as `[X ∩ Y = ∅] = ∑_{T ∈ 𝒟} [T ⊆ X] (-1)^|T| [T ⊆ Y]`; this is the
  identity behind the paired-rim minor (Lemma 31 of the paper).  `single_pair_block` records that
  without deletion closure the block can vanish.
* `IsShifted`, `dense_iff`: shifted graphs, and the fact that a shifted graph contains the clique
  on `{1, …, L}` as soon as it contains the edge `(L-1, L)`.
-/

namespace DetOrbit

open Finset

/-- Register count of the row-order program after `k` rows. -/
def D (n k : ℕ) : ℕ := ∑ t ∈ range (k + 1), if t % 2 = k % 2 then (n - k).choose t else 0

/-- **Register count.**  The sets `S ⊆ {k+1, …, n}` with `|S| ≤ k` and `|S| ≡ k (mod 2)` number
`D n k`. -/
theorem card_states (n k : ℕ) :
    ((Icc (k + 1) n).powerset.filter fun S => S.card ≤ k ∧ S.card % 2 = k % 2).card = D n k := by
  classical
  rw [card_filter]
  have h := sum_powerset_apply_card
    (fun m => if m ≤ k ∧ m % 2 = k % 2 then (1 : ℕ) else 0) (x := Icc (k + 1) n)
  rw [h, Nat.card_Icc, show n + 1 - (k + 1) = n - k by omega]
  unfold D
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  -- both sides are sums of `binom (n-k) t` over `t ≤ k`, `t ≡ k`, extended by zeros
  have key : ∀ M, M = n - k →
      ∑ t ∈ range (M + 1), (if t ≤ k ∧ t % 2 = k % 2 then (n - k).choose t else 0) =
        ∑ t ∈ range (k + 1), (if t % 2 = k % 2 then (n - k).choose t else 0) := by
    intro M hM
    have hz : ∀ t, k < t ∨ n - k < t →
        (if t ≤ k ∧ t % 2 = k % 2 then (n - k).choose t else 0) = 0 := by
      intro t ht
      split_ifs with h
      · rcases ht with ht | ht
        · omega
        · exact Nat.choose_eq_zero_of_lt ht
      · rfl
    have hz' : ∀ t, n - k < t → (if t % 2 = k % 2 then (n - k).choose t else 0) = 0 := by
      intro t ht
      split_ifs
      · exact Nat.choose_eq_zero_of_lt ht
      · rfl
    rcases le_total M k with hMk | hkM
    · -- `n - k ≤ M ≤ k`
      have hnk : n - k ≤ M := by omega
      rw [← sum_range_add_sum_Ico _ (by omega : M + 1 ≤ k + 1)]
      rw [sum_eq_zero (s := Ico (M + 1) (k + 1)) (fun t ht => hz' t (by simp at ht; omega)),
        add_zero]
      refine sum_congr rfl fun t ht => ?_
      simp at ht
      have : t ≤ k := by omega
      simp [this]
    · rw [← sum_range_add_sum_Ico _ (by omega : k + 1 ≤ M + 1)]
      rw [sum_eq_zero (s := Ico (k + 1) (M + 1)) (fun t ht => hz t (by simp at ht; omega)),
        add_zero]
      refine sum_congr rfl fun t ht => ?_
      simp at ht
      have : t ≤ k := by omega
      simp [this]
  exact key (n - k) rfl

/-- The minor at a row boundary has size `binom (n-k) k ≤ D n k`. -/
theorem choose_le_D (n k : ℕ) : (n - k).choose k ≤ D n k := by
  unfold D
  have : (if k % 2 = k % 2 then (n - k).choose k else 0) = (n - k).choose k := by simp
  rw [← this]
  exact single_le_sum (f := fun t => if t % 2 = k % 2 then (n - k).choose t else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))

/-- `D n k ≤ 2^(n-k)`. -/
theorem D_le_two_pow (n k : ℕ) : D n k ≤ 2 ^ (n - k) := by
  unfold D
  calc ∑ t ∈ range (k + 1), (if t % 2 = k % 2 then (n - k).choose t else 0)
      ≤ ∑ t ∈ range (k + 1), (n - k).choose t := sum_le_sum fun t _ => by split_ifs <;> simp
    _ ≤ ∑ t ∈ range (n - k + 1), (n - k).choose t := by
        rcases le_total (k + 1) (n - k + 1) with h | h
        · exact sum_le_sum_of_subset (range_subset_range.mpr h)
        · rw [← sum_range_add_sum_Ico _ h]
          rw [sum_eq_zero (s := Ico (n - k + 1) (k + 1))
            (fun t ht => Nat.choose_eq_zero_of_lt (by simp at ht; omega)), add_zero]
    _ = 2 ^ (n - k) := Nat.sum_range_choose (n - k)

/-- The register counts for `n = 10` at the ten row boundaries (kernel computation). -/
theorem D_ten : (List.range 10).map (D 10) = [1, 9, 29, 42, 31, 16, 8, 4, 2, 1] := by
  decide

/-- **Disjointness on a downset.**  If `𝒟` is closed under taking subsets and `X ∈ 𝒟`, then
`[X ∩ Y = ∅] = ∑_{T ∈ 𝒟} [T ⊆ X] (-1)^|T| [T ⊆ Y]`. -/
theorem disjoint_eq_sum_downset {α : Type*} [DecidableEq α] (𝒟 : Finset (Finset α))
    (hD : ∀ X ∈ 𝒟, ∀ T ⊆ X, T ∈ 𝒟) {X : Finset α} (hX : X ∈ 𝒟) (Y : Finset α) :
    (if Disjoint X Y then (1 : ℤ) else 0) =
      ∑ T ∈ 𝒟, (if T ⊆ X then 1 else 0) * (-1) ^ T.card * (if T ⊆ Y then 1 else 0) := by
  have h1 : ∀ T ∈ 𝒟, (if T ⊆ X then (1 : ℤ) else 0) * (-1) ^ T.card * (if T ⊆ Y then 1 else 0) =
      if T ⊆ X ∩ Y then (-1) ^ T.card else 0 := by
    intro T _
    by_cases hx : T ⊆ X <;> by_cases hy : T ⊆ Y <;> simp [hx, hy, subset_inter_iff]
  rw [sum_congr rfl h1, ← sum_filter]
  have h2 : 𝒟.filter (fun T => T ⊆ X ∩ Y) = (X ∩ Y).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hD X hX T (h.trans inter_subset_left), h⟩⟩
  rw [h2, sum_powerset_neg_one_pow_card]
  exact if_congr disjoint_iff_inter_eq_empty rfl rfl

/-- Without deletion closure the block can vanish: for the family `{T}` with `T` nonempty, the
disjointness matrix is the `1 × 1` zero matrix. -/
theorem single_pair_block {α : Type*} [DecidableEq α] {T : Finset α} (hT : T.Nonempty) :
    (if Disjoint T T then (1 : ℤ) else 0) = 0 := by
  simp [disjoint_self, hT.ne_empty]

/-- Shifted graphs on `{1, …, n}`: edges `(a, b)` with `a < b`, closed under decreasing either
endpoint. -/
def IsShifted (G : Finset (ℕ × ℕ)) : Prop :=
  ∀ a b, (a, b) ∈ G → ∀ a' b', 1 ≤ a' → a' ≤ a → b' ≤ b → a' < b' → (a', b') ∈ G

/-- A shifted graph contains the clique on `{1, …, L}` iff it contains the edge `(L-1, L)`. -/
theorem dense_iff {G : Finset (ℕ × ℕ)} (hG : IsShifted G) {L : ℕ} (hL : 2 ≤ L) :
    (∀ a b, 1 ≤ a → a < b → b ≤ L → (a, b) ∈ G) ↔ (L - 1, L) ∈ G := by
  constructor
  · intro h
    exact h _ _ (by omega) (by omega) le_rfl
  · intro h a b ha hab hb
    exact hG _ _ h a b ha (by omega) hb hab

end DetOrbit
