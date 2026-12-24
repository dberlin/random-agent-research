module

public import JointRows
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule
local notation "K" => ZMod 2

private theorem slots (m e : ℕ) :
    let h := min m (e+1)
    let k := groundCount m e
    h ≤ k ∧ 2^k - 2^h ≤ m - h ∧ (0 < m - h → 0 < k) := by
  dsimp only [groundCount]
  split
  · rw [min_eq_left (by omega : m ≤ e+1)]
    omega
  · rw [min_eq_right (by omega : e+1 ≤ m)]
    have p : 0 < (2:ℕ)^(e+1) := pow_pos (by decide) _
    have low : 2^(e+1) ≤ 2^(e+1) + (m-e) - 1 := by omega
    have hi := Nat.pow_log_le_self 2 (show 2^(e+1) + (m-e) - 1 ≠ 0 by omega)
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) low
    omega

/-- Put all forms outside the common subspace on separate lines. Extra
lines use an arbitrary nonzero form, never a zero row. -/
private theorem fill_lines {k n : ℕ} (D : Submodule K (Fin k → K))
    (room : 2^k - 2^finrank K D ≤ n) (pos : 0 < n → 0 < k) :
    ∃ v : Fin n → Fin k → K, (∀ i, v i ≠ 0) ∧ ∀ u ∉ D, ∃ i, v i = u := by
  let A := {u : Fin k → K // u ∉ D}
  have count : Fintype.card A ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_subtype_compl (· ∈ D), Fintype.card_fin]
    rw [Module.card_eq_pow_finrank («K» := K) (V := D), Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    exact room
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le count
  let f : A → Fin k → K := Subtype.val
  let pad : Fin n → Fin k → K := fun _ _ => 1
  refine ⟨Function.extend j f pad, ?_, fun u hu => ⟨j ⟨u,hu⟩, j.injective.extend_apply f pad _⟩⟩
  intro i
  by_cases h : ∃ a, j a = i
  · obtain ⟨a,rfl⟩ := h
    rw [j.injective.extend_apply]
    exact fun eq => a.property (eq.symm ▸ D.zero_mem : f a ∈ D)
  · rw [Function.extend_apply' _ _ _ h]
    exact fun eq => one_ne_zero (congrFun eq ⟨0,pos (Fin.pos i)⟩)

/-- The ground-field count is attained at every dimension and slack, with
exactly `groundCount m e` input coordinates. -/
theorem binary_ground_sharp (m e : ℕ) :
    let k := groundCount m e
    ∃ (a : ℕ) (W : Submodule K (Fin a → Fin k → K)),
      a = m - min m (e+1) + 1 ∧ (0 < m → 0 < k) ∧ finrank K W = m ∧
      (∀ U : Submodule K (Fin a → K),
        finrank K (W ⊓ cylinders U ⊥ : Submodule K (Fin a → Fin k → K)) ≤ finrank K U + e) ∧
      HasTests W 0 k ∧ ∀ t, HasTests W 0 t → k ≤ t := by
  intro k
  let h := min m (e+1)
  let n := m - h
  obtain ⟨hk,room,pos⟩ := slots m e
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank
    (show h ≤ finrank K (Fin k → K) by rw [finrank_pi, Fintype.card_fin]; exact hk)
  let D := span K (Set.range b)
  have dim : finrank K D = h := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
  obtain ⟨v,nz,all⟩ := fill_lines (n := n) D (by rw [dim]; exact room) pos
  let S : Fin (n+1) → Submodule K (Fin k → K) := Fin.cons D (fun i => span K {v i})
  have succ (i : Fin n) : S i.succ = span K {v i} := by simp [S]
  have line (i : Fin n) : finrank K (S i.succ) = 1 := by
    rw [succ]
    exact finrank_span_singleton (nz i)
  have total : finrank K (rowProduct S) = m := by
    rw [rowProduct_dim, Fin.sum_univ_succ]
    simp only [line, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    change finrank K D + n = m
    rw [dim, Nat.add_sub_of_le (min_le_left _ _)]
  have price (U : Submodule K (Fin (n+1) → K)) :
      finrank K (rowProduct S ⊓ cylinders U ⊥ : Submodule K (Fin (n+1) → Fin k → K)) ≤
        finrank K U + e := by
    refine (rowProduct_price S U).trans (Nat.add_le_add_left ?_ _)
    rw [Fin.sum_univ_succ]
    simp only [line, Nat.sub_self, Finset.sum_const_zero, Nat.add_zero]
    change finrank K D - 1 ≤ e
    rw [dim]
    unfold h
    omega
  have cover (u : Fin k → K) : ∃ i, u ∈ S i := by
    by_cases hu : u ∈ D
    · exact ⟨0,hu⟩
    obtain ⟨i,rfl⟩ := all u hu
    refine ⟨i.succ, ?_⟩
    rw [succ]
    exact subset_span (Set.mem_singleton _)
  refine ⟨n+1,rowProduct S,rfl,?_,total,price,?_,fun t ht => ?_⟩
  · intro hm
    exact lt_of_lt_of_le (lt_min hm (Nat.zero_lt_succ e)) hk
  · have upper := sharp_ground_columns _ e price
    rw [total] at upper
    exact upper
  · simpa only [Fintype.card_fin] using rowProduct_necessary S cover ht

#check binary_ground_sharp
#print axioms binary_ground_sharp
end SliceCore.Block.JointKernel
