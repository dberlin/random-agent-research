module

public import JointUniform

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z]

/-- An actual two-sided compression, measured in dimensions over the original field. -/
def Compression (T : J → V →ₗ[F] Z) (n : ℕ) : Prop :=
  ∃ (U : Submodule F V) (B : Submodule F Z), (∀ j, U.map (T j) ≤ B) ∧
    finrank F V - finrank F U + finrank F B = n

theorem exists_compression (T : J → V →ₗ[F] Z) : ∃ n, Compression T n := by
  exact ⟨_, ⊥, ⊥, fun j => by simp, rfl⟩

/-- Noncommutative rank in the compression formulation. -/
def ncRank (T : J → V →ₗ[F] Z) : ℕ := Nat.find (exists_compression T)

theorem ncRank_min (T : J → V →ₗ[F] Z) : IsLeast {n | Compression T n} (ncRank T) :=
  ⟨Nat.find_spec (exists_compression T), fun _ h => Nat.find_min' (exists_compression T) h⟩

variable [FiniteDimensional F V] [FiniteDimensional F Z]

omit [FiniteDimensional F Z] in
theorem ncRank_price (T : J → V →ₗ[F] Z) : Price T (finrank F V - ncRank T) := by
  intro U B sub
  have h : ncRank T ≤ finrank F V - finrank F U + finrank F B :=
    (ncRank_min T).2 ⟨U, B, sub, rfl⟩
  have := U.finrank_le
  omega

/-- Insert the zero operator as a new sample. For direction j interchange that
sample with j, leaving all other samples fixed. The extra kernel contributes
one whole copy of the input, while the extra image contributes nothing. -/
theorem extra_sample [Fintype J] (T : J → V →ₗ[F] Z) (e : ℕ) (price : Price T e)
    (tangent : ∀ i j, (LinearMap.ker (T i)).map (T j) ≤ LinearMap.range (T i)) :
    (Fintype.card J + 1) * (finrank F V - e) ≤
      2 * ∑ j, finrank F (LinearMap.range (T j)) := by
  let S : Option J → V →ₗ[F] Z := fun i => Option.elim i 0 T
  let K := fun i => LinearMap.ker (S i)
  let L := fun i => LinearMap.range (S i)
  have avg : (∑ i, finrank F (K i)) ≤ (∑ i, finrank F (L i)) + Fintype.card (Option J) * e := by
    apply average_bound_weak K L e
    intro N r U B hu hb tie
    apply price U B
    intro j
    apply carry_best K L N r U B hu hb tie (T j) (Equiv.swap none (some j))
    intro i
    cases i with
    | none =>
      rw [Equiv.swap_apply_left]
      exact fun _ ⟨v, _, hv⟩ => ⟨v, hv⟩
    | some i =>
      by_cases eq : i = j
      · subst i
        rw [Equiv.swap_apply_right]
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨0, (map_zero _).trans (LinearMap.mem_ker.mp hv).symm⟩
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using eq)]
        exact tangent i j
  have total : (∑ i, (finrank F (L i) + finrank F (K i))) =
      Fintype.card (Option J) * finrank F V := by
    simp only [K, L, LinearMap.finrank_range_add_finrank_ker, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib] at total
  have upper := Nat.add_le_add_left avg (∑ i, finrank F (L i))
  rw [total, ← add_assoc, ← two_mul, Fintype.card_option] at upper
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  have zero : L none = ⊥ := LinearMap.range_zero
  rw [Fintype.sum_option, zero, finrank_bot, Nat.zero_add] at upper
  exact upper

#check ncRank_min
#print axioms ncRank_min
#check ncRank_price
#print axioms ncRank_price
#check extra_sample
#print axioms extra_sample
end SliceCore.Block.JointKernel
