module

public import NumericWinner

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Multi.TM Multi.Hard.LogRows

lemma polynomial_count (K j : ℕ) : count K j ≤ (dyadic j).n^(4+128*K) := by
  rw [count,dyadic_size,← pow_mul,mul_comm (j+3),add_mul,mul_assoc 128]
  apply Nat.pow_le_pow_right (by decide)
  unfold LogRows.order reads
  omega

/-- Uniform polynomial-time selection and table generation, with costs
    relative to any clock parameter in which the actual graph size is
    polynomial. Only the logarithmic size index has to be computed. -/
theorem polynomial_table {g f : List Bool → List Bool} {K : ℕ}
    {X : Type} {m j : X → ℕ} {Γ : X → Store}
    (index : U m Γ j) (size : Bound m (fun x => (dyadic (j x)).n))
    (hg : Prints g) (hf : Prints f) (width : ∀ x, Short g K (j x)) :
    C m Γ (fun x => f (adjacency (j x) (chooseOdd g K (j x)))) := by
  have pay : Bound m (fun x => count K (j x)) :=
    (size.comp (.pow .arg (4+128*K))).mono fun x => polynomial_count K (j x)
  have exp : U m Γ (fun x => j x + 2) := index.op (U.const 2) .add
  have switches : U m Γ (fun x => (dyadic (j x)).b) := by
    have room : Bound m (fun x => 2^(j x+2)) := size.mono (by
      intro x
      rw [dyadic_size]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    exact (power_word exp room).congr fun x => (dyadic_bits (j x)).symm
  have vertices : U m Γ (fun x => (dyadic (j x)).n) := by
    refine ((U.const 2).op switches .mul).congr ?_
    intro x
    change 2 * (dyadic (j x)).b = (dyadic (j x)).n
    rw [(dyadic (j x)).n_eq, dyadic_chain, Nat.add_zero]
  have bits : U m Γ (fun x => reads K (j x)) :=
    (U.const 64).op ((U.const K).op (index.op (U.const 3) .add) .mul) .mul
  have degree : U m Γ (fun x => LogRows.order K (j x)) :=
    (exp.op (bits.op (U.const 1) .add) .add).op (U.const 1) .add
  have total : U m Γ (fun x => count K (j x)) := power_word (degree.op degree .add) pay
  exact compose hf (selected_matrix g K (j:=j) switches vertices degree total hg width)

end Multi.Hard.Numeric
