module

public import RankGraph
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Finset Module

variable {I E X F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Projecting just one factor onto a basis saves a full factor of the
extension degree. The other factor is multiplied by each basis element
*before* applying the chosen linear functional. -/
theorem Cost.project {T : (I → X) → K} {n : ℕ} (h : Cost T n) (φ : K →ₗ[F] F) :
    Cost (fun x => φ (T x)) (finrank F K * n) := by
  induction h with
  | zero => simp; exact Cost.zero
  | @term S f g hl hr hf hg =>
    let b := finBasis F K
    let A (j : Fin (finrank F K)) (x : I → X) := b.repr (f x) j
    let B (j : Fin (finrank F K)) (x : I → X) := φ (b j * g x)
    have aux (s : Finset (Fin (finrank F K))) :
        Cost (fun x => ∑ j ∈ s, A j x * B j x) s.card := by
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty,card_empty]; exact Cost.zero
      | @insert j s hj ih =>
        have ha : On S (A j) := fun x y e => by simp only [A,hf x y e]
        have hb : On Sᶜ (B j) := fun x y e => by simp only [B,hg x y e]
        simp only [sum_insert hj,card_insert_of_notMem hj,Nat.add_comm s.card]
        exact (Cost.term hl hr ha hb).add ih
    have e : (fun x => φ (f x * g x)) = (fun x => ∑ j, A j x * B j x) := by
      funext x
      have eq := congrArg (fun z => φ (z * g x)) (b.sum_repr (f x))
      simpa only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,A,B] using eq.symm
    rw [e,Nat.mul_one]
    exact (aux univ).mono (by simp)
  | add _ _ ih ig =>
    simp only [Pi.add_apply,map_add,Nat.mul_add]
    exact ih.add ig
  | mono _ le ih => exact ih.mono (Nat.mul_le_mul_left _ le)

/-- Choose a coordinate nonzero at one, then normalize. -/
theorem projection_one (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] :
    ∃ φ : K →ₗ[F] F, ∀ a : F, φ (algebraMap F K a) = a := by
  let b := finBasis F K
  have h : ∃ j, b.repr 1 j ≠ 0 := by
    by_contra! bad
    have eq := b.sum_repr (1 : K)
    simp [bad] at eq
  obtain ⟨j,hj⟩ := h
  let φ := (b.repr 1 j)⁻¹ • b.coord j
  have eq : φ (1 : K) = 1 := by
    change (b.repr 1 j)⁻¹ * b.repr 1 j = 1
    exact inv_mul_cancel₀ hj
  refine ⟨φ,fun a => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one,map_smul,eq,smul_eq_mul,mul_one]

theorem descend {l r : E → I} (T : (I → X) → F) {n : ℕ}
    (h : Completes l r (fun x => algebraMap F K (T x)) n) :
    Completes l r T (finrank F K * n) := by
  obtain ⟨U,hu,e⟩ := h
  obtain ⟨φ,he⟩ := projection_one F K
  exact ⟨_,hu.project φ,fun x hx => by rw [e x hx,he]⟩

end PartitionRank
end
