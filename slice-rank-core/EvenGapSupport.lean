module
public import EvenGapParity
@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.EvenGap
open Classical Module Submodule
variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

/-- Integrating between slopes one and the generator count charges the
unused input and output dimensions separately. -/
theorem support_bound [Nonempty I] (T : I → V →ₗ[F] Z) (e : ℕ) (price : Price T e)
    (tangent : ∀ i j, (LinearMap.ker (T i)).map (T j) ≤ LinearMap.range (T i)) :
    ∃ (W : Submodule F V) (B : Submodule F Z), (∀ i, W.map (T i) ≤ ⊥) ∧
      (∀ i, (⊤ : Submodule F V).map (T i) ≤ B) ∧
      Fintype.card I * finrank F V + finrank F B + e ≤
        2 * (∑ j, finrank F (LinearMap.range (T j))) + Fintype.card I * e + finrank F W := by
  let S : Option I → V →ₗ[F] Z := fun i => Option.elim i 0 T
  let K := fun i => LinearMap.ker (S i)
  let L := fun i => LinearMap.range (S i)
  let s := Fintype.card I
  obtain ⟨B,hb,tb⟩ := max_best L 2 2
  obtain ⟨W,hw,tw⟩ := best_tie K 2 (2*s) (fun A => finrank F V - finrank F A)
    (fun _ => Nat.sub_le _ _)
  have swap := swap_sample T tangent
  have empty : Best L 2 (2*s) ⊥ := by
    intro A
    have bound := mass_bound (fun i : I => L (some i)) A
    have z : L none = ⊥ := LinearMap.range_zero
    have ha : mass L A = mass (fun i : I => L (some i)) A := by
      unfold mass
      rw [Fintype.sum_option, z, bot_inf_eq, finrank_bot, Nat.zero_add]
    rw [ha, finrank_bot, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 bound).trans (Nat.le_add_left _ _)
  have full : Best K 2 2 ⊤ := by
    intro A
    have bound : mass (fun i : I => K (some i)) A ≤ mass (fun i : I => K (some i)) ⊤ :=
      Finset.sum_le_sum fun _ _ => finrank_mono (inf_le_inf_left _ le_top)
    have ha (D : Submodule F V) : mass K D = finrank F D + mass (fun i : I => K (some i)) D := by
      unfold mass
      rw [Fintype.sum_option, show K none = ⊤ from LinearMap.ker_zero, top_inf_eq]
    rw [ha,ha]
    omega
  refine ⟨W,B,?_,fun j => carry_best K L 2 2 ⊤ B full hb tb (T j) _ (swap j),?_⟩
  · intro j
    have h := tw _ (intersect_best K L _ W hw empty (T j) _ (swap j))
    have := W.finrank_le
    have eq : W ⊓ (T j).ker = W := eq_of_le_of_finrank_le inf_le_left (by omega)
    exact map_le_iff_le_comap.mpr (inf_eq_left.mp eq)
  · have cmp := interval K L e (fun N i U C hu hc tc =>
      price U C fun j => carry_best K L N i U C hu hc tc (T j) _ (swap j))
      (U := ⊤) (C := ⊥) (show 2 ≤ 2*s by have : 0 < s := Fintype.card_pos; omega) hw hb
    have total : mass L ⊤ + mass K ⊤ = Fintype.card (Option I) * finrank F V := by
      simp only [mass_top, ← Finset.sum_add_distrib, K, L,
        LinearMap.finrank_range_add_finrank_ker, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have z : L none = ⊥ := LinearMap.range_zero
    have images : mass L ⊤ = ∑ j, finrank F (LinearMap.range (T j)) := by
      rw [mass_top, Fintype.sum_option, z, finrank_bot, Nat.zero_add]
      rfl
    have low : mass L B ≤ mass L ⊤ := Finset.sum_le_sum fun _ _ =>
      finrank_mono (inf_le_inf_left _ le_top)
    have high := mass_bound K W
    rw [Fintype.card_option, Nat.succ_mul] at total high
    rw [finrank_top,finrank_bot,Nat.mul_zero,Nat.mul_assoc 2 s,Nat.mul_assoc 2 s] at cmp
    unfold s at cmp
    omega

#check support_bound
#print axioms support_bound
end SliceCore.Block.JointKernel.EvenGap
