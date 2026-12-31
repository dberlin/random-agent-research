module

public import DenseHCGaps
public import DenseHCAcyclicCount

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

namespace Flow
variable {V I : Type} [Fintype V]

noncomputable def crossing (W : Flow V) (p : Labels V I) :=
  total W fun i j => p.row i ≠ p.col j

/-- Keep directed weights throughout; weak components of directed links use
both orientations automatically. Ignore diagonal positions at every scale. -/
noncomputable def weight (W : Flow V) (p : Labels V I) (t : I × I) :=
  if t.1 = t.2 then 0 else rect W (p.X t.1) (p.Y t.2)

def above (W : Flow V) (p : Labels V I) (L : ℝ) : DGraph I :=
  fun a b => L < weight W p (a,b)

variable {W : Flow V} {p : Labels V I} {C : ℝ}

theorem Uniform.weight_le (h : Uniform W C) (p : Labels V I) (t : I × I) :
    weight W p t ≤ crossing W p := by
  unfold weight
  split
  · exact total_nonneg h.nonneg _
  · rename_i ne
    apply total_mono h.nonneg
    rintro i j ⟨hi,hj⟩ he
    exact ne (hi.symm.trans (he.trans hj))

theorem Uniform.imbalance (h : Uniform W C) {b : ℕ} (hc : crossing W p ≤ b) :
    Imbalance p b := by
  intro A
  let X := fun i => p.row i ∈ A
  let Y := fun j => p.col j ∈ A
  have ho : rect W X (fun j => ¬ Y j) ≤ crossing W p := by
    apply total_mono h.nonneg
    intro i j hij eq
    exact hij.2 (show p.col j ∈ A by rw [← eq]; exact hij.1)
  have hi : 0 ≤ rect W (fun i => ¬ X i) Y := total_nonneg h.nonneg _
  have he : size X ≤ size Y + b := by linarith [h.cut X Y]
  rw [size_nat, size_nat, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at he
  exact_mod_cast he

theorem group_total [Fintype I] (W : Flow V) (p : Labels V I) (A : I → I → Prop) :
    total W (fun i j => A (p.row i) (p.col j)) =
      ∑ t : I × I, if A t.1 t.2 then rect W (p.X t.1) (p.Y t.2) else 0 := by
  have eq : ∀ t : I × I, (if A t.1 t.2 then rect W (p.X t.1) (p.Y t.2) else 0) =
      ∑ i, ∑ j, if (p.row i,p.col j) = t then
        (if A (p.row i) (p.col j) then W i j else 0) else 0 := by
    rintro ⟨a,b⟩
    by_cases he : A a b
    · rw [ite_eq_left he]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases h1 : p.row i = a <;> by_cases h2 : p.col j = b <;>
        simp [Labels.X, Labels.Y, h1, h2, he]
    · rw [ite_eq_right he]
      symm
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases h1 : p.row i = a <;> by_cases h2 : p.col j = b <;> simp [h1,h2,he]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp

theorem group_crossing [Fintype I] {g : I → I} {L : ℝ}
    (h : Components (above W p L) g) (hl : 0 ≤ L) :
    crossing W (p.map g) ≤ Fintype.card (I × I) * L := by
  change total W (fun i j => g (p.row i) ≠ g (p.col j)) ≤ _
  rw [group_total W p (fun a b => g a ≠ g b)]
  calc
    _ ≤ ∑ _t : I × I, L := by
      apply sum_le_sum
      intro t _
      split
      · rename_i ne
        have diff : t.1 ≠ t.2 := fun e => ne (congrArg g e)
        have he : weight W p t ≤ L := le_of_not_gt fun e => ne (h.link _ _ e)
        simpa only [weight, ite_eq_right diff] using he
      · exact hl
    _ = _ := by simp

theorem primary_gap [Fintype I] (h : Uniform W C) (p : Labels V I)
    {H K : ℕ} (hh : 1 < H) (hk : Fintype.card I ≤ K) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ H ^ (K ^ 2) ∧
    (∀ t, (ℓ : ℝ) < weight W p t → (H : ℝ) * ℓ ≤ weight W p t) ∧
    ∃ g : I → I, Components (above W p ℓ) g ∧ Imbalance (p.map g) (K ^ 2 * ℓ) := by
  have hs : Fintype.card (I × I) ≤ K ^ 2 := by
    rw [Fintype.card_prod,pow_two]; exact Nat.mul_le_mul hk hk
  obtain ⟨j,hj,hgap⟩ := empty_gap (weight W p) hs (by exact_mod_cast hh : (1 : ℝ) < H)
    (by norm_num : (0 : ℝ) < 1)
  let ℓ := H ^ j
  obtain ⟨g,hg⟩ := components (above W p ℓ)
  refine ⟨ℓ, one_le_pow₀ (by omega : 1 ≤ H), Nat.pow_le_pow_right (by omega) hj,
    ?_,g,hg,h.imbalance ?_⟩
  · intro t ht
    have h' := hgap t
    simp only [one_mul] at h'
    change ((H ^ j : ℕ) : ℝ) < _ at ht
    unfold ℓ
    push_cast at ht ⊢
    exact h'.resolve_left (not_le.mpr ht)
  · refine (group_crossing hg (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.mul_le_mul_right ℓ hs

end Flow
end DenseHC.Factor
