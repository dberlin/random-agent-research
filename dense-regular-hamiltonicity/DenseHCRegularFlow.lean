module

public import DenseHCLight

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V : Type} {R : DGraph V} {D k : ℕ} {p : Labels V (Fin k)} {α ρ ν τ : ℝ}

noncomputable def normalized (R : DGraph V) (D : ℕ) : Flow V :=
  fun i j => ind (R i j) / D

theorem normalized_pos {i j : V} (h : 0 < normalized R D i j) : R i j := by
  by_contra hn
  simp [normalized, ind,hn] at h

variable [Fintype V]

theorem normalized_sum (f : V → Prop) (D : ℕ) :
    (∑ i, ind (f i) / D) = size f / D := by
  simp only [div_eq_mul_inv,← sum_mul,size_sum]

theorem normalized_uniform (reg : Regular R D) (ha : 0 < α) (deg : α * Nat.card V ≤ D)
    (hd : 0 < (D : ℝ)) : Flow.Uniform (normalized R D) (1 / α) := by
  refine ⟨fun _ _ => div_nonneg (ind_nonneg _) hd.le,?_,?_,?_⟩
  · intro i j
    unfold normalized
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hd ha,one_mul]
    have le := mul_le_mul_of_nonneg_right (ind_le_one (R i j))
      (Nat.cast_nonneg (Nat.card V) : (0 : ℝ) ≤ Nat.card V)
    linarith [mul_le_mul_of_nonneg_right le ha.le]
  · intro i
    unfold normalized
    rw [normalized_sum, size_nat, (reg i).1, div_self hd.ne']
  · intro j
    unfold normalized
    rw [normalized_sum, size_nat, (reg j).2, div_self hd.ne']

theorem normalized_out (R : DGraph V) (D : ℕ) (i : V) (Y : V → Prop) :
    (∑ j, if Y j then normalized R D i j else 0) = outTo R i Y / D := by
  rw [outTo,← normalized_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : Y j <;> simp [e,normalized,ind]

theorem normalized_in (R : DGraph V) (D : ℕ) (j : V) (X : V → Prop) :
    (∑ i, if X i then normalized R D i j else 0) = inFrom R j X / D := by
  rw [inFrom,← normalized_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : X i <;> simp [e,normalized,ind]

theorem normalized_off_row {I : Type} {C : ℝ} (uniform : Flow.Uniform (normalized R D) C)
    (p : Labels V I) (i : V) :
    (∑ j, if p.row i ≠ p.col j then normalized R D i j else 0) =
      1 - outTo R i (p.Y (p.row i)) / D := by
  rw [← normalized_out,← uniform.row i,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : p.row i = p.col j
  · simp [Labels.Y,e]
  · simp [Labels.Y,e,Ne.symm e]

theorem normalized_off_col {I : Type} {C : ℝ} (uniform : Flow.Uniform (normalized R D) C)
    (p : Labels V I) (j : V) :
    (∑ i, if p.row i ≠ p.col j then normalized R D i j else 0) =
      1 - inFrom R j (p.X (p.col j)) / D := by
  rw [← normalized_in,← uniform.col j,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : p.row i = p.col j <;> simp [Labels.X,e]

theorem Partition.light {C : ℝ} (part : Partition R D ρ ν τ p)
    (uniform : Flow.Uniform (normalized R D) C) (hd : 0 < (D : ℝ))
    {κ : ℝ} (le : κ ≤ 1 / (k : ℝ)) : Flow.Light (normalized R D) p κ := by
  have lower : ∀ x : ℝ, (D : ℝ) / k ≤ x → κ ≤ x / D := by
    intro x hx
    apply le.trans
    rw [le_div_iff₀ hd,div_mul_eq_mul_div,one_mul]
    exact hx
  constructor
  · intro i
    rw [normalized_off_row uniform]
    exact sub_le_sub_left (lower _ (part.minimum i).1) _
  · intro j
    rw [normalized_off_col uniform]
    exact sub_le_sub_left (lower _ (part.minimum j).2) _

/-- The exceptional set is the union over all ordered intersection cells. -/
def exceptional (R : DGraph V) (D : ℕ) (ρ : ℝ) (p : Labels V (Fin k)) (i : V) :=
  outTo R i (p.Y (p.row i)) < D - 2 * ρ * Nat.card V ∨
  inFrom R i (p.X (p.col i)) < D - 2 * ρ * Nat.card V

theorem Partition.exception_bound (part : Partition R D ρ ν τ p) :
    size (exceptional R D ρ p) ≤ (k : ℝ) ^ 2 * (2 * ρ * Nat.card V) := by
  let cell := fun t : Fin k × Fin k => fun i => p.X t.1 i ∧ p.Y t.2 i ∧
    (outTo R i (p.Y t.1) < D - 2 * ρ * Nat.card V ∨
     inFrom R i (p.X t.2) < D - 2 * ρ * Nat.card V)
  calc
    _ ≤ ∑ t, size (cell t) := by
      simp_rw [size_sum]
      rw [sum_comm (s := (univ : Finset (Fin k × Fin k)))]
      apply sum_le_sum
      intro i _
      exact (ind_mono (q := cell (p.row i,p.col i) i) fun e => ⟨rfl,rfl,e⟩).trans
        (single_le_sum (f := fun t => ind (cell t i)) (fun _ _ => ind_nonneg _) (mem_univ _))
    _ ≤ ∑ _t : Fin k × Fin k, 2 * ρ * Nat.card V := sum_le_sum fun t _ => part.exceptions _ _
    _ = _ := by simp [pow_two]

theorem Partition.off_mass (part : Partition R D ρ ν τ p) {C : ℝ}
    (uniform : Flow.Uniform (normalized R D) C) (ha : 0 < α) (deg : α * Nat.card V ≤ D)
    (hd : 0 < (D : ℝ)) (hr : 0 ≤ ρ) :
    Flow.crossing (normalized R D) p ≤ (2 / α + 2 * (k : ℝ) ^ 2) * ρ * Nat.card V := by
  have per : ∀ i, 1 - outTo R i (p.Y (p.row i)) / D ≤
      2 * ρ / α + ind (exceptional R D ρ p i) := by
    intro i
    have nn : 0 ≤ outTo R i (p.Y (p.row i)) / D := div_nonneg (size_nonneg _) hd.le
    by_cases bad : exceptional R D ρ p i
    · rw [ind,ite_eq_left bad]
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) ha.le]
    · rw [ind,ite_eq_right bad,add_zero]
      have good : D - 2 * ρ * Nat.card V ≤ outTo R i (p.Y (p.row i)) :=
        le_of_not_gt fun h => bad (Or.inl h)
      rw [sub_le_comm,le_div_iff₀ hd,sub_mul,one_mul,div_mul_eq_mul_div]
      have cmp : 2 * ρ * Nat.card V ≤ 2 * ρ * D / α := by
        rw [le_div_iff₀ ha]
        linarith only [mul_le_mul_of_nonneg_left deg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)]
      linarith
  have le := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib,← size_sum,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at le
  have mass : Flow.crossing (normalized R D) p =
      ∑ i, (1 - outTo R i (p.Y (p.row i)) / D) := by
    apply sum_congr rfl
    intro i _
    rw [← normalized_off_row uniform p i]
    apply sum_congr rfl
    intro j _
    by_cases e : p.row i = p.col j <;> simp [e]
  rw [mass]
  refine le.trans ?_
  calc
    _ ≤ (Nat.card V : ℝ) * (2 * ρ / α) + (k : ℝ) ^ 2 * (2 * ρ * Nat.card V) :=
      add_le_add le_rfl part.exception_bound
    _ = _ := by ring

end DenseHC.Factor
