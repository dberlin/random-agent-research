module

public import DenseHCFlowLabels

@[expose] public section

namespace DenseHC.Factor.Flow
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] {W : Flow V} {C κ : ℝ} {p : Labels V I}

/-- Total mass available for moves between labels, per copy. -/
structure Light (W : Flow V) (p : Labels V I) (κ : ℝ) : Prop where
  row : ∀ i, (∑ j, if p.row i ≠ p.col j then W i j else 0) ≤ 1 - κ
  col : ∀ j, (∑ i, if p.row i ≠ p.col j then W i j else 0) ≤ 1 - κ

theorem Light.map (h : Light W p κ) (nn : ∀ i j, 0 ≤ W i j) (g : I → I) :
    Light W (p.map g) κ := by
  have le : ∀ i j, (if (p.map g).row i ≠ (p.map g).col j then W i j else 0) ≤
      (if p.row i ≠ p.col j then W i j else 0) := by
    intro i j
    by_cases he : p.row i = p.col j
    · simp [Labels.map,he]
    · rw [ite_eq_left he]; split <;> first | exact le_rfl | exact nn _ _
  exact ⟨fun i => (sum_le_sum (fun j _ => le i j)).trans (h.row i),
    fun j => (sum_le_sum (fun i _ => le i j)).trans (h.col j)⟩

theorem Light.rows (h : Light W p κ) (X : V → Prop) :
    total W (fun i j => X i ∧ p.row i ≠ p.col j) ≤ (1 - κ) * size X := by
  rw [size_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hx : X i
  · simpa [hx,ind] using h.row i
  · simp [ind,hx]

theorem Light.cols (h : Light W p κ) (Y : V → Prop) :
    total W (fun i j => Y j ∧ p.row i ≠ p.col j) ≤ (1 - κ) * size Y := by
  rw [size_sum,mul_sum,total,sum_comm]
  apply sum_le_sum
  intro j _
  by_cases hy : Y j
  · simpa [hy,ind] using h.col j
  · simp [ind,hy]

theorem Uniform.box (h : Uniform W C) (X Y : V → Prop) (hn : 0 < Nat.card V) :
    rect W X Y ≤ C * size X * size Y / Nat.card V := by
  apply (le_div_iff₀ (show (0 : ℝ) < Nat.card V by exact_mod_cast hn)).mpr
  rw [rect,total,sum_mul,size_sum X,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hx : X i
  · simpa [hx,ind] using h.row_cap (fun _ j => Y j) i
  · simp [hx,ind]

theorem Uniform.cover (h : Uniform W C) {P R : V → V → Prop}
    (hr : ∀ i j, P i j → 0 < W i j → R i j) : total W P ≤ total W R := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases (h.nonneg i j).eq_or_lt with he|hp
  · simp [← he]
  by_cases hij : P i j
  · simp [hij,hr i j hij hp]
  · rw [ite_eq_right hij]; split <;> first | exact hp.le | exact le_rfl

/-- Charge losses by their actual geometry: entire rows, both endpoints in
the support of Q, and short per-row lists. The remaining exits are covered by
specified rows or columns with a uniform reserve of internal mass. -/
theorem Uniform.charge_loss (h : Uniform W C) (light : Light W p κ)
    (hn : 0 < Nat.card V) (hc : 0 ≤ C) (P : V → V → Prop) (Z A : V → Prop)
    (Bad : V → V → Prop) (X Y : V → Prop) {b : ℝ} (small : ∀ i, size (Bad i) ≤ b)
    (cover : ∀ i j, P i j → 0 < W i j → Z i ∨ (A i ∧ A j) ∨ Bad i j ∨
      ((X i ∨ Y j) ∧ p.row i ≠ p.col j)) :
    total W P ≤ size Z + (C * size A * size A / Nat.card V +
      (C * b + ((1 - κ) * size X + (1 - κ) * size Y))) := by
  let Both := fun i j => A i ∧ A j
  let Un := fun i j => X i ∧ p.row i ≠ p.col j
  let Used := fun i j => Y j ∧ p.row i ≠ p.col j
  let End := fun i j => Un i j ∨ Used i j
  let Rest := fun i j => Bad i j ∨ End i j
  let Tail := fun i j => Both i j ∨ Rest i j
  have e : total W End ≤ (1 - κ) * size X + (1 - κ) * size Y :=
    (total_union h.nonneg (Q := Un) (T := Used) fun _ _ he => he).trans
      (add_le_add (light.rows X) (light.cols Y))
  have r : total W Rest ≤ C * b + ((1 - κ) * size X + (1 - κ) * size Y) :=
    (total_union h.nonneg (Q := Bad) (T := End) fun _ _ he => he).trans
      (add_le_add (h.loss small hc hn) e)
  have t : total W Tail ≤ C * size A * size A / Nat.card V +
      (C * b + ((1 - κ) * size X + (1 - κ) * size Y)) :=
    (total_union h.nonneg (Q := Both) (T := Rest) fun _ _ he => he).trans
      (add_le_add (h.box A A hn) r)
  have le : total W P ≤ total W (fun i j => Z i ∨ Tail i j) := by
    apply h.cover
    intro i j he hp
    rcases cover i j he hp with z|a|bad|⟨x|y,diff⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl bad))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x,diff⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y,diff⟩)))
  exact le.trans ((total_union h.nonneg (Q := fun i _ => Z i) (T := Tail)
    fun _ _ he => he).trans (add_le_add (h.rows Z).le t))

end DenseHC.Factor.Flow
