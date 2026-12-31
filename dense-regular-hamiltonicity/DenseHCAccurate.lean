module

public import DenseHCBranch

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type} [Fintype V]

theorem changes_map (p q : Labels V I) (g : I → I) :
    changes (p.map g) (q.map g) ≤ changes p q := by
  apply add_le_add
  · exact size_mono fun _ h e => h (congrArg g e)
  · exact size_mono fun _ h e => h (congrArg g e)

namespace Design
variable {α : ℝ} (d : Design α)

def workCap := budget d.K d.imbalanceCap

noncomputable def editCap (n : ℕ) := d.c * n / 16

def Large (n : ℕ) := 3 ≤ n ∧ d.workCap < n ∧
  2 * ((d.workCap : ℝ) + 2 * d.editCap n) + (d.K : ℝ) ^ 2 < d.c * n

theorem eventually_large : ∃ M : ℕ, ∀ n ≥ M, d.Large n := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 * (d.workCap : ℝ) + (d.K : ℝ) ^ 2) / (d.c / 2))
  refine ⟨max 3 (max (d.workCap + 1) m),?_⟩
  intro n hn
  refine ⟨by omega,by omega,?_⟩
  have hp := d.small
  have le := (div_lt_iff₀ (half_pos hp)).mp (hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega)))
  unfold editCap
  linarith [mul_nonneg hp.le (Nat.cast_nonneg n)]

variable {d} {n k D j : ℕ} {ε : ℝ} {p r : Labels (Fin n) (Fin k)}
  {G R : DGraph (Fin n)} {g : Fin k → Fin k}

/-- The good branch is existential; all branches pass on a yes-instance. No
checking of a proposed labeling's accuracy is part of the circuit. -/
theorem Target.decide (h : d.Target G R D j ε p g) (sub : Contains G R) (large : d.Large n)
    (recover : ∃ π : Equiv.Perm (Fin k), changes p (r.map π) ≤ d.editCap n)
    (choose : (Fin k → Fin k) → Option (Labels (Fin n) (Fin k)))
    (valid : ∀ f, Selects G (r.map f) d.imbalanceCap (2 * (d.c * n)) (d.editCap n) (choose f)) :
    (∀ f, Pass G (choose f)) ↔ Hamiltonian G := by
  refine ⟨?_,fun yes _ => pass_of_yes yes _⟩
  intro all
  obtain ⟨π,dist⟩ := recover
  let f := g ∘ π
  have close : changes (p.map g) (r.map f) ≤ d.editCap n :=
    (changes_map p (r.map π) g).trans dist
  have truth := h.blocks.allowed sub g
  rw [Nat.card_eq_fintype_card,Fintype.card_fin,mul_assoc] at truth
  have card : Fintype.card (Fin k) ≤ d.K := by rw [Fintype.card_fin]; exact h.count
  have cap : budget d.K d.imbalanceCap < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact large.2.1
  have room : 2 * (budget d.K d.imbalanceCap + 2 * d.editCap n) +
      Fintype.card (Fin k × Fin k) < d.c * n := by
    have le : (Fintype.card (Fin k × Fin k) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      rw [Fintype.card_prod,pow_two]
      exact_mod_cast Nat.mul_le_mul card card
    exact (add_le_add le_rfl le).trans_lt large.2.2
  have n3 := large.1
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e =>
    Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  have error : d.editCap n ≤ d.c * n := by
    unfold editCap
    linarith [mul_nonneg d.small.le (Nat.cast_nonneg n)]
  exact h.trueCompletion.mp (accurate_pass truth h.balanced close error card cap room (valid f) (all f))

end Design
end DenseHC.Factor
