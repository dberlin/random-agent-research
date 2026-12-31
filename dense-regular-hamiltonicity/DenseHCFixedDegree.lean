module

public import DenseHCMatching

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {R G : DGraph V} {d D : ℕ}

theorem delete_one {P : V → Prop} (h : Nat.card (Subtype P) = D + 1) {x : V} (hx : P x) :
    Nat.card {i // P i ∧ i ≠ x} = D := by
  have one : size (fun i => P i ∧ i = x) = 1 := by
    apply Eq.trans _ (size_single x)
    exact size_eq fun i => ⟨And.right,fun he => ⟨he.symm ▸ hx,he⟩⟩
  have eq := size_partition P (fun i => i = x)
  rw [one,size_nat,size_nat,h,Nat.cast_add,Nat.cast_one] at eq
  exact (Nat.cast_injective (R := ℝ)) (by linarith)

theorem Regular.lower (reg : Regular R (D + 1)) : ∃ T, Contains R T ∧ Regular T D := by
  obtain ⟨f,hf⟩ := matching reg (Nat.succ_pos D)
  let T : DGraph V := fun i j => R i j ∧ j ≠ f i
  refine ⟨T,fun _ _ e => e.1,?_⟩
  intro i
  constructor
  · exact delete_one (reg i).1 (hf i)
  · have e : R (f.symm i) i := by simpa using hf (f.symm i)
    have eq : (fun j => T j i) = (fun j => R j i ∧ j ≠ f.symm i) := by
      funext j
      exact propext (and_congr Iff.rfl (not_congr (f.symm_apply_eq.symm.trans eq_comm)))
    rw [eq]
    exact delete_one (reg i).2 e

theorem Regular.reduce (reg : Regular R D) (le : d ≤ D) :
    ∃ T, Contains R T ∧ Regular T d := by
  induction D generalizing R with
  | zero =>
    have eq : d = 0 := by omega
    exact ⟨R,fun _ _ h => h,eq.symm ▸ reg⟩
  | succ D ih =>
    rcases le.eq_or_lt with he|lt
    · exact ⟨R,fun _ _ h => h,he.symm ▸ reg⟩
    obtain ⟨T,sub,hT⟩ := reg.lower
    obtain ⟨U,sub',hU⟩ := ih hT (Nat.le_of_lt_succ lt)
    exact ⟨U,fun i j h => sub _ _ (sub' i j h),hU⟩

noncomputable def fixedDegree (α : ℝ) (n : ℕ) := ⌈α * n⌉₊

theorem fixed_ge (α : ℝ) (n : ℕ) : α * n ≤ fixedDegree α n := Nat.le_ceil _

/-- Quantifies over one fixed d at each order. This is an existence result;
the gate construction never computes a matching or consults R. -/
theorem HasFactor.fixed {α : ℝ} (h : HasFactor α G) :
    ∃ T, Contains G T ∧ Regular T (fixedDegree α (Nat.card V)) := by
  obtain ⟨R,sub,D,ge,reg⟩ := h
  obtain ⟨T,sub',reg'⟩ := reg.reduce (Nat.ceil_le.mpr ge)
  exact ⟨T,fun i j he => sub _ _ (sub' i j he),reg'⟩

theorem Regular.atMost [Nonempty V] (reg : Regular R D) : D ≤ Nat.card V := by
  obtain ⟨i⟩ := ‹Nonempty V›
  rw [← (reg i).1]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end DenseHC.Factor
