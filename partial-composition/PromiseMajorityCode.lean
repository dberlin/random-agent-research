module

public import PromiseMajorityScales
public import PromiseMajorityCoherence
public import PromiseMajorityCounting
public import PromiseMajorityBlocks

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus
variable {G : ℕ}

open Unbounded.PromiseCode

abbrev Main (G : ℕ) (i : Fin G) := Fin (2^(B G * dyadic i))

abbrev Aux (G : ℕ) := Fin ((dim G)^3)

abbrev Wires (G : ℕ) := Wire (Main G) (Aux G)

lemma main_nonempty (i : Fin G) : Nonempty (Main G i) := ⟨⟨0,by positivity⟩⟩

lemma aux_nonempty (h : Good G) : Nonempty (Aux G) := by
  have n : 0 < dim G := (show 0 < 1000 by decide).trans_le (dim_large h)
  exact ⟨⟨0,by positivity⟩⟩

lemma ticket_group {n v : ℕ} (l : n ≤ 2^(B G*v)) : (n:ℝ)*ticket (B G) v ≤ 1 := by
  rw [ticket,one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  have e : B G*v ≤ 2*B G*v := by rw [Nat.mul_assoc]; omega
  exact_mod_cast l.trans (Nat.pow_le_pow_right (by decide) e)

lemma class_ticket (h : Good G) : ∑ a : Wires G, ticket (B G) (model (Main G) (Aux G) a) ≤
    ((G+1:ℕ):ℝ) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Nat.cast_add,Nat.cast_one]
  apply add_le_add
  · apply le_trans (b := ∑ _ : Fin G, (1:ℝ)) _ (by simp)
    apply sum_le_sum
    intro i _
    change ∑ _ : Main G i, ticket (B G) (dyadic i) ≤ 1
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    exact ticket_group le_rfl
  change ∑ _ : Aux G, ticket (B G) 1 ≤ 1
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact ticket_group (by rw [mul_one]; exact aux_fit h)

structure Code (G : ℕ) where
  A : Wires G → Column (dim G)
  b : Column (dim G)
  main : ∀ i, Coherent (fun j : Main G i => A (.inl ⟨i,j⟩)) (PromiseGuard.radius (B G) (dyadic i))
  aux : Coherent (fun j : Aux G => A (.inr j)) (1/10)
  hidden : Separated A b (model (Main G) (Aux G)) (L G/64)

/-- Independent choices of coherent column families are sufficient. The
missing character is selected only after *all* the families are fixed. -/
theorem code_exists (h : Good G) : Nonempty (Code G) := by
  have mx : ∀ i : Fin G, Nonempty (Main G i) := main_nonempty
  have ax := aux_nonempty h
  have each (i : Fin G) : ∃ A : Main G i → Column (dim G),
      Coherent A (PromiseGuard.radius (B G) (dyadic i)) := by
    apply coherent_exists _ (by unfold PromiseGuard.radius; positivity)
    rw [Fintype.card_fin]
    exact main_scale h (dyadic_pos i)
  choose main main_ok using each
  obtain ⟨aux,aux_ok⟩ := coherent_exists (m:=dim G) (Aux G) (by norm_num : (0:ℝ)<1/10) (by
    rw [Fintype.card_fin]
    exact auxiliary_scale h)
  let A : Wires G → Column (dim G) := Sum.elim (fun p => main p.1 p.2) aux
  obtain ⟨b,low⟩ := hidden_exists A _ (B G) (L G/64) (G+1) (class_ticket h) (hidden_room h)
  exact ⟨⟨A,b,main_ok,aux_ok,low⟩⟩

namespace Code
variable (C : Code G)

def input : Input (Main G) (Aux G) (Message (dim G)) (L G) where
  main i := encode (fun j => C.A (.inl ⟨i,j⟩))
  aux := encode (fun j => C.A (.inr j))
  label := readSign C.b
  B := B G
  n := dim G
  size := by simp [Message,Cube]
  price := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  main_coh := C.main
  aux_coh := C.aux

lemma injective (h : Good G) : Function.Injective (encode C.A) := by
  have ax := aux_nonempty h
  have a : Function.Injective (encode (fun j : Aux G => C.A (.inr j))) :=
    Unbounded.PromiseCode.injective (by norm_num : (1:ℝ)/10 < 1) C.aux
  intro x y e
  exact a (funext fun j => congrFun e (.inr j))

def outerSeed := outer (encode C.A) (readSign C.b)

lemma frame_eq (z : lowerSeries G) : (C.input.frame z).only = C.outerSeed := by
  have eq : (C.input.frame z).bits = encode C.A := by
    funext x a
    cases a <;> rfl
  rw [Frame.only,eq]
  rfl

end Code

end PartialComposition.MajoritySeed
