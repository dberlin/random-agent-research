module

public import SeedPinning

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {m : ℕ} {K J : Type} [Fintype K] [Fintype J]

lemma code_exists (h : Fintype.card K = 2^m) : Nonempty (Inputs m K ↪ Cube (Fin (4*m))) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Inputs,Cube,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,h]
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self : m < 2^m).le).trans_eq ?_
  rw [show 4*m = (m+m+m+m) by omega]
  simp only [pow_add,mul_assoc]

lemma range_bound (M : ℕ) (hp : 0 < M) : 2^levels M ≤ 4*M := by
  have lt : 2^(levels M-1) < 2*M := Nat.pow_pred_clog_lt_self _ (by omega)
  calc
    _ = 2^(levels M-1+1) := by rw [Nat.sub_add_cancel (levels_pos hp)]
    _ ≤ _ := by rw [pow_succ]; omega

lemma entry_count {S : Type} [Fintype S] (select : S → Cube J)
    (code : S ↪ Cube (Fin (4*m))) (hm : m = levels (Fintype.card J)) (hj : 0 < Fintype.card J) :
    Fintype.card (Entry select) ≤ (4*Fintype.card J)^4*Fintype.card J := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_right
  refine (Fintype.card_le_of_embedding code).trans ?_
  simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [mul_comm 4 m,pow_mul,hm]
  exact Nat.pow_le_pow_left (range_bound _ hj) _

/-- The printed list uses no oracle: every term is a conjunction on the
    original data bits and the complete string of appended seed bits. -/
def Output {I : Type} [Fintype I] (F : J → Finset (I × Bool)) (w m : ℕ) :=
  ∃ (L : Type) (_ : Fintype L) (P : L → Finset ((I ⊕ Fin (4*m)) × Bool)) (c : Cube L),
    Fintype.card L ≤ (4*Fintype.card J)^4*Fintype.card J ∧ (∀ i, (P i).card ≤ w+4*m) ∧
    ∃ p, Deg (ordinary I).coord (w+2*bdeg (colored (live P) (fun _ => true) c)) p ∧
      ∀ x, |p x - (if ∃ j, ∀ t ∈ F j, x t.1 = t.2 then 1 else 0)| ≤ 1/2-1/(288*m)

end PartialComposition.Isolation.Seed
