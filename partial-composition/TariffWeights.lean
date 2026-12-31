module

public import TariffInvariant
public import PrefixDirectoryCost

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open Finset LocalRead
variable {m N : ℕ}

/-- One AND-XOR pair per bit, with the address live throughout a column
    scan. This avoids a separate Gray-code scheduler. -/
def dot : (m : ℕ) → Bits m → ℕ → Bool
  | 0,_,_ => false
  | m+1,u,x => dot m (fun i => u i.castSucc) x ^^ (u (Fin.last m) && x.testBit m)

lemma dot_tag (u : Bits m) (x : ℕ) : tag (dot m u x) = (decode u).val x := by
  change _ = ∏ i ∈ univ.filter (fun j => u j), -sgn (x.testBit i.val)
  rw [prod_filter]
  induction m with
  | zero => simp [dot,tag]
  | succ m ih =>
    rw [dot,tag_xor,Fin.prod_univ_castSucc,ih]
    apply congrArg (_ * ·)
    change tag (u (Fin.last m) && x.testBit m) = if u (Fin.last m) then -sgn (x.testBit m) else 1
    cases u (Fin.last m) <;> cases x.testBit m <;> norm_num [tag,sgn]

lemma column_value (j : Group N) : (PrefixRank.columns N)[j.val].val = column N j := by
  rw [PrefixRank.column_eq,PrefixRank.sample,column]
  have e : word (groups N) (Fin.ofNat _ (2^j.val)) = (fun i => decide (i = j)) := by
    funext i
    have small : 2^j.val < 2^groups N := Nat.pow_lt_pow_right (by decide) j.isLt
    rw [word_bit,Fin.val_ofNat,Nat.mod_eq_of_lt small,Nat.testBit_two_pow]
    simp [Fin.ext_iff,eq_comm]
  rw [e]

abbrev Bank (N : ℕ) := Address N → ℕ

def weights (N : ℕ) (H : Vector (Label N) (groups N)) : Bank N :=
  fun u => #{j : Group N | dot (labels N) u H[j.val].val}

def bank (N : ℕ) := weights N (PrefixRank.Borrow.generateColumns N).1

lemma weights_fit (H : Vector (Label N) (groups N)) (u : Address N) :
    weights N H u ≤ groups N := by
  simpa only [weights,card_univ,Fintype.card_fin] using card_filter_le (univ : Finset (Group N))
    (fun j => dot (labels N) u H[j.val].val = true)

theorem bank_eq (u : Address N) : bank N u = (active N (decode u)).card := by
  rw [bank,PrefixRank.Borrow.generateColumns_spec]
  unfold weights active
  apply congrArg Finset.card
  refine filter_congr fun j _ => ?_
  rw [column_value,← dot_tag]
  exact (tag_eq _ true).symm

end PartialComposition.Secret.Linear.ParityPrice.Tariff
