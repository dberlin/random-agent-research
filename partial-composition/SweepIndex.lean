module
public import RankParity

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep

/-- The low `m` bits marking the coordinates where the two indices agree. -/
def join {m : ℕ} (i j : Fin (2^m)) : Fin (2^m) :=
  ⟨(i.val ^^^ j.val) ^^^ (2^m - 1), Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow i.isLt j.isLt) (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)⟩

theorem word_join {m : ℕ} (i j : Fin (2^m)) :
    word m (join i j) = fun a => (word m i a == word m j a) := by
  funext a
  rw [word_bit, word_bit, word_bit]
  simp only [join, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true a.isLt]
  cases i.val.testBit a.val <;> cases j.val.testBit a.val <;> rfl

theorem word_last (m : ℕ) (i : Fin (2^m)) :
    word m i = (fun _ => true) ↔ i.val = 2^m - 1 := by
  let last : Fin (2^m) := ⟨2^m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩
  have h : word m last = fun _ => true := by
    funext a
    rw [word_bit]
    exact (Nat.testBit_two_pow_sub_one m a.val).trans (decide_eq_true a.isLt)
  rw [← h, (word m).injective.eq_iff, Fin.ext_iff]

#check join
#print axioms join
#check word_join
#print axioms word_join
#check word_last
#print axioms word_last
end PartialComposition.Secret.Linear.Sweep
