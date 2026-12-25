module
public import PrefixRank
public import RankParity

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank

def sample (N x : ℕ) : Label N :=
  reader N (word (groups N) (Fin.ofNat _ x))

def shift (N j : ℕ) (s : Label N) : Label N :=
  ⟨_, Nat.xor_lt_two_pow (sample N (2^j)).isLt s.isLt⟩

theorem shift_val (N j : ℕ) (s : Label N) :
    (shift N j s).val = (sample N (2^j)).val ^^^ s.val := rfl

theorem sample_xor (N a b : ℕ) (ha : a < 2^groups N) (hb : b < 2^groups N) :
    (sample N (a ^^^ b)).val = (sample N a).val ^^^ (sample N b).val := by
  have h : (Fin.ofNat (2^groups N) (a ^^^ b)).val =
      (Fin.ofNat (2^groups N) a).val ^^^ (Fin.ofNat (2^groups N) b).val := by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)]
  unfold sample
  rw [word_add _ _ _ h, reader_add]

theorem sample_zero (N : ℕ) : sample N 0 = 0 := by
  have h : 0 < 2^groups N := by positivity
  apply Fin.ext
  simpa using sample_xor N 0 0 h h

theorem sample_split (N : ℕ) : Split (sample N) (shift N) (groups N) := by
  intro j hj x hx s
  have hj' : 2^j < 2^groups N := Nat.pow_lt_pow_right (by decide) hj
  have hadd : 2^j ^^^ x = 2^j + x := by
    have hp : 0 < 2^j := by positivity
    simpa only [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.div_self hp,
      Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, Nat.zero_xor, Nat.xor_zero, Nat.mul_one,
      Nat.add_comm x] using (Nat.mod_add_div (2^j ^^^ x) (2^j)).symm
  rw [← hadd, Fin.ext_iff, sample_xor N _ _ hj' (hx.trans hj'), Fin.ext_iff, shift_val]
  constructor <;> intro h
  · rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

#check shift_val
#print axioms shift_val
#check sample_xor
#print axioms sample_xor
#check sample_zero
#print axioms sample_zero
#check sample_split
#print axioms sample_split
end PartialComposition.Secret.Linear.PrefixRank
