module
public import SystemOrder

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic
open PrefixRank OrderedFiber
variable {N : ℕ}

/-- Any right inverse confined to the low label bits suffices. -/
def Low (N : ℕ) (solve : ℕ → ℕ) : Prop :=
  ∀ s < 2^labels N, solve s < 2^labels N ∧ (sample N (solve s)).val = s

def combine (N : ℕ) (solve : ℕ → ℕ) (s r : ℕ) : ℕ :=
  let hi := r * 2^labels N
  hi ^^^ solve (s ^^^ (sample N hi).val)

theorem combine_spec (v : Valid N) {solve : ℕ → ℕ} (low : Low N solve) (s : Label N)
    (r : ℕ) (hr : r < 2^(groups N-labels N)) :
    combine N solve s.val r < 2^groups N ∧ sample N (combine N solve s.val r) = s ∧
      combine N solve s.val r / 2^labels N = r := by
  let hi := r * 2^labels N
  have bounded : hi < 2^groups N :=
    (Nat.mul_lt_mul_of_pos_right hr (by positivity : 0 < 2^labels N)).trans_eq
      (Nat.pow_sub_mul_pow 2 v.le)
  obtain ⟨small, hit⟩ := low _ (Nat.xor_lt_two_pow s.isLt (sample N hi).isLt)
  have fits := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) v.le)
  refine ⟨Nat.xor_lt_two_pow bounded fits, Fin.ext ?_, ?_⟩
  · dsimp only [combine]
    rw [sample_xor N _ _ bounded fits, hit, ← Nat.xor_assoc, Nat.xor_comm _ s.val,
      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · dsimp only [combine]
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt small, Nat.xor_zero, Nat.mul_div_cancel _ (by positivity)]

theorem bucket_formula (v : Valid N) {solve : ℕ → ℕ} (low : Low N solve) (s : Label N)
    (r : ℕ) (hr : r < 2^(groups N-labels N)) :
    bucket v s.val r = combine N solve s.val r ∧ bucket v s.val r / 2^labels N = r := by
  have spec := combine_spec v low s
  have e := ordered v s (combine N solve s.val) (fun i h => (spec i h).1)
    (fun i h => (spec i h).2.1) (fun i h => (spec i h).2.2) r hr
  exact ⟨e.symm, e ▸ (spec r hr).2.2⟩

#check combine_spec
#print axioms combine_spec
#check bucket_formula
#print axioms bucket_formula
end PartialComposition.Secret.Linear.Systematic
