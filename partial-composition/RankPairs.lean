module
public import LinearDirectory

@[expose] public section
namespace PartialComposition.Secret.Linear

private theorem toggle_one (x : ℕ) :
    (x % 2 = 0 ∧ x ^^^ 1 = x + 1) ∨ (x % 2 = 1 ∧ (x ^^^ 1) + 1 = x) := by
  have high : (x ^^^ 1) / 2 = x / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using @Nat.shiftRight_xor_distrib 1 x 1
  have low : (x ^^^ 1) % 2 = (x % 2 ^^^ 1) := by
    exact @Nat.xor_mod_two_pow x 1 1
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h
  · rw [h] at low
    change (x ^^^ 1) % 2 = 1 at low
    omega
  · rw [h] at low
    change (x ^^^ 1) % 2 = 0 at low
    omega

/-- In increasing order, toggling the low bit pairs consecutive ranks. -/
theorem paired_order {n : ℕ} (v : ℕ → ℕ)
    (inc : ∀ i j, i < j → j < n → v i < v j)
    (pair : ∀ i, i < n → ∃ j < n, v j = v i ^^^ 1) :
    ∀ i, i < n → v i % 2 = i % 2 ∧ v i / 2 = v (2*(i/2)) / 2 := by
  have adjacent (i j : ℕ) (hi : i < n) (hj : j < n) (e : v j = v i + 1) : j = i + 1 := by
    have lt : i < j := by
      by_contra! h
      rcases h.eq_or_lt with rfl | hlt
      · omega
      · have := inc j i hlt hi
        omega
    by_contra h
    have := inc i (i+1) (by omega) (by omega)
    have := inc (i+1) j (by omega) hj
    omega
  have neighbors (i : ℕ) (hi : i < n) :
      (v i % 2 = 0 ∧ v (i+1) = v i + 1) ∨
      (v i % 2 = 1 ∧ 0 < i ∧ v (i-1) + 1 = v i) := by
    obtain ⟨j, hj, e⟩ := pair i hi
    rcases toggle_one (v i) with ⟨h, he⟩ | ⟨h, he⟩
    · have eq := e.trans he
      rw [adjacent i j hi hj eq] at eq
      exact .inl ⟨h, eq⟩
    · have eq : v j + 1 = v i := by rw [e, he]
      have := adjacent j i hj hi eq.symm
      exact .inr ⟨h, by omega, by rwa [show i - 1 = j by omega]⟩
  intro i
  induction i with
  | zero =>
    intro hi
    rcases neighbors 0 hi with h | h
    · exact ⟨h.1, rfl⟩
    · omega
  | succ i ih =>
    intro hi
    have prev := (ih (by omega)).1
    by_cases even : i % 2 = 0
    · have eq : v (i+1) = v i + 1 := by rcases neighbors i (by omega) with h | h <;> omega
      rw [show 2 * ((i+1)/2) = i by omega]
      omega
    · rw [show 2 * ((i+1)/2) = i+1 by omega]
      rcases neighbors (i+1) hi with h | h
      · omega
      · rw [Nat.add_sub_cancel] at h
        omega

#check paired_order
#print axioms paired_order

end PartialComposition.Secret.Linear
