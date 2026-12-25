module
public import PrefixRank

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank

variable {A : Type} [DecidableEq A] {read : ℕ → A} {step : ℕ → A → A}
  {C : ℕ → A → ℕ} {k : ℕ}

/-- Valid ranks select words of the requested label in strictly increasing order. -/
theorem select_spec (split : Split read step k) (h : Counts (read 0) step C) (s : A) :
    (∀ r < C k s, select step C k s r < 2^k ∧ read (select step C k s r) = s) ∧
    ∀ i j, i < j → j < C k s → select step C k s i < select step C k s j := by
  induction k generalizing s with
  | zero =>
    rw [h.1 s]
    split_ifs with hs
    · constructor
      · intro r _
        exact ⟨by simp [select], hs⟩
      · intro i j hij hj
        omega
    · simp
  | succ k ih =>
    have smaller : Split read step k := fun j hj => split j (Nat.lt_succ_of_lt hj)
    obtain ⟨lo, loStrict⟩ := ih smaller s
    obtain ⟨hi, hiStrict⟩ := ih smaller (step k s)
    rw [h.2 k s]
    constructor
    · intro r hr
      simp only [select, pow_succ]
      split_ifs with hl
      · obtain ⟨hx, hxread⟩ := lo r hl
        exact ⟨by omega, hxread⟩
      · obtain ⟨hx, hxread⟩ := hi (r - C k s) (by omega)
        exact ⟨by omega, (split k (Nat.lt_succ_self k) _ hx s).mpr hxread⟩
    · intro i j hij hj
      simp only [select]
      by_cases hleft : j < C k s
      · rw [ite_eq_left (hij.trans hleft), ite_eq_left hleft]
        exact loStrict i j hij hleft
      rw [ite_eq_right hleft]
      split_ifs with hiLeft
      · exact lt_of_lt_of_le (lo i hiLeft).1 (Nat.le_add_right _ _)
      · exact Nat.add_lt_add_left (hiStrict (i - C k s) (j - C k s) (by omega) (by omega)) _

#check select_spec
#print axioms select_spec

end PartialComposition.Secret.Linear.PrefixRank
