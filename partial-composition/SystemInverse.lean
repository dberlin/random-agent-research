module
public import SweepColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic

/-- Start wire zero at the high input bit. For each differing low bit,
    toggle wire zero and set its own fresh wire. -/
def inverseAux (s : ℕ) (high : Bool) : ℕ → ℕ
  | 0 => if high then 1 else 0
  | k+1 =>
    let prev := inverseAux s high k
    if s.testBit k ^^ high then prev ^^^ (1 ^^^ 2^(k+1)) else prev

def inverse (n s : ℕ) : ℕ := inverseAux s (s.testBit n) n

theorem inverse_spec {n : ℕ} (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hx : ∀ x y, x < 2^(n+1) → y < 2^(n+1) → f (x ^^^ y) = f x ^^^ f y)
    (h1 : f 1 = 2^(n+1)-1)
    (hb : ∀ i < n, f (2^(i+1)) = (2^(n+1)-1) ^^^ 2^i)
    {s : ℕ} (hs : s < 2^(n+1)) :
    inverse n s < 2^(n+1) ∧ f (inverse n s) = s := by
  have one : 1 < 2^(n+1) := Nat.one_lt_two_pow (by omega)
  have aux (k : ℕ) (hk : k ≤ n) :
      inverseAux s (s.testBit n) k < 2^(n+1) ∧
      ∀ j, (f (inverseAux s (s.testBit n) k)).testBit j =
        if j < k then s.testBit j else s.testBit n && decide (j < n+1) := by
    induction k with
    | zero =>
      cases top : s.testBit n <;> simp [inverseAux, h0, h1, Nat.testBit_two_pow_sub_one, one]
    | succ k ih =>
      obtain ⟨bound, bits⟩ := ih (by omega)
      have p : 2^(k+1) < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have pair := Nat.xor_lt_two_pow one p
      rw [inverseAux]
      split
      · refine ⟨Nat.xor_lt_two_pow bound pair, ?_⟩
        intro j
        rw [hx _ _ bound pair, hx _ _ one p, h1, hb k (by omega),
          ← Nat.xor_assoc (2^(n+1)-1), Nat.xor_self, Nat.zero_xor,
          Nat.testBit_xor, bits, Nat.testBit_two_pow]
        by_cases e : k = j
        · subst j
          simp [show k < n+1 by omega]
          grind
        · simp [e, show (j < k+1) ↔ (j < k) by omega]
      · refine ⟨bound, ?_⟩
        intro j
        rw [bits]
        by_cases e : k = j
        · subst j
          simp [show k < n+1 by omega]
          grind
        · simp only [show (j < k+1) ↔ (j < k) by omega]
  obtain ⟨bound, bits⟩ := aux n le_rfl
  refine ⟨bound, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [inverse, bits]
  rcases lt_trichotomy j n with h | rfl | h
  · simp [h]
  · simp
  · simp [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) h)),
      show ¬j < n by omega, show ¬j < n+1 by omega]

#check inverse_spec
#print axioms inverse_spec
end PartialComposition.Secret.Linear.Systematic
