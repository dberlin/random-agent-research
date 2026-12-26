module

public import PrimeLookup

@[expose] public section

namespace PrimeLookup

variable {p : ℕ}

/-- Read the top digit on multiples of `p ^ s`, and return `1` elsewhere. -/
theorem outputDecoder (hp : p.Prime) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) :
    ∃ test : ZMod (p ^ (s + 1)) → ℝ, (∀ z, |test z| = 1) ∧
      ∀ n : ℕ, test ((p : ZMod (p ^ (s + 1))) ^ s * n) = target (n : ZMod p) := by
  refine ⟨fun z => if p ^ s ∣ z.val then target ↑(z.val / p ^ s) else 1, ?_, ?_⟩ <;> dsimp only
  · intro z
    split
    · exact htarget _
    · exact abs_one
  · intro n
    have hval : ((p : ZMod (p ^ (s + 1))) ^ s * n).val = p ^ s * (n % p) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast, pow_succ, Nat.mul_mod_mul_left]
    rw [hval, ite_eq_left (Nat.dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos s),
      ZMod.natCast_mod]

/-- One output predicate works for every finite family of lookup bits. -/
theorem outputDecoder_sum (hp : p.Prime) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) :
    ∃ test : ZMod (p ^ (s + 1)) → ℝ, (∀ z, |test z| = 1) ∧
      ∀ {I : Type*} [Fintype I] (b : I → Bool),
        test ((p : ZMod (p ^ (s + 1))) ^ s * ↑(∑ i, (b i).toNat)) =
          target (∑ i, if b i then (1 : ZMod p) else 0) := by
  obtain ⟨test, htest, hdecode⟩ := outputDecoder hp s target htarget
  refine ⟨test, htest, ?_⟩
  intro I _ b
  rw [hdecode, Nat.cast_sum]
  apply congrArg target
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b i <;> simp

end PrimeLookup
