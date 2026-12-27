import MinimalSimple
import PSL2
import SmallGroups
import Suzuki

/-!
# Proposition 16(b), (c) and Corollary 17

`hasLabelClass_psl2` is Proposition 16(b): `PSL(2,F)` has a label class for every finite field
`F` with at least four elements.  Characteristic two is `hasLabelClass_psl2_even`, odd fields
with at least 17 elements are `hasLabelClass_psl2_odd` (this case uses the Hasse bound), and the
fields with 5, 7, 9, 11 and 13 elements are `hasLabelClass_psl2_small` (explicit matrices).

`corollary17` is Corollary 17 of the paper.  Its hypotheses are two results of the literature:

* `ThompsonClassification`: Thompson's classification of the minimal simple groups, with the
  structure of the Suzuki groups as recorded in `SuzukiFacts`;
* `HasseBoundCubic`: the Hasse bound for the curves `y² = a x (x² + b x + c)`.
-/

namespace DepthThree

open Matrix

/-- A finite field of odd order between 4 and 16 has 5, 7, 9, 11 or 13 elements. -/
theorem card_small_odd (F : Type) [Field F] [Fintype F] (h2 : ringChar F ≠ 2)
    (h4 : 4 ≤ Fintype.card F) (h17 : Fintype.card F < 17) :
    Fintype.card F = 5 ∨ Fintype.card F = 7 ∨ Fintype.card F = 9 ∨ Fintype.card F = 11 ∨
      Fintype.card F = 13 := by
  have hodd : Fintype.card F % 2 ≠ 0 := fun h => h2 (FiniteField.even_card_iff_char_two.2 h)
  obtain ⟨p, _, n, hp, hpn⟩ := FiniteField.card' F
  have h15 : Fintype.card F ≠ 15 := by
    intro h
    rw [h] at hpn
    have hp15 : p ∣ 15 := by
      rw [hpn]; exact dvd_pow_self _ (PNat.ne_zero n)
    have h35 : p = 3 ∨ p = 5 := by
      have h15' : p ∣ 3 * 5 := hp15
      rcases (Nat.Prime.dvd_mul hp).1 h15' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h)
    have hn : (n : ℕ) ≤ 3 := by
      by_contra hn
      push Not at hn
      have : p ^ 4 ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos hn
      have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
      omega
    have hn0 := n.pos
    rcases h35 with h | h <;> rw [h] at hpn <;> interval_cases (n : ℕ) <;> omega
  omega

/-- **Proposition 16(b).** `PSL(2,F)` has a label class for every finite field with at least
four elements.  The only hypothesis is the Hasse bound. -/
theorem hasLabelClass_psl2 (hH : HasseBoundCubic) (F : Type) [Field F] [Fintype F]
    (hF : 4 ≤ Fintype.card F) : HasLabelClass (ProjectiveSpecialLinearGroup (Fin 2) F) := by
  by_cases h2 : ringChar F = 2
  · exact hasLabelClass_psl2_even F h2 hF
  · by_cases h17 : 17 ≤ Fintype.card F
    · exact hasLabelClass_psl2_odd hH F h2 h17
    · exact hasLabelClass_psl2_small F (card_small_odd F h2 hF (by omega))

/-- **Hypothesis: Thompson's classification of the minimal simple groups.**

J. G. Thompson, *Nonsolvable finite groups all of whose local subgroups are solvable*,
Bull. Amer. Math. Soc. 74 (1968), 383–437, Corollary 1: every minimal simple group is isomorphic
to `PSL(2, 2^p)` for a prime `p`, to `PSL(2, 3^p)` for an odd prime `p`, to `PSL(2, p)` for a
prime `p > 3` with `p² + 1 ≡ 0 (mod 5)`, to `PSL(3, 3)`, or to a Suzuki group `Sz(2^p)` for an
odd prime `p`.

The statement here is weaker than the source in the first case (any finite field with at least
four elements is allowed).  Mathlib has no Suzuki groups, so the last case says that the group
has the structure `SuzukiFacts` of a Suzuki group, as established by M. Suzuki, *On a class of
doubly transitive groups*, Ann. of Math. 75 (1962), 105–145 (see the docstring of
`SuzukiFacts`). -/
def ThompsonClassification : Prop :=
  ∀ (T : Type) [Group T], MinimalSimple T →
    (∃ (F : Type) (_ : Field F) (_ : Fintype F), 4 ≤ Fintype.card F ∧
      Nonempty (T ≃* ProjectiveSpecialLinearGroup (Fin 2) F)) ∨
    Nonempty (T ≃* ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
    ∃ q : ℕ, SuzukiFacts T q

/-- Every minimal simple group has the bound, by Thompson's classification and
Proposition 16. -/
theorem hard_of_minimalSimple_of_thompson (thompson : ThompsonClassification)
    (hasse : HasseBoundCubic) {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (T : Type) [Group T]
    (hT : MinimalSimple T) : Hard m d T := by
  rcases thompson T hT with ⟨F, _, _, hF, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨q, hs⟩
  · exact (hasLabelClass_psl2 hasse F hF).hard_of_mulEquiv hm hd e
  · have hsimp : IsSimpleGroup T := hT.2.1
    have hsimple : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) :=
      e.symm.isSimpleGroup
    exact (hasLabelClass_psl33 hsimple).hard_of_mulEquiv hm hd e
  · exact (hasLabelClass_of_suzukiFacts hs).hard hm hd

/-- **Corollary 17.** Every finite group has the bound, for every `m ≥ 2` and `d ≥ 1`: there
are `c > 0` and `n₀` such that for `n ≥ n₀` and every `f : G → Bool` that is not constant on
some coset of a perfect normal subgroup, every circuit of depth at most three over `ZMod m`
with `d`-local input wires that computes `f` of the product has at least
`c n² / (log₂ n) ^ α` wires.  The hypotheses are Thompson's classification and the Hasse
bound. -/
theorem corollary17 (thompson : ThompsonClassification) (hasse : HasseBoundCubic) (m : ℕ)
    (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (G : Type) [Group G] [Finite G] :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : G → Bool, Sees f →
      ∀ Γ : GCircuit m (Fin n → G), Γ.Local d → (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) :=
  hard_of_minimalSimple
    (fun T _ hT => hard_of_minimalSimple_of_thompson thompson hasse hm hd T hT) G

end DepthThree

#print axioms DepthThree.hasLabelClass_psl2
#print axioms DepthThree.hard_of_minimalSimple_of_thompson
#print axioms DepthThree.corollary17
