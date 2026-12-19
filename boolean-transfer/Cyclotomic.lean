module
public import Polar
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.NumberTheory.Multiplicity

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Polynomial Module

/-- Exact 3-adic lifting of the order of four. -/
theorem lift_four (j : ℕ) : padicValNat 3 (4^(3^j) - 1) = j + 1 := by
  rw [Nat.padicValNat_def]
  have h := Nat.multiplicity_pow_sub_pow (show Odd 3 from ⟨1,rfl⟩) (by decide : 1 < 4)
    (by decide) (by decide) (show (3:ℕ)^j ≠ 0 by positivity)
  rw [one_pow, Nat.multiplicity_prime_pow, show 4-1=3 by rfl, Nat.multiplicity_self (by decide)] at h
  exact h.trans (Nat.add_comm _ _)

theorem binary_order (j : ℕ) (hc : Nat.Coprime 2 (3^(j+1))) :
    orderOf (ZMod.unitOfCoprime 2 hc) = 2 * 3^j := by
  let u := ZMod.unitOfCoprime 2 hc
  have he : Nat.totient (3^(j+1)) = 2*3^j := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega)]; simp [mul_comm]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← he]; exact ZMod.pow_totient _
  intro p hp hp' hpw
  have hpow : (2:ℕ)^(2*3^j/p) ≡ 1 [MOD 3^(j+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val hpw
  rcases hp.dvd_mul.mp hp' with h2|h3
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2; subst p
    rw [Nat.mul_div_cancel_left _ (by decide)] at hpow
    have hm := hpow.of_dvd (dvd_pow_self 3 (by omega : j+1 ≠ 0))
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
      show ((2:ℕ) : ZMod 3) = -1 by decide, ((show Odd 3 from ⟨1,rfl⟩).pow).neg_one_pow] at hm
    exact (by decide : (-1:ZMod 3) ≠ 1) hm
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3); subst p
    cases j with
    | zero => exact (by decide : ¬3 ∣ 3^0) h3
    | succ j =>
      rw [pow_succ 3 j, ← mul_assoc, Nat.mul_div_cancel _ (by decide), pow_mul,
        show (2:ℕ)^2 = 4 by rfl] at hpow
      have hlt : 1 < 4^(3^j) := Nat.one_lt_pow (by positivity) (by decide)
      have hv := (Nat.modEq_iff_dvd' hlt.le).mp hpow.symm
      rw [multiplicity_dvd_iff_le (by omega : 4^(3^j)-1 ≠ 0), ← Nat.padicValNat_def, lift_four] at hv
      omega

def modulus (j : ℕ) := cyclotomic (3^(j+1)) Bit

theorem modulus_eq (j : ℕ) : modulus j = X^(2*3^j) + X^(3^j) + 1 := by
  unfold modulus
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, mul_comm 2, pow_mul]
  simp; ring

theorem modulus_degree (j : ℕ) : (modulus j).natDegree = 2 * 3^j := by
  unfold modulus; rw [natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_three (by omega)]
  simp [mul_comm]

theorem modulus_irreducible (j : ℕ) : Irreducible (modulus j) := by
  have h : ¬ 2 ∣ 3^(j+1) := fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
  exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree h dvd_rfl
    ((modulus_degree j).trans (binary_order j _).symm)

instance modulusFact (j : ℕ) : Fact (Irreducible (modulus j)) := ⟨modulus_irreducible j⟩

abbrev Extension (j : ℕ) := AdjoinRoot (modulus j)

instance extensionChar (j : ℕ) : CharP (Extension j) 2 where
  cast_eq_zero_iff n := by
    have hi := (algebraMap Bit (Extension j)).injective
    rw [← map_natCast (algebraMap Bit (Extension j)), ← map_zero (algebraMap Bit (Extension j)),
      hi.eq_iff, CharP.cast_eq_zero_iff Bit 2]

def powerCoords (j : ℕ) : Basis (Fin (2*3^j)) Bit (Extension j) :=
  let h := (modulus_irreducible j).ne_zero
  (AdjoinRoot.powerBasis h).basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim h).trans (modulus_degree j)))

theorem powerCoords_apply (j : ℕ) (i : Fin (2*3^j)) :
    powerCoords j i = AdjoinRoot.root (modulus j) ^ i.val := by
  unfold powerCoords; dsimp only
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl

#print axioms modulus_irreducible
#print axioms powerCoords_apply
end BooleanTransfer
