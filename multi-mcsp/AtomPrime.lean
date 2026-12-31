module

public import MachineLang
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset Classical

def floorPrime (v m : ℕ) := max 1 (m.choose 2 * Nat.clog 2 v)

lemma exists_prime (a : ℕ) (ha : 1 ≤ a) : ∃ p, a < p ∧ Nat.Prime p := by
  obtain ⟨p,hp,lt,_⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  exact ⟨p,lt,hp⟩

/-- This choice is the first successful trial, not an arbitrary witness
    to Bertrand's theorem. -/
def modulus (v m : ℕ) := Nat.find (exists_prime (floorPrime v m) (le_max_left ..))

lemma modulus_spec (v m : ℕ) :
    let a := floorPrime v m
    a < modulus v m ∧ (modulus v m).Prime ∧ modulus v m ≤ 2*a ∧
      ∀ p, a < p → p.Prime → modulus v m ≤ p := by
  let a := floorPrime v m
  have pos : 1 ≤ a := le_max_left ..
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have first (q) (h : a < q) (hq : Nat.Prime q) : modulus v m ≤ q :=
    Nat.find_min' (exists_prime a pos) ⟨h,hq⟩
  have e : a < modulus v m ∧ (modulus v m).Prime := Nat.find_spec (exists_prime a pos)
  exact ⟨e.1,e.2,(first p lo hp).trans hi,first⟩

variable {X : Type} {Γ : X → Env} {v m : X → ℕ}

lemma ceiling (hv : N Γ v) : N Γ (fun x => Nat.clog 2 (v x)) := by
  refine (((hv.le (N.const 1)).ite (N.const 0)
    (((N.const 2).log (hv.sub (N.const 1))).add (N.const 1)))).congr fun x => ?_
  split
  · rename_i small
    exact (Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by simpa using small))).symm
  · rename_i big
    apply Nat.le_antisymm
    · exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega)
        (by have := Nat.le_pow_clog (by decide : 1 < 2) (v x); omega))
    · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v x - 1)
      omega

lemma floor_code (hv : N Γ v) (hm : N Γ m) : N Γ (fun x => floorPrime (v x) (m x)) := by
  have a := (((hm.mul (hm.sub (N.const 1))).div (N.const 2)).mul (ceiling hv))
  refine (((N.const 1).le a).ite a (N.const 1)).congr fun x => ?_
  rw [floorPrime,Nat.choose_two_right]
  split
  · exact (max_eq_right (by assumption)).symm
  · exact (max_eq_left (le_of_not_ge (by assumption))).symm

lemma prime_code (hv : N Γ v) : P Γ (fun x => Nat.Prime (v x)) := by
  let i := N.idx Γ v
  have tests := hv.all (fun x j => 2 ≤ j.val → v x % j.val ≠ 0)
    (((N.const 2).le i).imp (((hv.up v).mod i).eq (N.const 0)).not)
  refine (((N.const 2).le hv).and tests).congr fun x => ?_
  rw [Nat.prime_def_lt']
  exact and_congr_right fun _ => ⟨fun h j lo hi bad =>
    h ⟨j,hi⟩ lo (Nat.mod_eq_zero_of_dvd bad),fun h j lo e => h _ lo j.isLt (Nat.dvd_of_mod_eq_zero e)⟩

end Multi.UnorderedGap.Atoms
