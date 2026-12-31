module

public import ParityCompressed
import all ParityShort

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open Finset LocalRead
variable {m : ℕ}

abbrev Bits (m : ℕ) := Fin m → Bool

def tag (b : Bool) : ℝ := if b then -1 else 1

lemma tag_xor (a b : Bool) : tag (a ^^ b) = tag a * tag b := by
  cases a <;> cases b <;> norm_num [tag]

lemma tag_eq (a b : Bool) : tag a = tag b ↔ a = b := by
  cases a <;> cases b <;> norm_num [tag]

def read (u : Bits m) (j : ℕ) : Bool := if h : j < m then u ⟨j,h⟩ else false

def decode (u : Bits m) : Mask m where
  val x := ∏ j ∈ univ.filter (fun i => u i), -sgn (x.testBit j.val)
  zero := by simp [sgn]
  add x y := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [Nat.testBit_xor]
    cases x.testBit j.val <;> cases y.testBit j.val <;> simp [sgn]
  trunc x := by
    apply prod_congr rfl
    intro j _
    simp [Nat.testBit_mod_two_pow,j.isLt]

def encode (f : Mask m) : Bits m := fun j => decide (f.val (2^j.val) = -1)

lemma at_bit (u : Bits m) (j : ℕ) : (decode u).val (2^j) = tag (read u j) := by
  change (∏ a ∈ univ.filter (fun i => u i), -sgn ((2^j : ℕ).testBit a.val)) = _
  rw [prod_filter]
  by_cases h : j < m
  · rw [prod_eq_single (⟨j,h⟩ : Fin m)]
    · simp only [read,dite_eq_left h]
      cases u ⟨j,h⟩ <;> norm_num [tag,sgn]
    · intro a _ ne
      have ha : j ≠ a.val := fun e => ne (Fin.ext e.symm)
      simp [ha,sgn]
    · simp
  · rw [prod_eq_one]
    · simp [tag,read,h]
    · intro a _
      have ha : j ≠ a.val := by omega
      simp [ha,sgn]

lemma at_position (u : Bits m) (i : Fin m) : (decode u).val (2^i.val) = tag (u i) := by
  rw [at_bit,read,dite_eq_left i.isLt]

lemma mask_ext {a b : Mask m} (e : ∀ i : Fin m, a.val (2^i.val) = b.val (2^i.val)) : a = b := by
  have h : a.val = b.val := funext (agree a b e)
  cases a; cases b
  cases h
  rfl

theorem roundtrip (f : Mask m) : decode (encode f) = f := by
  apply mask_ext
  intro j
  rw [at_position,encode]
  by_cases h : f.val (2^j.val) = -1
  · rw [decide_eq_true h]; exact h.symm
  · rw [decide_eq_false h]; exact (f.sign _ h).symm

theorem unpack (u : Bits m) : encode (decode u) = u := by
  funext i
  simp only [encode,at_position]
  cases u i <;> norm_num [tag]

lemma root (u : Bits m) : read u 0 = true ↔ (decode u).val 1 = -1 := by
  have h := at_bit u 0
  rw [pow_zero] at h
  rw [h]
  exact (tag_eq (read u 0) true).symm

end PartialComposition.Secret.Linear.ParityPrice.Tariff
