import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! Finite residue calculations for literal block projections. A block is
indexed by its contribution after the positional shift, not by its raw
residue. The modulus can be composite except in `offSlice_bijective`. -/
namespace ModularFactorBounds
open Finset

variable {r m : ℕ}

/-- Choose the j-th block with weighted residue z at bit position s. -/
def block (s j : ℕ) (z : ZMod r) : ℕ :=
  (((2 ^ s : ℕ) : ZMod r)⁻¹ * z).val + r * j

theorem block_lt [NeZero r] (s j J : ℕ) (hj : j < J) (z : ZMod r) :
    block s j z < r * J := by
  unfold block
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left r (show j + 1 ≤ J from hj))
  rw [Nat.mul_succ, Nat.add_comm (r * j)]
  exact Nat.add_lt_add_right (ZMod.val_lt _) _

theorem block_residue [NeZero r] (hr : Odd r) (s j : ℕ) (z : ZMod r) :
    ((2 ^ s * block s j z : ℕ) : ZMod r) = z := by
  unfold block
  rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ← mul_assoc,
    ZMod.coe_mul_inv_eq_one _ (hr.coprime_two_left.pow_left s), one_mul]

/-- Uniform residue and uniform lift index give exactly uniform blocks
on an interval truncated to a multiple of the modulus. -/
theorem block_bijective [NeZero r] (hr : Odd r) (s J : ℕ) :
    Function.Bijective (fun v : ZMod r × Fin J =>
      (⟨block s v.2 v.1, block_lt s v.2 J v.2.isLt v.1⟩ : Fin (r * J))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [ZMod.card]⟩
  rintro ⟨z, j⟩ ⟨z', j'⟩ h
  have he : block s j z = block s j' z' := congrArg Fin.val h
  have hz : z = z' := by
    rw [← block_residue hr s j z, he, block_residue hr]
  subst z'
  unfold block at he
  have hj : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos r) (Nat.add_left_cancel he))
  rw [hj]

/-- x is the set of coordinates carrying a one. -/
def selected (x : Finset (Fin m)) (a : ZMod r) (b : Fin m → ZMod r) (i : Fin m) : ZMod r :=
  b i + if i ∈ x then a else 0

def pivot (c : ZMod r) (t : ℕ) (a : ZMod r) (b : Fin m → ZMod r) : ZMod r :=
  -(c + a * t + ∑ i, b i)

theorem selected_bijective [NeZero r] (x : Finset (Fin m)) (a : ZMod r) :
    Function.Bijective (selected x a) := by
  apply Finite.injective_iff_bijective.mp
  intro b b' h
  exact funext fun i => add_right_cancel (congrFun h i)

theorem residue_sum (x : Finset (Fin m)) (c : ZMod r) (t : ℕ) (a : ZMod r)
    (b : Fin m → ZMod r) :
    c + pivot c t a b + ∑ i, selected x a b i = a * (x.card - (t : ZMod r)) := by
  simp only [pivot, selected, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- For fixed slope, the residual vector ranges once over the whole
prescribed affine slice, including the zero slice when x.card = t. -/
theorem slice_unique [NeZero r] (x : Finset (Fin m)) (c : ZMod r) (t : ℕ)
    (a u : ZMod r) (v : Fin m → ZMod r)
    (h : c + u + ∑ i, v i = a * (x.card - (t : ZMod r))) :
    ∃! b, pivot c t a b = u ∧ selected x a b = v := by
  obtain ⟨b, hb⟩ := (selected_bijective x a).surjective v
  refine ⟨b, ⟨?_, hb⟩, fun b' h' => (selected_bijective x a).injective (h'.2.trans hb.symm)⟩
  have eq := residue_sum x c t a b
  rw [hb, ← h] at eq
  exact add_left_cancel (add_right_cancel eq)

/-- Away from the target weight even the slope is determined by the
output residues. Thus the joint map preserves the uniform distribution. -/
theorem offSlice_bijective [Fact r.Prime] (x : Finset (Fin m)) (c : ZMod r) (t : ℕ)
    (hm : m < r) (ht : t ≤ m) (hne : x.card ≠ t) :
    Function.Bijective (fun ab : ZMod r × (Fin m → ZMod r) =>
      (pivot c t ab.1 ab.2, selected x ab.1 ab.2)) := by
  have hx : x.card < r := lt_of_le_of_lt (by simpa using x.card_le_univ) hm
  have hu : (x.card : ZMod r) - t ≠ 0 := sub_ne_zero.mpr fun he => by
    apply hne
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt (ht.trans_lt hm)]
      using congrArg ZMod.val he
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a, b⟩ ⟨a', b'⟩ he
  obtain ⟨hp, hs⟩ := Prod.mk.inj he
  have ha : a = a' := by
    apply mul_right_cancel₀ hu
    rw [← residue_sum x c t a b, ← residue_sum x c t a' b', hp, hs]
  subst a'
  exact Prod.ext rfl ((selected_bijective x a).injective hs)

/-- Assemble the fixed part, the pivot block and the m variable blocks.
With disjoint bit ranges, each variable block chooses between two words. -/
def number (x : Finset (Fin m)) (C t s₀ j₀ : ℕ) (s j : Fin m → ℕ)
    (a : ZMod r) (b : Fin m → ZMod r) : ℕ :=
  C + 2 ^ s₀ * block s₀ j₀ (pivot C t a b) +
    ∑ i, 2 ^ s i * block (s i) (j i) (selected x a b i)

theorem number_residue [NeZero r] (hr : Odd r) (x : Finset (Fin m))
    (C t s₀ j₀ : ℕ) (s j : Fin m → ℕ) (a : ZMod r) (b : Fin m → ZMod r) :
    (number x C t s₀ j₀ s j a b : ZMod r) = a * (x.card - (t : ZMod r)) := by
  unfold number
  rw [Nat.cast_add, Nat.cast_add, block_residue hr, Nat.cast_sum]
  simp only [block_residue hr, residue_sum]

theorem divides_onSlice [NeZero r] (hr : Odd r) (x : Finset (Fin m))
    (C t s₀ j₀ : ℕ) (s j : Fin m → ℕ) (a : ZMod r) (b : Fin m → ZMod r)
    (h : x.card = t) : r ∣ number x C t s₀ j₀ s j a b := by
  rw [← ZMod.natCast_eq_zero_iff, number_residue hr, h, sub_self, mul_zero]

end ModularFactorBounds
