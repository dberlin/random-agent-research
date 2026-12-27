module

public import Thm6_DimensionDegree

/-!
# Theorem 6: the table-dependent coefficients

Separate the address-only terms and the table-dependent constant. Each
remaining term uses at least one table variable and at most `k` addresses.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor

open Finset Thm6S
open scoped Classical

noncomputable section

variable {a z M k : ℕ}

/-- Number of nonconstant address monomials of degree at most `k`. -/
def L (k z : ℕ) : ℕ := ∑ j ∈ Icc 1 k, z.choose j

/-- The least dimension supporting `M` nonconstant coefficients. -/
def a₀ (k M : ℕ) : ℕ := sInf {z : ℕ | M ≤ L k z}

theorem a₀_le (h : M ≤ L k z) : a₀ k M ≤ z :=
  Nat.sInf_le (s := {z : ℕ | M ≤ L k z}) h

theorem a₀_spec (hk : 1 ≤ k) (M : ℕ) : M ≤ L k (a₀ k M) := by
  have h : M ≤ L k M := by
    simpa [L] using single_le_sum (f := fun j => M.choose j) (s := Icc 1 k)
      (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hk⟩ : 1 ∈ Icc 1 k)
  exact Nat.sInf_mem (s := {z : ℕ | M ≤ L k z}) ⟨M, h⟩

private theorem twice_L_two (z : ℕ) : 2 * L 2 z = z * (z + 1) := by
  have hs : Icc 1 (2 : ℕ) = {1, 2} := by decide
  simp only [L, hs, sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.choose_one_right]
  induction z with
  | zero => simp
  | succ z ih =>
    rw [show (z + 1).choose 2 = z.choose 1 + z.choose 2 from Nat.choose_succ_succ z 1,
      Nat.choose_one_right]
    nlinarith

/-- Exact quadratic threshold, including `M = 0`. -/
theorem a₀_two (M : ℕ) : a₀ 2 M = ⌈(Real.sqrt (1 + 8 * M) - 1) / 2⌉₊ := by
  have h (z : ℕ) : ⌈(Real.sqrt (1 + 8 * M) - 1) / 2⌉₊ ≤ z ↔ M ≤ L 2 z := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sub_le_iff_le_add,
      Real.sqrt_le_iff, and_iff_right (by positivity)]
    have e : 2 * (L 2 z : ℝ) = z * ((z : ℝ) + 1) := by exact_mod_cast twice_L_two z
    rw [← Nat.cast_le (α := ℝ)]
    constructor <;> intro h' <;> nlinarith
  exact le_antisymm (a₀_le ((h _).mp le_rfl)) ((h _).mpr (a₀_spec (by decide) M))

def supports (k z : ℕ) : Finset (Finset (Fin z)) :=
  univ.filter fun u => u.card ∈ Icc 1 k

/-- One bit per nonempty support of size at most `k`. -/
abbrev Label (k z : ℕ) := ↥(supports k z) → ZMod 2

theorem card_label (k z : ℕ) : Fintype.card (Label k z) = 2 ^ L k z := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  congr 1
  rw [card_eq_sum_card_fiberwise (s := supports k z) (f := fun u : Finset (Fin z) => u.card)
    (t := Icc 1 k) (fun _ hu => (mem_filter.mp hu).2)]
  refine sum_congr rfl fun j hj => ?_
  have h : ((supports k z).filter fun u => u.card = j) = powersetCard j univ := by
    ext u
    simp only [supports, mem_filter, mem_univ, true_and, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj, h⟩⟩
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

def evaluate (p : Label k z) (x : Vec z) : ZMod 2 :=
  ∑ u : ↥(supports k z), p u * ∏ i ∈ u.val, x i

private theorem split_degree {f : Vec z → Vec M → ZMod 2} (h : JointDegree (k + 1) f) :
    ∃ (base : Vec z → ZMod 2) (flip : Vec M → ZMod 2) (label : Vec M → Label k z),
      ∀ x y, f x y = flip y + (base x + evaluate (label y) x) := by
  induction h with
  | mono u v c h =>
    by_cases hv : v = ∅
    · refine ⟨fun x => c * ∏ i ∈ u, x i, 0, 0, ?_⟩
      simp [hv, evaluate]
    by_cases hu : u = ∅
    · refine ⟨0, fun y => c * ∏ j ∈ v, y j, 0, ?_⟩
      simp [hu, evaluate]
    have hu' : u ∈ supports k z := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hv)
      exact mem_filter.mpr ⟨mem_univ _, mem_Icc.mpr (by omega)⟩
    let t : ↥(supports k z) := ⟨u, hu'⟩
    refine ⟨0, 0, fun y w => if t = w then c * ∏ j ∈ v, y j else 0, ?_⟩
    intro x y
    simp [evaluate, ite_mul, t]
    ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a, b, p, hp⟩ := ih₁
    obtain ⟨a', b', p', hp'⟩ := ih₂
    refine ⟨a + a', b + b', p + p', ?_⟩
    intro x y
    simp only [Pi.add_apply, hp, hp', evaluate, add_mul, sum_add_distrib]
    ring

/-- All higher address terms are common to the tables. The only variation
apart from a global flip is the indicated list of nonconstant coefficients. -/
theorem Network.expansion (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a) :
    ∃ (base : Vec z → ZMod 2) (flip : Vec M → ZMod 2) (label : Vec M → Label k z),
      ∀ x y, C.bit (D x) y = flip y + (base x + evaluate (label y) x) :=
  split_degree (C.degree D)

/-- After flipping one sign per table, at most `2^L` patterns remain. The
chart is arbitrary, so this applies also after any further affine restriction. -/
theorem Network.patterns (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a) :
    ∃ flip : Vec M → ZMod 2,
      (univ.image fun y => fun x => sgn (flip y) * sgn (C.bit (D x) y)).card ≤ 2 ^ L k z := by
  obtain ⟨base, flip, label, h⟩ := C.expansion D
  let pattern (p : Label k z) (x : Vec z) := sgn (base x + evaluate p x)
  refine ⟨flip, le_trans (b := (univ.image pattern).card) (card_le_card ?_) ?_⟩
  · intro f hf
    obtain ⟨y, -, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨label y, mem_univ _, ?_⟩
    funext x
    rw [h, sgn_add, ← mul_assoc, sgn_mul_self, one_mul]
  · exact card_image_le.trans (by rw [card_univ, card_label])

#print axioms a₀_two
#print axioms Network.expansion
#print axioms Network.patterns

end

end SelectiveLookup.Thm6.AffineXor
