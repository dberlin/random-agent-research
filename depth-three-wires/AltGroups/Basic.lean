import Mathlib
import MinimalSimple
import SmallGroups.Basic

/-!
# Label classes of alternating groups and of `PSL(3,4)`: the common part

The certificate lemma `SmallGroups.hasLabelClass_of_cert` is specialized to

* `S = G = alternatingGroup (Fin n)` with `π = id` and exact identities (`hasLabelClass_alt`;
  simplicity is Mathlib's `alternatingGroup.isSimpleGroup`);
* `S = SL(3, K)`, `G = PSL(3, F)` for `K ≃+* F`, with identities up to the scalar matrices
  `ω`, `ω²` of a cube root of unity (`hasLabelClass_sl3`), over the computable field `K4` with four
  elements.
-/

namespace DepthThree
namespace AltGroups

open Function Equiv SmallGroups

/-- A permutation of `Fin n` from explicit forward and inverse tables. -/
def mkPerm {n : ℕ} (f g : Fin n → Fin n) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) :
    Perm (Fin n) := ⟨f, g, h1, h2⟩

/-- The alternating group on `n` points, as the group in which the computations are done. -/
abbrev AltS (n : ℕ) : Type := alternatingGroup (Fin n)

instance (n : ℕ) (p : Perm (Fin n)) : Decidable (p ∈ alternatingGroup (Fin n)) :=
  decidable_of_iff (Perm.sign p = 1) Perm.mem_alternatingGroup.symm

/-- **Label class of `A_n`, `n ≥ 5`,** from certificates with exact identities. -/
theorem hasLabelClass_alt {n : ℕ} (hn : 5 ≤ n) {k : ℕ} (rep : Fin k → AltS n)
    (hc : ∀ i, Cert E1 rep (rep i)) (hne : ∃ i, rep i ≠ 1) :
    HasLabelClass (alternatingGroup (Fin n)) :=
  haveI : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  hasLabelClass_of_cert (MonoidHom.id _) surjective_id E1 (fun _ _ h => h) rep hc hne

/-! ### `SL₃` up to scalars -/

section SL3

open Matrix

variable {K F : Type} [CommRing K] [CommRing F]

/-- Equality in `SL₃` up to one of two given elements (the two nontrivial scalar matrices). -/
def EZ (z₁ z₂ : SpecialLinearGroup (Fin 3) K) (x y : SpecialLinearGroup (Fin 3) K) : Prop :=
  x = y ∨ x = z₁ * y ∨ x = z₂ * y

instance [DecidableEq K] (z₁ z₂ : SpecialLinearGroup (Fin 3) K) : DecidableRel (EZ z₁ z₂) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ x = z₁ * y ∨ x = z₂ * y))

theorem proj_eq_of_EZ (e : K ≃+* F) {z₁ z₂ : SpecialLinearGroup (Fin 3) K}
    (h₁ : z₁ ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K))
    (h₂ : z₂ ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K))
    (x y : SpecialLinearGroup (Fin 3) K) (h : EZ z₁ z₂ x y) :
    proj e x = proj e y := by
  rcases h with rfl | rfl | rfl
  · rfl
  · rw [map_mul, (proj_eq_one_iff e z₁).2 h₁, one_mul]
  · rw [map_mul, (proj_eq_one_iff e z₂).2 h₂, one_mul]

/-- **Label class of `PSL(3, F)`** from certificates over a ring `K ≃+* F`, with identities up to
two central elements. -/
theorem hasLabelClass_sl3 (e : K ≃+* F)
    [IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 3) F)]
    {z₁ z₂ : SpecialLinearGroup (Fin 3) K}
    (h₁ : z₁ ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K))
    (h₂ : z₂ ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K))
    {k : ℕ} (rep : Fin k → SpecialLinearGroup (Fin 3) K) (hc : ∀ i, Cert (EZ z₁ z₂) rep (rep i))
    (hne : ∃ (i : Fin k) (x : SpecialLinearGroup (Fin 3) K), rep i * x ≠ x * rep i) :
    HasLabelClass (ProjectiveSpecialLinearGroup (Fin 3) F) := by
  obtain ⟨i, x, hx⟩ := hne
  exact hasLabelClass_of_cert (proj e) (proj_surjective e) (EZ z₁ z₂) (proj_eq_of_EZ e h₁ h₂) rep hc
    ⟨i, proj_ne_one e hx⟩

end SL3

/-! ### A computable field with four elements -/

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- The field `𝔽₂[ω]`, `ω² = 1 + ω`, with four elements; `⟨a, b⟩` is `a + b ω`. -/
abbrev K4 : Type := QuadraticAlgebra (ZMod 2) 1 1

instance : Fintype K4 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm

theorem card_K4 : Fintype.card K4 = 4 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (1 : ZMod 2) 1)]
  simp

open Matrix

/-- The scalar matrix `ω` of `SL(3, K4)`. -/
def zω : SpecialLinearGroup (Fin 3) K4 :=
  ⟨!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], by decide⟩

/-- The scalar matrix `ω² = 1 + ω` of `SL(3, K4)`. -/
def zω2 : SpecialLinearGroup (Fin 3) K4 :=
  ⟨!![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩], by decide⟩

theorem zω_mem_center : zω ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K4) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  exact ⟨⟨0, 1⟩, by decide, by decide⟩

theorem zω2_mem_center : zω2 ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K4) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  exact ⟨⟨1, 1⟩, by decide, by decide⟩

/-- Equality in `SL(3, K4)` up to the centre `{1, ω, ω²}`. -/
abbrev E3 : SpecialLinearGroup (Fin 3) K4 → SpecialLinearGroup (Fin 3) K4 → Prop := EZ zω zω2

end AltGroups
end DepthThree
