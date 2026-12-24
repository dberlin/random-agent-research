module

public import ScalarTower
public import SubfieldCapacity
public import ExtractRows
public import Coefficients
public import FactorRows
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F J : Type} [Field F] [Fintype I] [Fintype V] [Nonempty V] [Fintype J]

/-- All scalar extractions of all extension-field witnesses fit in a single
small ground-field space, with no separability assumption. -/
theorem coefficient_bound (A : Finset I) (t : ℕ) (T : J → V → Table I V F)
    (dep : ∀ j v, On A (T j v)) :
    Module.finrank F (Submodule.span F {y | Coefficient A t T y}) ≤
      Fintype.card J * cost (t+1) A.card := by
  obtain ⟨b, sub, spans, li⟩ := exists_linearIndependent F {y | Coefficient A t T y}
  let _ : Finite b := li.finite
  let _ : Fintype b := Fintype.ofFinite b
  rw [← spans, ← (show Set.range ((↑) : b → V → F) = b from Subtype.range_coe),
    finrank_span_eq_card li]
  obtain ⟨r, dual⟩ := factor_dual _ li
  obtain ⟨K, _, h, d, c, G, H, f, lin, val, onH, out, mem⟩ :=
    combine_coefficients T (fun z : b => z.val) (fun z => sub z.property)
  obtain ⟨L, _, i, B, _, D, base, comm, ext⟩ := scalar_tower h d lin
  choose M reflect using fun z => transfer_failure i (le_refl t) (G z)
  let k := i.comp h
  let U (j : J) (v : V) : Table I V L := fun x => k (T j v x)
  let W (z : b) : Table I V L := fun x => i (H z x)
  have good (z : b) : On A (W z) := fun x y e => congrArg i (onH z x y e)
  obtain ⟨P, S, size, small, keep, inside⟩ := simultaneous_over A t B M W good
    (fun z hz => out z ((reflect z _).mp hz))
  let R (w : b) (j : J) := ∑ v, k (r w v) • U j v
  have active (w : b) (j : J) : On A (R w j) := by
    intro x y he
    simp only [R, U, Finset.sum_apply, Pi.smul_apply, dep _ _ x y he]
  have ground (w : b) (j : J) (x : I → V) : R w j x ∈ B := by
    simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact B.sum_mem fun v _ => B.mul_mem (base _) (base _)
  rw [cost, pow_mul]
  apply subfield_capacity B S size (fun w j => P.act A (R w j))
    (fun w j => P.localize (Finset.Subset.refl _) (active w j))
    (fun w j => small (Finset.Subset.refl _) (active w j))
    (fun w j => inside _ (ground w j))
  intro a ha hz z
  refine extract_row P (M z) (W z) (keep z) k B base (D z) (comm z) U
    (fun j => i (c z j)) (fun v => i (f z v)) ?_ r z ?_ a ha hz
  · intro v
    have m := (reflect z _).mpr (mem z v)
    convert m using 1
    funext x
    simp only [U, W, k, RingHom.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, map_sub, map_sum, map_mul]
  · intro w
    by_cases e : z = w <;>
      simpa [ext, val, k, e] using congrArg (fun x => i (h x)) (dual z w)

#check coefficient_bound
#print axioms coefficient_bound
end SliceCore.Block
