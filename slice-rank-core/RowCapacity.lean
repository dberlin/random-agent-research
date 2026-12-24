module

public import DiagonalCap

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- Each row has its own quotient test. Simultaneously sketching the diagonal failures
makes the sketched tuples independent, even over a finite field. -/
theorem row_capacity {I V F J Z : Type} [Fintype I] [Fintype V] [Nonempty V]
    [Fintype J] [Fintype Z] [Field F] {A : Finset I} {t b : ℕ}
    (sep : Separates A V F t b) (T : J → Z → Table I V F) (dep : ∀ j z, On A (T j z))
    (c : Z → J → F) (G : Z → System A V F t)
    (diag : ∀ z w, (∑ j, c z j • T j w) ∈ (G z).space ↔ z ≠ w) :
    Fintype.card Z ≤ Fintype.card J * b ^ A.card := by
  let H (z : Z) := ∑ j, c z j • T j z
  have hH (z : Z) : On A (H z) := by
    intro x y h
    simp only [H, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (c z j • ·) (dep j z x y h)
  obtain ⟨P, S, hb, hs, hn⟩ := sep G H hH fun z h => (diag z z).mp h rfl
  let U : Submodule F (Table I V F) :=
    { carrier := {u | On A u}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {_ _} hu hv x y h => congrArg₂ (· + ·) (hu x y h) (hv x y h)
      smul_mem' := fun a _ hu x y h => congrArg (a • ·) (hu x y h) }
  let W := U.map (P.act A)
  have bound : Module.finrank F W ≤ b ^ A.card := by
    apply small_finrank W _ _ hb
    · rintro _ ⟨u, hu, rfl⟩
      exact P.localize (Finset.Subset.refl A) hu
    · rintro _ ⟨u, hu, rfl⟩
      exact hs (Finset.Subset.refl A) hu
  let R (w : Z) (j : J) : W := ⟨P.act A (T j w), T j w, dep j w, rfl⟩
  have independent : LinearIndependent F R := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    let test : (J → W) →ₗ[F] Table I V F :=
      ∑ j, c z j • W.subtype.comp (LinearMap.proj j)
    have evaluate (w : Z) : test (R w) = P.act A (∑ j, c z j • T j w) := by
      simp [test, LinearMap.sum_apply, R]
    let L := (P.image (G z)).space
    have eq := congrArg (L.mkQ.comp test) ha
    rw [map_sum, map_zero, Finset.sum_eq_single z] at eq
    · rw [map_smul, LinearMap.comp_apply, evaluate, smul_eq_zero] at eq
      exact eq.resolve_right fun h => hn z ((Submodule.Quotient.mk_eq_zero L).mp h)
    · intro w _ hw
      rw [map_smul, LinearMap.comp_apply, evaluate, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (P.map_mem (G z) ((diag z w).mpr hw.symm)),
        smul_zero]
    · simp
  refine independent.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype]
  simpa using Nat.mul_le_mul_left (Fintype.card J) bound

#print axioms row_capacity
end SliceCore.Block
