module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F J K Z : Type} [Field F] [Field K] [Fintype J] {A : Finset I} {t : ℕ}

/-- Each coefficient vector may come from a different extension, mixture and system. -/
def Coefficient (A : Finset I) (t : ℕ) (T : J → V → Table I V F) (y : V → F) : Prop :=
  ∃ (E : Type) (_ : Field E) (g : F →+* E) (c : J → E) (l : ℕ) (_ : l ≤ t)
    (G : System A V E l) (H : Table I V E) (f : V → E) (p : E →+ F),
    On A H ∧ H ∉ G.space ∧ (∀ v, (∑ j, c j • (fun x => g (T j v x))) - f v • H ∈ G.space) ∧
    (∀ a x, p (g a * x) = a * p x) ∧ ∀ v, p (f v) = y v

/-- A common field for the linear membership tests; the coefficient operators need
only be additive and commute with the ground field. -/
theorem combine_coefficients [Fintype Z] (T : J → V → Table I V F) (y : Z → V → F)
    (wit : ∀ z, Coefficient A t T (y z)) :
    ∃ (L : Type) (_ : Field L) (h : F →+* L) (d : Z → L →+ L) (c : Z → J → L)
      (G : Z → System A V L t) (H : Z → Table I V L) (f : Z → V → L),
      (∀ z a x, d z (h a * x) = h a * d z x) ∧ (∀ z v, d z (f z v) = h (y z v)) ∧
      (∀ z, On A (H z)) ∧ (∀ z, H z ∉ (G z).space) ∧
      ∀ z v, (∑ j, c z j • (fun x => h (T j v x))) - f z v • H z ∈ (G z).space := by
  unfold Coefficient at wit
  choose E inst g c l len G H f p dep out mem lin val using wit
  let _ : ∀ z, Field (E z) := inst
  obtain ⟨L, _, _, h, e, agree⟩ := amalgam E g
  choose r back mul using fun z => retract_field (e z)
  choose M reflect using fun z => transfer_failure (e z) (len z) (G z)
  let d (z : Z) := h.toAddMonoidHom.comp ((p z).comp (r z))
  have he (z : Z) (a : F) : e z (g z a) = h a := DFunLike.congr_fun (agree z) a
  refine ⟨L, inferInstance, h, d, fun z j => e z (c z j), M, fun z x => e z (H z x),
    fun z v => e z (f z v), ?_, ?_, ?_, ?_, ?_⟩
  · intro z a x
    change h (p z (r z (h a * x))) = h a * h (p z (r z x))
    rw [← he z a, mul, lin, map_mul, he]
  · intro z v
    change h (p z (r z (e z (f z v)))) = _
    rw [back, val]
  · exact fun z x w hw => congrArg (e z) (dep z x w hw)
  · exact fun z hz => out z ((reflect z _).mp hz)
  · intro z v
    have eq := (reflect z _).mpr (mem z v)
    convert eq using 1
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sub,
      map_sum, map_mul, he]

#print axioms combine_coefficients
end SliceCore.Block
