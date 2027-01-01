module

public import PolyhedronRigidity

@[expose] public section
open MeasureTheory Set WithLp
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem box_volume (b : OrthonormalBasis (Fin d) ℝ E) (a c : Fin d → ℝ) :
    volume {x | ∀ k, ⟪b k, x⟫ ∈ Icc (a k) (c k)} =
      ∏ k, ENNReal.ofReal (c k - a k) := by
  let A := Set.univ.pi fun k => Icc (a k) (c k)
  have hm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hp := (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_repr
  have he : {x | ∀ k, ⟪b k, x⟫ ∈ Icc (a k) (c k)} = (ofLp ∘ b.repr) ⁻¹' A := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_preimage, A, mem_univ_pi, Function.comp_apply,
      OrthonormalBasis.repr_apply_apply]
  rw [he, hp.measure_preimage hm.nullMeasurableSet]
  unfold A
  rw [volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ => Real.volume_Icc

theorem signed_cube_volume {u : I → E} (hs : IsSignedONB u) {t : ℝ} (ht : 0 < t) :
    volume {x | ∀ i, ⟪u i, x⟫ ≤ t} = ENNReal.ofReal ((2 * t) ^ d) := by
  obtain ⟨b, e, hb⟩ := hs
  have he : {x | ∀ i, ⟪u i, x⟫ ≤ t} = {x | ∀ k, ⟪b k, x⟫ ∈ Icc (-t) t} := by
    ext x
    constructor
    · intro hx k
      have hp := hx (e (k, false))
      have hn := hx (e (k, true))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hp hn
      exact ⟨neg_le.mp hn, hp⟩
    · intro hx i
      obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective i
      rw [hb]
      split
      · rw [inner_neg_left]
        exact neg_le.mpr (hx k).1
      · exact (hx k).2
  rw [he, box_volume b (fun _ => -t) (fun _ => t)]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two ht.le)]

end GaussianOrthoplex
