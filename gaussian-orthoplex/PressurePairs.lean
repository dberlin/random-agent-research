module

public import Mathlib

@[expose] public section
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def IsSignedONB (u : I → E) : Prop :=
  ∃ b : OrthonormalBasis (Fin d) ℝ E, ∃ e : Fin d × Bool ≃ I,
    ∀ k s, u (e (k, s)) = if s then -b k else b k

private theorem pair_enumeration (m : I → I) (hm : Function.Involutive m)
    (hne : ∀ i, m i ≠ i) :
    ∃ e : Fin d × Bool ≃ I, ∀ k, e (k, true) = m (e (k, false)) := by
  let L := {i : I // i < m i}
  let f : L × Bool → I := fun x => if x.2 then m x.1.val else x.1.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ h
      have hi := i.property
      have hj := j.property
      change i.val < m i.val at hi
      change j.val < m j.val at hj
      cases a <;> cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      · exact Prod.ext (Subtype.ext h) rfl
      · rw [h, hm] at hi
        exact (not_lt_of_ge hi.le hj).elim
      · rw [← h, hm] at hj
        exact (not_lt_of_ge hi.le hj).elim
      · exact Prod.ext (Subtype.ext (hm.injective h)) rfl
    · intro i
      rcases lt_or_gt_of_ne (hne i) with h | h
      · exact ⟨(⟨m i, by rwa [hm]⟩, true), hm i⟩
      · exact ⟨(⟨i, h⟩, false), rfl⟩
  let p := Equiv.ofBijective f hf
  have hc := Fintype.card_congr p
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
  let a : Fin d ≃ L := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  exact ⟨(Equiv.prodCongr a (Equiv.refl Bool)).trans p, fun _ => rfl⟩

theorem signedONB_of_pairs {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (m : I → I) (hneg : ∀ i, u (m i) = -u i) (hne : ∀ i, m i ≠ i)
    (horth : ∀ i j, i ≠ j → i ≠ m j → ⟪u i, u j⟫ = 0) : IsSignedONB u := by
  have hm : Function.Involutive m := by
    intro i
    by_contra h
    have ho := horth (m (m i)) i h (hne (m i))
    rw [hneg, hneg, neg_neg, real_inner_self_eq_norm_sq, hu, one_pow] at ho
    exact one_ne_zero ho
  obtain ⟨e, he⟩ := pair_enumeration m hm hne
  let v (k : Fin d) := u (e (k, false))
  have hv : Orthonormal ℝ v := by
    refine ⟨fun _ => hu _, fun i j hij => horth _ _ ?_ ?_⟩
    · exact fun h => hij (congrArg Prod.fst (e.injective h))
    · rw [← he]
      exact fun h => hij (congrArg Prod.fst (e.injective h))
  have hsp := hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨OrthonormalBasis.mk hv hsp.ge, e, fun k s => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  cases s
  · rfl
  · simp only [he, hneg, ↓reduceIte, v]

end GaussianOrthoplex
