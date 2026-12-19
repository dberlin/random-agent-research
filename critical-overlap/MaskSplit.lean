module
public import CriticalSource

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Finset

/-- The restrictions of a reveal mask to two successive blocks have the
product law, including when either block has length zero. -/
theorem mask_split (s : CriticalSource) (a b : ℕ) (F : Mask a → ℝ) (G : Mask b → ℝ) :
    average (s.mask (a+b)) (fun m =>
      F (m.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn) *
      G (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn)) =
      average (s.mask a) F * average (s.mask b) G := by
  let cut (m : Mask (a+b)) : Mask a × Mask b :=
    (m.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn,
     m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn)
  have hc : Function.Bijective cut := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Mask, Fintype.card_finset, pow_add]⟩
    intro m m' h
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simpa only [cut, mem_preimage] using Finset.ext_iff.mp (congrArg Prod.fst h) j
    · simpa only [cut, mem_preimage] using Finset.ext_iff.mp (congrArg Prod.snd h) k
  let H (u : Mask a × Mask b) := s.mask a u.1 * F u.1 * (s.mask b u.2 * G u.2)
  calc
    _ = ∑ u, H u := by
      refine Fintype.sum_equiv (Equiv.ofBijective cut hc) _ H (fun m => ?_)
      have hw : s.mask (a+b) m = s.mask a (cut m).1 * s.mask b (cut m).2 := by
        unfold mask
        rw [Fin.prod_univ_add]
        simp only [cut, mem_preimage]
      change s.mask (a+b) m * (F (cut m).1 * G (cut m).2) = H (cut m)
      rw [hw]
      exact mul_mul_mul_comm ..
    _ = _ := by rw [Fintype.sum_prod_type, average, average, sum_mul_sum]

end
end CriticalOverlap.CriticalSource
