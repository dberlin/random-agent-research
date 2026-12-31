module

public import ResidualSigns

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open Finset
open Unbounded (Nonconstant)
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type} {g : ∀ i, Promise (Cube (J i))}
    (e : Fin m ≃ Active g)

private def others (g : ∀ i, Promise (Cube (J i))) (z : Cube (Fin n)) :=
  ∑ i : {i // ¬ Nonconstant (g i)}, if z i.val then (1 : ℕ) else 0

private lemma balance (z : Cube (Fin n)) :
    (sites z).card = (sites (restrict e z)).card + others g z := by
  simp only [sites,card_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => Nonconstant (g i))]
  exact congrArg (fun b => b + others g z)
    (e.sum_comp (fun i : Active g => if z i.val then (1 : ℕ) else 0)).symm

private lemma same_others (s : Cube (Fin m)) (z : Cube (Fin n)) :
    others g (patch e s z) = others g z := by
  unfold others
  refine sum_congr rfl fun i _ => ?_
  rw [patch,dite_eq_right i.property]

private lemma move {f : Promise (Cube (Fin n))} (layer : Layered f)
    {s t : Cube (Fin m)} (h : (sites s).card = (sites t).card) {b}
    (hs : outer e f s = some b) : outer e f t = some b := by
  apply (outer_iff _ _ _ _).mpr
  intro z hz
  have fits : Matches e s (patch e s z) := by
    refine ⟨restrict_patch _ _ _,fun i hi x c hx => ?_⟩
    rw [patch,dite_eq_right hi]
    exact hz.2 i hi x c hx
  have count : (sites z).card = (sites (patch e s z)).card := by
    rw [balance e z,balance e (patch e s z),same_others,hz.1,fits.1,h]
  exact (layer _ _ count).trans ((outer_iff _ _ _ _).mp hs _ fits)

/-- Permuting the retained coordinates, fixing the constants and then
    quantifying the absent signs still gives a union of labelled layers. -/
theorem layered {f : Promise (Cube (Fin n))} (layer : Layered f) : Layered (outer e f) := by
  intro s t h
  cases hs : outer e f s with
  | some b => exact (move e layer h hs).symm
  | none =>
    cases ht : outer e f t with
    | none => rfl
    | some b => exact hs.symm.trans (move e layer h.symm ht)

end PartialComposition.Weighted.Residual
