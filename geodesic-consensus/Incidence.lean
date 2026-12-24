module

public import TwoLayers

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

def tone (f : Word I → Bool) (b : Bool) (y : Word I) : ℝ := if f y = b then 1 else 0

/-- The two marginals are charged even when the centre is ineligible. -/
def credit (f : Word I → Bool) (b : Bool) (y : Word I) : ℝ :=
  tone f b y + (∑ a : Sites y b, tone f b (flip y a.val)) / Fintype.card (Sites y b)

private lemma moved (f : Word I → Bool) (b : Bool) (x : Word I) (σ : Perm I) :
    credit f b (x ∘ σ) = tone f b (x ∘ σ) +
      (∑ a : Sites x b, tone f b (flip x a.val ∘ σ)) / Fintype.card (Sites x b) := by
  let e : Sites (x ∘ σ) b ≃ Sites x b := σ.subtypeEquiv fun _ => Iff.rfl
  rw [credit,Fintype.card_congr e,← Equiv.sum_comp e]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  change tone f b (flip (x ∘ σ) a.val) = tone f b (flip x (σ a.val) ∘ σ)
  rw [← relabel,Equiv.symm_apply_apply]

private lemma credit_mean (size : Fintype.card I = 2*r+1) (f : Word I → Bool) (b : Bool) :
    layerMean (r+b.toNat) (credit f b) = layerMean (r+b.toNat) (tone f b) +
      layerMean (r+(!b).toNat) (tone f b) := by
  obtain ⟨x,hx⟩ := layer_nonempty (J := I) (w := r+b.toNat) (by cases b <;> simp <;> omega)
  have wt := mem_layer.mp hx
  have step (a : Sites x b) : ones (flip x a.val) = r+(!b).toNat := by
    have z : Zig x b [a.val] := by simp [Zig,a.property]
    exact z.next wt
  have pos : (0:ℝ) < Fintype.card (Perm I) := by positivity
  apply mul_left_cancel₀ pos.ne'
  rw [mul_add,← orbit_identity _ wt,← orbit_identity (tone f b) wt,orbitSum,orbitSum]
  simp_rw [moved]
  rw [sum_add_distrib,← sum_div,sum_comm (s := univ) (t := (univ : Finset (Sites x b)))]
  have each (a : Sites x b) : (∑ σ : Perm I, tone f b (flip x a.val ∘ σ)) =
      Fintype.card (Perm I) * layerMean (r+(!b).toNat) (tone f b) := orbit_identity _ (step a)
  simp_rw [each]
  rw [sum_const,card_univ,nsmul_eq_mul,active size wt,mul_comm (((r+1:ℕ):ℝ)),
    mul_div_cancel_right₀ _ (by positivity)]

omit [DecidableEq I] in
private lemma tones (f : Word I → Bool) (b : Bool) (w : ℕ) (hw : w ≤ Fintype.card I) :
    layerMean w (tone f (!b)) + layerMean w (tone f b) = 1 := by
  have pos : (0:ℝ) < (layer I w).card := by exact_mod_cast card_pos.mpr (layer_nonempty hw)
  have unit (x : Word I) : tone f (!b) x + tone f b x = 1 := by
    unfold tone; cases b <;> cases f x <;> simp
  rw [layerMean,layerMean,← add_div,← sum_add_distrib]
  simp only [unit,sum_const,nsmul_eq_mul,mul_one,div_self pos.ne']

/-- Each layer contributes exactly once when the two orientations are added. -/
theorem credit_pair (size : Fintype.card I = 2*r+1) (f : Word I → Bool) (b : Bool) :
    layerMean (r+(!b).toNat) (credit f (!b)) + layerMean (r+b.toNat) (credit f b) = 2 := by
  rw [credit_mean size,credit_mean size,Bool.not_not]
  have a := tones f b (r+b.toNat) (by cases b <;> simp <;> omega)
  have c := tones f b (r+(!b).toNat) (by cases b <;> simp <;> omega)
  linarith

end
end GeodesicConsensus.Reference
