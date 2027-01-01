module
public import SmallLowerUniform

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

/-- Common lower constant for ordinary and wildcard composition, and the
matching upper estimate for ordinary composition only. -/
def Estimates {I : Type} [Fintype I] [Nonempty I] {J : I → Type} [∀ i,Fintype (J i)]
    (c C : ℝ) (f : Promise (Cube I)) (g : (i : I) → Promise (Cube (J i))) (ε : ℝ) : Prop :=
  let low := univ.inf' univ_nonempty (fun i => bdeg (g i))
  let high := univ.sup (fun i => bdeg (g i))
  let d := cost (ordinary I) f ε
  c * d * low ≤ (cost (blocks J) (composition f g) ε : ℝ) ∧
  c * d * low ≤ (cost (blocks J) (wildcard f g) ε : ℝ) ∧
  (cost (blocks J) (composition f g) ε : ℝ) ≤ C * d * high

lemma real_price {C d m D : ℕ} (pos : 0 < C) (h : d*m ≤ C*D) :
    (C : ℝ)⁻¹ * d * m ≤ D := by
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity : 0 < (C:ℝ))]
  exact_mod_cast h

theorem fixed_precision (K : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (J : I → Type) [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : (i : I) → Promise (Cube (J i))) (ε : ℝ),
    0 < ε → ε ≤ 1/3 → digits ε ≤ K * cost (ordinary I) f ε → Estimates c C f g ε := by
  obtain ⟨C,pos,price⟩ := uniform_precision K
  refine ⟨(C:ℝ)⁻¹,C,by positivity,by positivity,?_⟩
  intro I inst inh J fin f g ε hε he fit
  let m := univ.inf' univ_nonempty (fun i => bdeg (g i))
  obtain ⟨lo,wild,hi⟩ := price I J f g ε hε he fit m
    (fun i => inf'_le (fun j => bdeg (g j)) (mem_univ i))
  refine ⟨real_price pos lo,real_price pos wild,?_⟩
  exact_mod_cast hi

/-- The precision window is uniform in the number of blocks, the promises,
their arities and the legal error parameter. A minimum zero gives the trivial
lower estimate; the ordinary upper estimate remains valid. -/
theorem window (A : ℝ) (_hA : 0 < A) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (J : I → Type) [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : (i : I) → Promise (Cube (J i))) (ε : ℝ),
    0 < ε → ε ≤ 1/3 → Real.log (1/ε) ≤ A * cost (ordinary I) f ε → Estimates c C f g ε := by
  obtain ⟨c,C,hc,hC,h⟩ := fixed_precision ⌈4*A⌉₊
  refine ⟨c,C,hc,hC,?_⟩
  intro I inst inh J fin f g ε hε he fit
  exact h I J f g ε hε he (precision hε he fit)

end PartialComposition.SmallError
