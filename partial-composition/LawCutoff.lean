module

public import LawAttainment
public import LawDeterministic

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open scoped Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {ε : ℝ}

/-- `lawbound` in the exact E(d) convention. The full set of nonnegative
    budgets achieving error ≤ ε is a closed ray beginning at a subset
    sum. Its endpoint has an optimizing density, not just a sequence. -/
theorem exact_cutoff (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (c : Convention) :
    ∃ S : Finset I, let d := ∑ i ∈ S, w i
    {D | 0 ≤ D ∧ approxError c w b D ≤ ε} = Set.Ici d ∧
    (∃ p, Feasible c w d p ∧ loss b p = approxError c w b d) ∧
    totalS w b - π*reducedT w b / Real.sqrt (2*(1-ε)) ≤ d ∧
    d ≤ totalS w b + Real.sqrt (4/ε^2-1)*reducedT w b := by
  obtain ⟨d,least,lo,hi⟩ := reduced_interval hw hb he he' c
  obtain ⟨S,hS,le⟩ := round_down hw least.1
  have eq := le.antisymm (least.2 hS)
  rw [cuts] at least
  obtain ⟨hd,err⟩ := least.1
  refine ⟨S,?_⟩
  dsimp only
  rw [eq]
  refine ⟨?_,attained c w b hd,lo,hi⟩
  ext D
  exact ⟨fun h => least.2 h,fun h => ⟨hd.trans h,(approxError_mono_deg hd h).trans err⟩⟩

end PartialComposition.ProductLaw.Finite
