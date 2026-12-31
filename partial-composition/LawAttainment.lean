module

public import LawSublevel
public import LawMinimum

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
variable {I : Type} [Fintype I] {d ε : ℝ}

/-- The infimum defining E(d) is a genuine minimum. No global bound on
    the candidate polynomials or sign condition on the density is used. -/
theorem attained (c : Convention) (w b : I → ℝ) (hd : 0 ≤ d) :
    ∃ p, Feasible c w d p ∧ loss b p = approxError c w b d := by
  let one : Cube I → ℝ := fun _ => 1
  have feasible : Feasible c w d one := feasible_of_prob
    ⟨hasWeightedDeg_const hd 1,fun _ => zero_le_one,unifAvg_const 1⟩
  let s := box b (loss b one) ∩ {p | Feasible c w d p}
  have mem : one ∈ s := ⟨bounded_sublevel le_rfl,feasible⟩
  have compact : IsCompact s := isCompact_Icc.inter_right (closed_class w d c)
  obtain ⟨p,hp,best⟩ := compact.exists_isMinOn ⟨one,mem⟩ (loss_continuous b).continuousOn
  have low : ∀ q, Feasible c w d q → loss b p ≤ loss b q := by
    intro q hq
    rcases le_total (loss b q) (loss b one) with h|h
    · exact best (show q ∈ s from ⟨bounded_sublevel h,hq⟩)
    exact (best mem).trans h
  refine ⟨p,hp.2,le_antisymm ?_ (approxError_le_of_feasible hp.2)⟩
  refine le_csInf ⟨_,one,feasible,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact low q hq

/-- The cutoff sets used by `least_cost` and by the infimum formulation
    agree even at exact equality with the permitted approximation error. -/
theorem cuts (c : Convention) (w b : I → ℝ) (ε : ℝ) :
    costs c w b ε = {D | 0 ≤ D ∧ approxError c w b D ≤ ε} := by
  ext D
  constructor
  · rintro ⟨hD,p,hp,le⟩
    exact ⟨hD,(approxError_le_of_feasible hp).trans le⟩
  · rintro ⟨hD,le⟩
    obtain ⟨p,hp,eq⟩ := attained c w b hD
    exact ⟨hD,p,hp,eq.le.trans le⟩

end PartialComposition.ProductLaw.Finite
