module

public import MarginOrder
public import MarginDisplay

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Ordering
variable {n : ℕ} {f : Promise (Cube (Fin n))} {μ γ : Fin n → ℝ}

/-- Every accuracy condition between full-sign margin 1/3 and forced
    margin 3/5 has a minimum. Only the numerical formula is sorted. -/
theorem intermediate (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1)
    (test : ((Fin n → ℝ) → ℝ) → Prop)
    (weak : ∀ P, test P → Known f γ P) (strong : ∀ P, Robust f γ P → test P) :
    let B := realFormula f (ranked (fun i => μ i / γ i))
    ∃ d e, IsLeast {b | ∃ P, Cost μ b P ∧ test P} d ∧
      IsLeast (displayCosts μ (forcedTests f γ)) e ∧
      B ≤ 8 * lowerPrice^2 * d ∧ d ≤ e ∧ e ≤ 38600 * (307200 * B) := by
  intro B
  have h := ranked_witness layer (fun i => div_pos (hμ i) (hg i))
  have high := h.display hμ hg (mul_nonneg (by norm_num) (realFormula_nn _ _))
  obtain ⟨e,he⟩ := display_min hμ ⟨_,high⟩
  obtain ⟨P,c,u⟩ := he.1
  let S := {b | ∃ P, Cost μ b P ∧ test P}
  have se : e ∈ S := ⟨P,c.1,strong _ ⟨c.bound,u⟩⟩
  obtain ⟨d,hd⟩ := grid_min hμ S ⟨e,se⟩ (by
    rintro b ⟨Q,hq,hQ⟩
    obtain ⟨a,ha,le⟩ := hq.tight
    exact ⟨a,⟨Q,ha,hQ⟩,le⟩)
  obtain ⟨Q,hq,hQ⟩ := hd.1
  exact ⟨d,e,hd,he,ranked_lower layer hμ hg one hq (weak _ hQ),hd.2 se,he.2 high⟩

/-- The unequal-margin theorem with the original costs and gaps, even
    when two coincident ratios result from very different margins. -/
theorem margins (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1) :
    let B := realFormula f (ranked (fun i => μ i / γ i))
    ∃ d e, IsLeast (weakCosts μ γ f) d ∧ IsLeast (displayCosts μ (forcedTests f γ)) e ∧
      B ≤ 8 * lowerPrice^2 * d ∧ d ≤ e ∧ e ≤ 38600 * (307200 * B) :=
  intermediate layer hμ hg one (Known f γ) (fun _ h => h) (fun _ h => h.known)

end PartialComposition.Weighted.Ordering
