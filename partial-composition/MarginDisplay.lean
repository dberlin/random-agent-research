module

public import MarginGrid

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
variable {n : ℕ} {μ γ : Fin n → ℝ} {f : Promise (Cube (Fin n))}

/-- The identities alone imply the unit bound. No bound, even on the
    legal set, is needed as an input to this argument. -/
lemma Displayed.bound {B : ℝ} {P : (Fin n → ℝ) → ℝ} (h : Displayed μ B P)
    (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) : |P t| ≤ 1 := by
  obtain ⟨_,m,r,p,q,_,_,_,_,_,_,a,b⟩ := h
  have lo : 0 ≤ (1+P t)/2 := (a t).symm ▸ sq_nonneg (m t)
  have hi : 0 ≤ (1-P t)/2 := by
    rw [b t]
    refine add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun i _ =>
      mul_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    apply sub_nonneg.mpr
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

/-- Unlike `Robust`, this predicate contains just the forced tests. -/
def forcedTests (f : Promise (Cube (Fin n))) (γ : Fin n → ℝ) (P : (Fin n → ℝ) → ℝ) :=
  ∀ t b, Forced f γ t b → 3/5 ≤ sgn b * P t

theorem HasWitness.display {W : ℝ}
    (h : HasWitness (fun i => μ i / γ i) {x | f x = some false} {y | f y = some true} W)
    (hμ : ∀ i, 0 < μ i) (hg : ∀ i, 0 < γ i) (nn : 0 ≤ W) :
    38600*W ∈ displayCosts μ (forcedTests f γ) := by
  obtain ⟨P,c,hp⟩ := h.margins hμ hg nn
  exact ⟨P,c.displayed (fun i => (hμ i).le),hp.2⟩

/-- The margin theorem at the least literal summand budget and at the
    least uncertified budget. The latter asks for the box bound and only
    the fully specified tests; the former asks only the forced tests and
    the two global polynomial identities. -/
theorem display_margins (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1) (ord : Antitone (fun i => μ i / γ i)) :
    let B := realFormula f (fun i => μ i / γ i)
    ∃ d e, IsLeast (weakCosts μ γ f) d ∧ IsLeast (displayCosts μ (forcedTests f γ)) e ∧
      B ≤ 8 * lowerPrice^2 * d ∧ d ≤ e ∧ e ≤ 38600 * (307200 * B) := by
  intro B
  obtain ⟨d,a,hd,ha,lo,_,hi⟩ := weighted_margins layer hμ hg one ord
  have admissible : a ∈ displayCosts μ (forcedTests f γ) := by
    obtain ⟨P,c,u⟩ := ha.1
    exact ⟨P,c.displayed (fun i => (hμ i).le),u.2⟩
  obtain ⟨e,he⟩ := display_min hμ ⟨a,admissible⟩
  obtain ⟨P,c,u⟩ := he.1
  have forced : Robust f γ P := ⟨c.bound,u⟩
  exact ⟨d,e,hd,he,lo,hd.2 ⟨P,c.1,forced.known⟩,(he.2 admissible).trans hi⟩

end PartialComposition.Weighted
