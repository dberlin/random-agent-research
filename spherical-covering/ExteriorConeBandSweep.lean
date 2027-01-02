module

public import ExteriorConeBandResidual
public import ExteriorConeBandSeries

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Backward.Cleared

/-- The first sweep reads a physical series starting at its constant term.
The second reads twice the next entry of the first sweep, stored at index k. -/
inductive Pass | first | second | correction

def Pass.input : Pass → Table → ℕ → Band
  | .correction, c, k => c.band k + c.band k
  | _, c, k => c.band k

def Pass.weight (k : ℕ) : Pass → ℚ
  | .first => (k:ℚ)^2 / 2.75
  | .second => (k:ℚ)^2 * ((k:ℚ)^2-1) / (6*2.75^2)
  | .correction => (k:ℚ)^2 / 2.75^2

def Pass.error (m : Pass) (s : Strip) (c b : Table) (k : ℕ) :=
  charge 11 (cleared s (b.band (k-1) - m.input c k + b.band (k+1)) (b.band k))

def Pass.cost (m : Pass) (s : Strip) (c b : Table) :=
  Z.Bank.total (fun i => m.error s c b (i+1) * m.weight (i+1)) 31

noncomputable section
variable {u v : ℂ} {s : Strip} {R τ T : ℝ} {c b : Table} {a f : ℕ → ℂ}

def sweep (f : ℕ → ℂ) (k : ℕ) := (f (k-1)).re

def Pass.source : Pass → (ℕ → ℂ) → ℕ → ℂ
  | .correction, a, k => a k + a k
  | _, a, k => a k

lemma Pass.bound (m : Pass) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hr : |xCoord s R| ≤ 1) (hc : Decodes u v (xCoord s R) c a)
    (hb : Decodes u v (xCoord s R) b f) (hlen : b.length = 31) :
    Bound 31 R τ T (fun k => (m.source a k).re) (sweep f) (fun k => (m.error s c b k:ℝ)) := by
  have hin (i : ℕ) : Realizes u v (xCoord s R) 9 (m.input c i) (m.source a i) := by
    cases m with
    | correction => exact (hc.eval i).add (hc.eval i)
    | _ => exact hc.eval i
  refine ⟨?_,?_,?_⟩
  · rw [sweep,hb.endrow _ (by omega),Complex.zero_re]
  · rw [sweep,hb.endrow _ (by omega),Complex.zero_re]
  · intro k _ _
    exact charge_residual hu hv he ht hr hin (fun i => hb.eval (i-1)) k

lemma Pass.correction_bound (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hr : |xCoord s R| ≤ 1) (hc : Decodes u v (xCoord s R) c a)
    (hb : Decodes u v (xCoord s R) b f) (hlen : b.length = 31) :
    Bound 31 R τ T (fun k => 2*sweep a (k+1)) (sweep f)
      (fun k => (Pass.correction.error s c b k:ℝ)) := by
  simpa only [Pass.source,Complex.add_re,sweep,Nat.add_sub_cancel,two_mul] using
    Pass.correction.bound hu hv he ht hr hc hb hlen

lemma Pass.cost_eq (m : Pass) (s : Strip) (c b : Table) :
    (m.cost s c b:ℝ) = ∑ i ∈ Finset.range 31, (m.error s c b (i+1):ℝ) * (m.weight (i+1):ℝ) := by
  rw [cost,Z.Bank.total_eq]
  push_cast
  rfl

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
