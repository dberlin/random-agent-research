module
public import SudanBarriers

@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Sudan

/-- Project the entire AG framework to the numerical lemma. `eff` is the
usual ℓ(D) ≤ deg(D)+1 on effective divisors; `points` drops the point at
infinity from the Hasse–Weil upper bound (Stichtenoth [19]). No bound on
block length in terms of the genus alone is required. -/
theorem ag_frame {Q m g a r ℓ M : ℕ} {p κ ε C c D : ℝ}
    (q : 2 ≤ Q) (len : 1 ≤ m) (hr : 1 ≤ r) (hl : 1 ≤ ℓ)
    (regime : 2*g+2*ℓ ≤ a+1) (points : (m:ℝ) ≤ Q+2*g*√(Q:ℝ))
    (dim : ℕ → ℕ) (eff : ∀ n, dim n ≤ n+1)
    (count : M*(r+1).choose 2 < ∑ b ∈ range ((r*m-1)/a+1), dim (r*m-1-b*a))
    (density : p*m*Q ≤ D*M) (cap : κ ≤ Q/2) (hp : 0 < p) (ep : 0 < ε) (he : ε ≤ 1)
    (cp : 0 < c) (dp : 0 < D) (hc : 1 ≤ C)
    (cost : c*ℓ*log Q ≤ log (2*ℓ/ε)) (scale : C*log (2*ℓ/ε)/p ≤ κ) :
    Curve.Frame Q m g a ℓ (2*D/c) := by
  have qr : (2:ℝ) ≤ Q := by exact_mod_cast q
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast len
  have l1 : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have ap : 1 ≤ a := by omega
  have rr : 2*(g:ℝ)+2*ℓ ≤ a+1 := by exact_mod_cast regime
  refine ⟨qr,m1,l1,by positivity,by linarith,points,by positivity,?_⟩
  have cnt : (M:ℝ) * min (a:ℝ) m ≤ 4*(m:ℝ)^2 := by
    exact_mod_cast Curve.interpolation len hr ap dim eff count
  have lp : 0 ≤ log (2*ℓ/ε) := log_nonneg ((one_le_div ep).mpr (by linarith))
  exact Curve.product_bound (by positivity) (by positivity) hp cp dp lp hc cap cnt density cost scale

namespace Ceiling
variable {V : Type} [Fintype V] {X Y : Law (Finset V)} {S : ℝ}

/-- Apply the separation exclusion to the explicit circuit for the small
terms. Only 0/1 sources, conjunction and disjunction are used by `circuit`. -/
theorem of_boolean (exclude : ∀ (n : ℕ) (f : Signal V), BoolCircuit n f →
    1/2 ≤ X.pr (fun x => 1 ≤ f x) → 3/4 ≤ Y.pr (fun x => f x < 1) → S ≤ n) :
    Excludes X Y S := by
  intro T x y
  obtain ⟨n,le,c⟩ := circuit T
  have e (v) : 1 ≤ value T v ↔ dnf T v := by
    by_cases a : dnf T v <;> simp [value,a]
  have a : 1/2 ≤ X.pr (fun v => 1 ≤ value T v) := x.trans (X.pr_mono fun v => (e v).mpr)
  have b : 3/4 ≤ Y.pr (fun v => value T v < 1) := y.trans (Y.pr_mono fun v hv =>
    not_le.mp fun t => hv ((e v).mp t))
  exact (exclude n _ c a b).trans (by exact_mod_cast le)

theorem of_real (exclude : ∀ (n : ℕ) (f : Signal V) (τ : ℝ), Circuit n f →
    1/2 ≤ X.pr (fun x => τ ≤ f x) → 3/4 ≤ Y.pr (fun x => f x < τ) → S ≤ n) :
    Excludes X Y S := of_boolean fun n f c => exclude n f 1 c.real

end Ceiling
end Sudan
