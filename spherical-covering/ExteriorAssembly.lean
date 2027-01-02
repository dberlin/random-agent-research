module

public import ExteriorRootTable

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior
open Module Real SignedTangent ConeTransfer
open scoped Classical

/-- The same one-dimensional fields must work for every deformation. -/
structure FieldData where
  H : ℝ → ℝ
  C : ℝ → ℝ
  b : ℝ → ℝ
  g : ℝ → ℝ
  hH : Continuous H
  hC : Continuous C
  hb : Continuous b
  hg : Continuous g

noncomputable def FieldData.complete {n : ℕ} {K : ℝ} {s : Strip} (v : FieldData) (hs : s.Covers n K) :
    Slope.Profile :=
  ⟨v.H,v.C,v.b,v.g,Axis.extend n K,v.hH,v.hC,v.hb,v.hg,Axis.extend_continuous hs⟩

structure FieldTest (n : ℕ) (K t : ℝ) (s : Strip) (hs : s.Covers n K) where
  c : ℝ
  ε : ℝ
  p : FieldData
  lower : 999*Slope.nano ≤ ε
  upper : ε ≤ 1001*Slope.nano
  cost : -(n:ℝ) * diagonalCorrection n K (reference n K t) t p.H ≤ s.b.delta-0.001
  residuals : Slope.Residuals s n K ε (Kernel.F n K c p.H) p.g (Kernel.j n K p.C p.b)
  cones : let φ := Slope.corrected hs (p.complete hs) c (reference n K t)
    ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, x^2 < n →
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → T ≤ 1-(√K-x)^2/(2*n) →
    let P := φ.cost n K c T x
    let p := rayExcess n K c t x
    0 ≤ P ∧ (rayV n K T x * (angularN n x / angularM n x))^2 ≤ s.b.av*(1+s.b.ap*p)*P ∧
      (φ.aux s n K T x)^2 ≤ s.b.aj*(1+s.b.ap*p)*P
  support : ∃ b₀ b₁ : ℝ, 0 ≤ b₁ ∧
    b₁ * s.b.slope * s.b.delta ≤ (b₀-s.b.floor-0.005) * n * s.b.beta ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, b₀ + b₁*(x-tangentRoot n K t) ≤ p.b x

def Inputs (n : ℕ) (K : ℝ) : Prop :=
  ∀ t, t ∈ band n → 0 < t → SignedTangent.H n t = K * L n t →
    ∃ s, ∃ hs : s.Covers n K, Nonempty (FieldTest n K t s hs)

variable {n : ℕ} {K r : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Inputs.strict (h : Inputs n K) (hn : 41 ≤ n) (hk : 1 < K) (hupp : 400*K ≤ 2401)
    {B : Basis (Fin n) ℝ E} (hs : SignedCondition B r) (he : K = n*cos r^2)
    (hu : ∀ i, ‖B i‖ = 1) (hne : ¬ RegularChamber B K) :
    regularPrice n K < price (basisForm B) := by
  have hdim : 41 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨t,⟨ht,ht₀,hroot⟩,_⟩ := threshold (n := (n:ℝ)) (K := K) (by linarith) hk (by linarith)
  obtain ⟨s,hc,⟨v⟩⟩ := h t ht ht₀ hroot
  let p := v.p.complete hc
  let φ := Slope.corrected hc p v.c (reference n K t)
  have root := Roots.result hc ht ht₀ hroot
  have href := root.ref v.lower v.upper
  have signs := root.signs v.c (root.price hc v.lower v.upper v.cost v.residuals)
  obtain ⟨hf,hm,hj⟩ := Slope.calibrate hc p (Axis.mass hc) href v.residuals (Axis.extend_test hc)
  have tests : φ.Tests s n K v.c t := ⟨φ.diagonal hc hf,v.cones,hj,v.support⟩
  have center := φ.center hc tests ht ht₀ hroot signs hf
    (by unfold φ; rw [Slope.corrected_cost hc p ht ht₀ hroot href]; exact v.cost)
    (fun x hx => (hm.f x hx).2)
  have h₁ := center.upper.trans (by split <;> norm_num : (if s = .first then (0.90:ℝ) else 0.96) ≤ 1)
  exact φ.comparison hc center tests hm (displacement hc ht ht₀ hroot h₁).2 hs he hu hne

end SphericalCovering.AngularLoss.Exterior
