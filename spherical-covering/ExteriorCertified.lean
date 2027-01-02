module

public import ExteriorAssembly
public import ExteriorFieldCost
public import ExteriorSupport

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real SignedTangent ConeTransfer Slope Diagonal
noncomputable section

variable {s : Strip} {n : ℕ} {K t : ℝ}

def centerPrice (s : Strip) (n : ℕ) (K : ℝ) := normalize n (L s n K)

def profile (hs : s.Covers n K) : FieldData where
  H := Diagonal.value (degree s) (H s n K)
  C := Diagonal.value (degree s) (C s n K)
  b := Diagonal.value (degree s) (B s n K)
  g := gradient s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K)
  hH := value_continuous _ _
  hC := value_continuous _ _
  hb := value_continuous _ _
  hg := gradient_continuous hs _ _

/-- Seven signed bounds along the diagonal, before the quotient rule. -/
structure Bounds (s : Strip) (n : ℕ) (K : ℝ) : Prop where
  first : Two (Diagonal.first s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K))
    ((row s).n₁*pico) ((row s).d₁*pico) ((row s).dd₁*pico)
  second : One (secondAt s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K))
    ((row s).n₂*pico) ((row s).d₂*pico)
  third : One (thirdAt n K (degree s) (C s n K) (B s n K))
    ((row s).n₃*pico) ((row s).d₃*pico)

def Cones (hs : s.Covers n K) (t : ℝ) : Prop :=
  let c := centerPrice s n K
  let φ := corrected hs ((profile hs).complete hs) c (reference n K t)
  ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, x^2 < n →
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → T ≤ 1-(√K-x)^2/(2*n) →
    let P := φ.cost n K c T x
    let p := rayExcess n K c t x
    0 ≤ P ∧ (rayV n K T x * (angularN n x / angularM n x))^2 ≤ s.b.av*(1+s.b.ap*p)*P ∧
      (φ.aux s n K T x)^2 ≤ s.b.aj*(1+s.b.ap*p)*P

/-- The coefficients, support plane and all auxiliary functions are fixed. -/
def Tests (n : ℕ) (K : ℝ) : Prop :=
  ∀ (s : Strip) (hs : s.Covers n K), Bounds s n K ∧
    ∀ t, t ∈ SignedTangent.band n → 0 < t → SignedTangent.H n t = K*SignedTangent.L n t →
      FieldCost.Test s (1/n) t ∧ Cones hs t

theorem Tests.inputs (h : Tests n K) (hn : 41 ≤ n) (hk : 1 < K) (hu : 400*K ≤ 2401) :
    Inputs n K := by
  obtain ⟨s,hs⟩ := cover (n := (n:ℝ)) (by exact_mod_cast hn) hk hu
  obtain ⟨b,hroot⟩ := h s hs
  intro t ht ht₀ he
  obtain ⟨hc,hφ⟩ := hroot t ht ht₀ he
  refine ⟨s,hs,⟨⟨centerPrice s n K,bias,profile hs,?_,?_,FieldCost.cost hs ht ht₀ he hc,
    Diagonal.residuals hs b.first b.second b.third,hφ,Support.support hs ht ht₀ he⟩⟩⟩
  all_goals norm_num [bias_exact,nano]

end
end SphericalCovering.AngularLoss.Exterior.C16
