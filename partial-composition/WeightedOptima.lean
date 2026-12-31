module

public import WeightedExtension
public import PackingComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open FractionalPacking Real Interpolate
open scoped Classical
variable {I : Type} [Fintype I] {w : I → ℝ} {f : Promise (Cube I)} {d : ℝ}

/-- Arbitrary powers are allowed, every factor is charged, and the global
    bound is imposed on the continuous box, not only on legal vertices. -/
def boxDegrees (w : I → ℝ) (f : Promise (Cube I)) : Set ℝ :=
  {L | ∃ P, Cost w L P ∧ (∀ y, (∀ i, |y i| ≤ 1) → |P y| ≤ 1) ∧
     ∀ x b, f x = some b → 1/3 ≤ sgn b * P (vertex x)}

lemma box_iff (hw : ∀ i, 0 ≤ w i) : d ∈ boxDegrees w f ↔ 0 ≤ d ∧ d ∈ weightedDegrees w f := by
  constructor
  · rintro ⟨P,c,b,t⟩
    exact ⟨c.nonneg hw,_,c.vertices hw,fun x => b _ (fun i => by simp [vertex,bit,abs_sgn]),t⟩
  rintro ⟨nn,q,h,b,t⟩
  exact ⟨value q,extension_cost nn h,fun _ h => bounded h b,
    fun x a e => by rw [value_vertex]; exact t x a e⟩

lemma same_least (hw : ∀ i, 0 ≤ w i) (nn : 0 ≤ d) (h : IsLeast (weightedDegrees w f) d) :
    IsLeast (boxDegrees w f) d :=
  ⟨(box_iff hw).mpr ⟨nn,h.1⟩,fun _ H => h.2 ((box_iff hw).mp H).2⟩

/-- The physical-capacity lower bound at the true polynomial minima for
    both legal-input conventions, with all physical bit costs arbitrary. -/
theorem box_composition {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {u : Blocks J} {w : Sigma J → ℝ}
    {x : Cube I} {b : Bool} (hw : ∀ s, 0 ≤ w s) (hu : complete g u x) (hx : f x = some b) :
    ∃ d e : ℝ, IsLeast (boxDegrees w (physical (composition f g))) d ∧
      IsLeast (boxDegrees w (physical (wildcard f g))) e ∧ 0 ≤ d ∧ d ≤ e ∧
      4/(3*π^2)*cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤ d^2 ∧
      4/(3*π^2)*cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤ e^2 := by
  obtain ⟨d,e,a,c,nn,le,low⟩ := FractionalPacking.weighted_composition hw hu hx
  exact ⟨d,e,same_least hw nn a,same_least hw (nn.trans le) c,nn,le,low⟩

end PartialComposition.Weighted
