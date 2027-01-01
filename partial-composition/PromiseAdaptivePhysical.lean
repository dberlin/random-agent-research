module

public import PromiseAdaptiveInputs

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


variable {J : I → Type} [∀ i, Fintype (J i)] {g : ∀ i, Promise (Cube (J i))}
    {f : Promise (Cube I)} {δ : ℕ → ℝ}

/-- Witness of the original weighted cost with no assumptions on the
size or nonemptiness of the outer domain. -/
structure Witness (w : I → ℕ) (f : Promise (Cube I)) (D : ℕ) (p : Cube I → ℝ) : Prop where
  budget : Budget w bit D p
  unit : ∀ y, |p y| ≤ 1
  legal : ∀ y b, f y = some b → 1/3 ≤ sgn b*p y

lemma cheapest (f : Promise (Cube I)) (w : I → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ p, Witness w f (price w f) p := by
  obtain ⟨p,d,c,a⟩ := (fibres_iff hw f (price w f)).mp (price_eq hw f).ge
  exact ⟨p,d,c,a⟩

lemma repair {u t : ℝ} {b : Bool} (unit : |u| ≤ 1) (hit : 1/3 ≤ sgn b*u)
    (bound : |t| ≤ 33/32) (e : |u-t| ≤ 1/128) : 1/3 ≤ sgn b*Round.cubic t := by
  have q := SmallError.restore (m:=2) (by norm_num : (0:ℝ)<1/3) le_rfl (by norm_num)
    bound unit (w:=b) (by linarith only [hit]) (by rw [abs_sub_comm]; linarith only [e])
  linarith only [q]

/-- Raw-input approximant with global norm one and margin 1/3 on the
partial outer domain. The cost uses actual monomial sums and per-bin maxima. -/
theorem adaptive_polynomial (h : Witness (actual g) f D p) (all : Defined g)
    (choices : Admissible (actual g) p δ) :
    ∃ q, Approx (blocks J) (composition f g) (3*bill D (actual g) p δ (precisions g δ)) q (1/3) := by
  obtain ⟨q,d,r⟩ := supplied h.budget h.unit all choices
  have cap (x) : |q x| ≤ 33/32 := by
    obtain ⟨y,_,e⟩ := r x
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.unit y),abs_le.mp e]
  refine ⟨fun x => Round.cubic (q x),?_,fun x => SmallError.cubic_unit (cap x),?_⟩
  · simpa only [pow_one,Round.iter] using Round.iter_deg d 1
  intro x b hx
  obtain ⟨y,c,e⟩ := r x
  rw [composition_done f g x y c] at hx
  exact repair (h.unit y) (h.legal y b hx) (cap x) e

theorem adaptive_bill (h : Witness (actual g) f D p) (all : Defined g)
    (choices : Admissible (actual g) p δ) :
    wildcard f g = composition f g ∧ degree (blocks J) (composition f g) ≤
      3*bill D (actual g) p δ (precisions g δ) := by
  obtain ⟨_,a⟩ := adaptive_polynomial h all choices
  exact ⟨forced f g all,minimum a⟩

end PartialComposition.Adaptive
