module

public import PromiseTotalRepeat
public import PromiseTotalAmortization

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I : Type} [Fintype I] {M : ℕ} {J : I → Type} [∀ i, Fintype (J i)]

/-- First equality in the transfer theorem. Weighted prices here can
be any positive integers; later they are the actual inner degrees. -/
theorem weighted_transfer {w : I → ℕ} (p : ∀ i, 0 < w i) (f : Promise (Cube I))
    (s : Enough M (∑ i, w i) (price w f)) :
    Within M (price w f) (price (repeatPrice M w) (total M f)) := by
  rw [repeated_price p,price_eq p]
  apply full_price
  rw [price_eq p] at s
  simpa only [Fintype.card_sigma,Fintype.card_fin] using s

/-- Second equality in the transfer theorem. The number of one-copy
physical inputs, not the number of outer bits, pays for validity. -/
theorem physical_transfer (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) (s : Enough M (∑ i, Fintype.card (J i)) (degree (blocks J) (composition f g))) :
    Within M (degree (blocks J) (composition f g))
      (degree (blocks (repeatBlock M J)) (composition (total M f) (repeatInner M g))) := by
  rw [physical_eq M f g all,← packed_degree f g]
  apply full_price
  rw [← packed_degree f g] at s
  simpa only [Fintype.card_sigma] using s

def actual (g : ∀ i, Promise (Cube (J i))) (i : I) := bdeg (g i)

omit [Fintype I] in
theorem actual_repeat (M : ℕ) (g : ∀ i, Promise (Cube (J i))) :
    actual (repeatInner M g) = repeatPrice M (actual g) := rfl

/-- Both comparisons use the same M and exactly the repeated inners.
No positive-price assumption is imposed beyond their nonconstancy. -/
theorem preservation (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) (varied : ∀ i, Unbounded.Nonconstant (g i))
    (ws : Enough M (∑ i, actual g i) (price (actual g) f))
    (ds : Enough M (∑ i, Fintype.card (J i)) (degree (blocks J) (composition f g))) :
    Within M (price (actual g) f) (price (actual (repeatInner M g)) (total M f)) ∧
    Within M (degree (blocks J) (composition f g))
      (degree (blocks (repeatBlock M J)) (composition (total M f) (repeatInner M g))) ∧
    Defined (repeatInner M g) ∧
    wildcard (total M f) (repeatInner M g) = composition (total M f) (repeatInner M g) :=
  ⟨weighted_transfer (fun i => Unbounded.bdeg_pos (varied i)) f ws,
    physical_transfer f g all ds,all.repeat,forced _ _ all.repeat⟩

end PartialComposition.ParityReset
