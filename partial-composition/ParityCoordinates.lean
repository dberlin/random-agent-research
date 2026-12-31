module

public import ParityAffine
import all ParityShort
import all TariffFields

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
variable {ι : Type} {N m : ℕ}

private def exponent (x : ℝ) : ZMod 2 := if x = 1 then 0 else 1

private lemma exponent_mul (a b : ℝ) (ha : a*a = 1) (hb : b*b = 1) :
    exponent (a*b) = exponent a + exponent b := by
  have two : (1:ZMod 2)+1 = 0 := by decide
  rw [← pow_two,sq_eq_one_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [exponent,two]

private lemma exponent_prod (S : Finset ι) (f : ι → Mask m) (x : ℕ) :
    exponent (∏ i ∈ S, (f i).val x) = ∑ i ∈ S, exponent ((f i).val x) := by
  induction S using Finset.induction_on with
  | empty => simp [exponent]
  | @insert a S h ih =>
    have square : (∏ i ∈ S, (f i).val x) * (∏ i ∈ S, (f i).val x) = 1 :=
      (aggregate f S).sq x
    rw [prod_insert h,sum_insert h,exponent_mul _ _ ((f a).sq x) square,ih]

/-- The slot component of a parity mask, in the binary coordinate basis. -/
def coefficients (N t : ℕ) (l : List ℕ) (f : Mask (labels N)) :
    Fin (weightBits (bits N) l) → ZMod 2 :=
  fun j => if slot (N:=N) t l f (2^j.val) = 1 then 0 else 1

theorem sum_coordinates (t : ℕ) (l : List ℕ) (S : Finset ι) (f : ι → Mask (labels N)) :
    (∑ i ∈ S, coefficients N t l (f i)) = 0 ↔ ∀ x, ∏ i ∈ S, slot (N:=N) t l (f i) x = 1 := by
  let g := fun i => Tariff.slotCharacter N t l (f i)
  let u := weightBits (bits N) l
  have test (j : Fin (weightBits (bits N) l)) : (∑ i ∈ S, coefficients N t l (f i)) j = 0 ↔
      (aggregate g S).val (2^j.val) = 1 := by
    simp only [Finset.sum_apply]
    change (∑ i ∈ S, exponent ((g i).val (2^j.val))) = 0 ↔ _
    rw [← exponent_prod]
    change exponent ((aggregate g S).val _) = 0 ↔ _
    simp [exponent]
  constructor
  · intro e x
    exact agree (aggregate g S) (unit u) (fun j => (test j).mp (by rw [e]; rfl)) x
  intro h
  funext j
  exact (test j).mpr (h _)

end PartialComposition.Secret.Linear.ParityPrice
