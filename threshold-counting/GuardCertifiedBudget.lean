module
public import GuardCertifiedInput
public import GcostCoarse

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open scoped Classical
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (L E : I → J → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (M U : I → ℕ) (N V : K → ℕ) (μ : J → Bool → ℚ) (ε : ℚ)

abbrev fine := input L E θ β τ M U N V μ ε + certifiedStar L U V + ⌈(termsA L : ℚ)/ε⌉₊

abbrev coarse := input L E θ β τ M U N V μ ε ^
  (Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L))) + Fintype.card K) + ⌈1/ε⌉₊

abbrev scaledBase := base (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N) μ ε

lemma fine_bound (hb : Valid (L+E) θ M U) (ht : Valid β τ N V) :
    scaledBase L E θ β τ M N μ ε ≤ fine L E θ β τ M U N V μ ε ^ 12 := by
  let T := input L E θ β τ M U N V μ ε
  let X := fine L E θ β τ M U N V μ ε
  have data := paid L E θ β τ M U N V μ ε (le_refl T)
  have htX : T ≤ X := by unfold X fine T; omega
  have hbX : certifiedStar L U V ≤ X := by unfold X fine; omega
  have termsX : ⌈(termsA L : ℚ)/ε⌉₊ ≤ X := Nat.le_add_left _ _
  have big := data.big.trans htX
  have work := data.scaled_size.trans (Nat.pow_le_pow_left htX 10)
  have price := (star_le L E θ β τ M U N V hb ht).trans (Nat.pow_le_pow_left hbX 2)
  have price' := price.trans (Nat.pow_le_pow_right (by omega : 1 ≤ X) (by decide : 2 ≤ 10))
  have terms' := termsX.trans (Nat.le_self_pow (by decide : 10 ≠ 0) X)
  unfold scaledBase base
  rw [terms L M hb.pos]
  refine (Nat.add_le_add (Nat.add_le_add work price') terms').trans ?_
  have four : 4 ≤ X^2 := Nat.pow_le_pow_left big 2
  calc X^10 + X^10 + X^10 ≤ X^10 * 4 := by omega
    _ ≤ X^10 * X^2 := Nat.mul_le_mul_left _ four
    _ = X^12 := (pow_add X 10 2).symm

lemma coarse_bound [Nonempty K] (hb : Valid (L+E) θ M U) :
    input L E θ β τ M U N V μ ε ≤ coarse L E θ β τ M U N V μ ε ∧
    scaledBase L E θ β τ M N μ ε ≤ coarse L E θ β τ M U N V μ ε ^ 165 := by
  let r := Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))
  let k := Fintype.card K
  let T := input L E θ β τ M U N V μ ε
  let X := coarse L E θ β τ M U N V μ ε
  have data := paid L E θ β τ M U N V μ ε (le_refl T)
  have hz : 0 < k := Fintype.card_pos
  have hx : T^(r+k) ≤ X := Nat.le_add_right _ _
  have htX := (Nat.le_self_pow (by omega : r+k ≠ 0) T).trans hx
  have big := data.big.trans htX
  have ind (s : IndependentSet (realRows (scale L M))) : s.val.card ≤ r :=
    independentSet_card_le (L:=realRows L) ⟨s.val,(independent L M hb.pos s.val).mp s.property⟩
  refine ⟨htX, (coarse_base ind data.scaled_size).trans ?_⟩
  have bound : (T^10)^(r+k) ≤ X^10 := by
    rw [← pow_mul, mul_comm 10, pow_mul]
    exact Nat.pow_le_pow_left hx _
  have prec : ⌈1/ε⌉₊ ≤ X^10 := (Nat.le_add_left _ _).trans
    (Nat.le_self_pow (by decide : 10 ≠ 0) X)
  have both : (T^10)^(r+k) + ⌈1/ε⌉₊ ≤ X^11 := by
    refine (Nat.add_le_add bound prec).trans ?_
    rw [← mul_two,pow_succ X 10]
    exact Nat.mul_le_mul_left _ big
  exact (Nat.pow_le_pow_left both 15).trans_eq (pow_mul X 11 15).symm

/-- The one-time preparation is charged even in the enumeration branch. -/
lemma combine {P C T Z X a b : ℕ} (prep : P ≤ T^12) (rest : C ≤ Z^b)
    (base : Z ≤ X^a) (large : 2 ≤ X) (tx : T ≤ X) (ha : 12 ≤ a) (hb : 1 ≤ b) :
    P + C ≤ X^((a+1)*b) := by
  have total : 12 ≤ a*b := ha.trans (Nat.le_mul_of_pos_right _ hb)
  have hp := prep.trans ((Nat.pow_le_pow_left tx 12).trans (Nat.pow_le_pow_right (by omega) total))
  have hc := rest.trans ((Nat.pow_le_pow_left base b).trans_eq (pow_mul _ _ _).symm)
  refine (Nat.add_le_add hp hc).trans ?_
  rw [← mul_two,add_mul,one_mul,pow_add]
  exact Nat.mul_le_mul_left _ (large.trans (Nat.le_self_pow (by omega) _))

end
end ThresholdCounting.Gcost.CertifiedRows
