module

public import JointSupport
import all PackingOptimum
import all RoundingProfile

@[expose] public section
noncomputable section
namespace PartialComposition.JointProfile
open Finset Weighted ProductLaw FractionalPacking RoundingProfile Real
open scoped Classical
variable {I : Type} [Fintype I]

lemma intrinsic (p : Cube I → ℝ) :
    Interpolate.value p = RoundingProfile.value (active p) (walshCoeff p) exponent := by
  funext y
  unfold Interpolate.value RoundingProfile.value
  simp only [FractionalPacking.expand p,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have h (x : Cube I) : Interpolate.prob y x * (walshCoeff p S * Interpolate.χ S x) =
      Interpolate.prob y x * Interpolate.χ S x * walshCoeff p S := by ring
  simp_rw [h,← Finset.sum_mul]
  change Interpolate.value (Interpolate.χ S) y * _ = _
  rw [Interpolate.char_value]
  simp only [exponent,pow_ite,pow_one,pow_zero,← prod_filter,filter_mem_eq_inter,univ_inter]

def intrinsicPrice (w : I → ℕ) (d : ℕ) (p : Cube I → ℝ) :=
  jointProfile (active p) exponent d (fun i => (w i:ℝ)) (cutoffIndex (Fintype.card I))

variable {J : I → Type} [∀ i, Fintype (J i)] {d : ℕ}

/-- The actual Joint Profile of any chosen outer approximant, after
    cancelling equal monomials. No separate presentation is assumed. -/
theorem composition_joint (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) (hn : 0 < Fintype.card I) (hd : 0 < d)
    (p : Cube I → ℝ) (hp : Budget (fun i => bdeg (g i)) bit d p)
    (unit : ∀ z, |p z| ≤ 1) (legal : ∀ z b, f z = some b → 1/3 ≤ sgn b*p z) :
    degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g) ∧
    (degree (blocks J) (wildcard f g):ℝ) ≤
      3*(jointConstant*d*log (2*intrinsicPrice (fun i => bdeg (g i)) d p)) := by
  let v (i : I) := bdeg (g i)
  let L := intrinsicPrice v d p
  have bounded (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      |RoundingProfile.value (active p) (walshCoeff p) exponent y| ≤ 1 := by
    rw [← intrinsic]
    exact Interpolate.bounded hy unit
  obtain ⟨R,c,q⟩ := joint_round (active p) (walshCoeff p) exponent (Nat.cast_pos.mpr hd)
    (fun i => Nat.cast_pos.mpr (pos i)) hn _ le_rfl (active_price hp) bounded
  rw [← intrinsic] at q
  refine ⟨degree_mono _ (composition_le_wildcard f g),
    RoundingProfile.substitute f g p unit legal (depth L) c ?_⟩
  exact fun z hz => (q z hz).trans (by norm_num)

end PartialComposition.JointProfile
