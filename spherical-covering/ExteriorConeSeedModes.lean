module

public import ExteriorConeChebDerivative
public import ExteriorConeProjectionOps
import all ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z Ops Finset

variable {s w : ℕ} {u : ℂ} {τ : ℝ}

/-- Input rows already include the factor two on positive reciprocal modes. -/
noncomputable def coeff (τ : ℝ) (row : List ℤ) : ℝ :=
  ∑ i ∈ range row.length, ((row[i]?.getD 0 : ℤ) : ℝ) * cheb (82*τ-1) i / 2^100

def packFrom (i : ℕ) : List ℤ → Laurent s w
  | [] => 0
  | a :: row => rat a (2^100) * xMode i + packFrom (i+1) row

def packedCoeff (row : List ℤ) : Laurent s w := packFrom 0 row

def zMode (k : ℕ) : Laurent s w := ⟨Data.yPow (2*k) + 1,0,k,2⟩

lemma scalarMode (u : ℂ) (_hu : ‖u‖ = 1) (k : ℕ) :
    Scalar u (zMode k : Laurent s w) (Hermite.mode k) := by
  refine ⟨show 0 < 2 by decide,_,(Models.yPow (2*k)).add Models.one,fun z y hy => ?_⟩
  have hn := hy.1
  rw [Hermite.mode_eq]
  simp [sample,zMode,map_pow,atY,two_mul k]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)), ← mul_assoc,
    mul_comm _ (2:ℂ), symmetric hn hy.2 k,pow_add,inv_pow]
  field_simp

private lemma scalarX (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ)) (i : ℕ) :
    Scalar u (xMode i : Laurent s w) (fun _ => cheb (82*τ-1) i) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine ⟨show 0 < 2 by decide,_,(Models.xPow (2*i)).add Models.one,fun _ y _ => ?_⟩
  simp [sample,xMode,map_pow,atX,two_mul i]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)), ← mul_assoc,
    mul_comm _ (2:ℂ), symmetric hn he i,pow_add,inv_pow]
  field_simp

private lemma scalarFrom (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (i : ℕ) (row : List ℤ) :
    Scalar u (packFrom i row : Laurent s w) (fun _ =>
      ∑ j ∈ range row.length, ((row[j]?.getD 0 : ℤ) : ℝ) * cheb (82*τ-1) (i+j) / 2^100) := by
  induction row generalizing i with
  | nil => simpa [packFrom] using (Scalar.zero (s := s) (w := w) u)
  | cons a row ih =>
    have h := ((Scalar.rat u a (d := 2^100) (by decide)).mul (scalarX hu he i)).add
      (ih (i+1)) hu
    rw [packFrom]
    convert h using 1
    funext z
    rw [List.length_cons, sum_range_succ', add_comm]
    simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero,
      List.getElem?_cons_succ, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    · ring
    refine sum_congr rfl fun j _ => ?_
    rw [show i+(j+1) = i+1+j by omega]

lemma scalarCoeff (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ)) (row : List ℤ) :
    Scalar u (packedCoeff row : Laurent s w) (fun _ => coeff τ row) := by
  simpa only [packedCoeff, coeff, Nat.zero_add] using scalarFrom (s := s) (w := w) hu he 0 row

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
