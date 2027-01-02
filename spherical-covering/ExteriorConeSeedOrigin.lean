module

public import ExteriorConeSeedModes
public import ExteriorConeChebDerivative
public import ExteriorConeSeedInit

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z Finset

variable {s w : ℕ} {u : ℂ} {τ : ℝ}

/-- Carry consecutive values of `Tₖ(-2/11)` through the positive modes. -/
def originTail (a b : ℚ) : List (List ℤ) → Laurent s w
  | [] => 0
  | row :: rows => packedCoeff row * rat b.num b.den + originTail b (-4/11*b-a) rows

def origin (r : List (List ℤ)) : Laurent s w :=
  packedCoeff (r[0]?.getD []) + rat 2 1 * originTail 1 (-2/11) r.tail

private lemma scalarTail (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (r : List (List ℤ)) (k : ℕ) (a b : ℚ) (ha : (a : ℝ) = cheb (-2/11) k)
    (hb : (b : ℝ) = cheb (-2/11) (k+1)) :
    Scalar u (originTail a b r : Laurent s w) (fun _ =>
      ∑ j ∈ range r.length, coeff τ (r[j]?.getD []) * Hermite.mode (k+1+j) 0) := by
  induction r generalizing k a b with
  | nil => simpa [originTail] using (Scalar.zero (s := s) (w := w) u)
  | cons row rows ih =>
    have hc : ((-4/11*b-a : ℚ) : ℝ) = cheb (-2/11) (k+2) := by
      rw [cheb]
      push_cast
      rw [hb, ha]
      ring
    have hm : Scalar u (rat b.num b.den : Laurent s w) (fun _ => Hermite.mode (k+1) 0) := by
      rw [Hermite.mode_eq, show ((0:ℝ)-0.5)/2.75 = -2/11 by norm_num, ← hb, Rat.cast_def]
      exact Scalar.rat u _ b.den_pos
    rw [originTail]
    convert ((scalarCoeff hu he row).mul hm).add (ih (k+1) b _ hb hc) hu using 1
    funext z
    rw [List.length_cons, sum_range_succ', add_comm]
    simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero, List.getElem?_cons_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show k+1+(j+1) = k+1+1+j by omega]

theorem scalarOrigin (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (r : List (List ℤ)) : Scalar u (origin r : Laurent s w)
      (fun _ => f (r.length-1) (fun j => coeff τ (r[j]?.getD [])) 0) := by
  have h₂ : Scalar u (rat 2 1 : Laurent s w) (fun _ => 2) := by
    simpa using Scalar.rat (s := s) (w := w) u 2 (d := 1) (by decide)
  have ht := scalarTail (s := s) (w := w) hu he r.tail 0 1 (-2/11)
    (by norm_num [cheb]) (by norm_num [cheb])
  unfold origin
  convert (scalarCoeff hu he (r[0]?.getD [])).add (h₂.mul ht) hu using 1
  funext z
  simp only [f, List.length_tail, List.getElem?_tail, Nat.zero_add, Nat.add_comm 1]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
