module
public import WeightedPort

@[expose] public section
namespace PartialComposition.Weighted.Port
noncomputable section

theorem energy_nonneg {t : ℝ} (ht : |t| ≤ 1) (a b c d : ℝ) :
    0 ≤ energy t a b c d := by
  have hw := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr ht)
  unfold energy
  positivity

theorem link_sq {t : ℝ} (ht : |t| ≤ 1) (a b c d x y z u : ℝ) :
    (link t a b c d x y z u)^2 ≤ energy t x y z u * energy t a b c d := by
  have hw := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr ht)
  apply sub_nonneg.mp
  unfold link energy
  generalize 1 - t^2 = w at hw ⊢
  calc
    0 ≤ (a*y - b*x)^2 + w * ((a*z - c*x)^2 + (a*u - d*x)^2 +
        (b*z - c*y)^2 + (b*u - d*y)^2) + (w * (c*u - d*z))^2 := by positivity
    _ = _ := by ring

def testLink (s : Bool) (t a b c d v : ℝ) :=
  if s then link t a b c d (-t*v) v (-v) 0 else link t a b c d v (t*v) 0 v

theorem testLink_sq (s : Bool) {t : ℝ} (ht : |t| ≤ 1) (a b c d v : ℝ) :
    (testLink s t a b c d v)^2 ≤ (2*v^2) * energy t a b c d := by
  unfold testLink
  split <;> refine (link_sq ht _ _ _ _ _ _ _ _).trans_eq ?_ <;>
    congr 1 <;> unfold energy <;> ring

theorem testLink_D (s : Bool) (t a b c d v : ℝ) :
    testLink s t (-t*b - (1-t^2)*d) (-t*a - (1-t^2)*c) (-b + t*d) (-a + t*c) v =
      sgn s * testLink s t a b c d v := by
  cases s <;> simp [testLink, sgn, link] <;> ring

#check energy_nonneg
#print axioms energy_nonneg
#check link_sq
#print axioms link_sq
#check testLink
#check testLink_sq
#print axioms testLink_sq
#check testLink_D
#print axioms testLink_D
end
end PartialComposition.Weighted.Port
