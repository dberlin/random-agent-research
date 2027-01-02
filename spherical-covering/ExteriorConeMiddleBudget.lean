module

public import ExteriorConeMiddleWeight
public import ExteriorConeMiddleNet
public import ExteriorConeControl
public import ExteriorConeDiagonal

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set Diagonal

namespace Budget

/-- Unshifted signed channels. The root and the feasibility cut have both
been removed; the only split of the transverse variable is at zero. -/
def price (s : Strip) (n : ℕ) (K T x : ℝ) :=
  let a := axis n K T
  let D := Divide.first n a x
  let E := Divide.second n a x
  let H := Divide.expand n K T (degree s) (C16.H s n K)
  L s n K * diffAt a (diffAt a (angularG₀ n)) x -
    (T * H 1 0 E - (1-1/(n:ℝ))*√K * H 0 1 E) - E 0 0 -
    √K * Divide.expand n K T (degree s) (C16.C s n K) 1 0 D

def aux (s : Strip) (n : ℕ) (K T x : ℝ) :=
  let D := Divide.first n (axis n K T) x
  let C := Divide.expand n K T (degree s) (C16.C s n K)
  √K*C 0 1 D - Divide.expand n K T (degree s) (C16.B s n K) 0 0 D +
    s.b.theta*√K*C 1 0 (moment n x)

def loss (s : Strip) (n : ℕ) (K T x : ℝ) :=
  let D := Divide.first n (axis n K T) x
  let E := Divide.second n (axis n K T) x
  (Left.dhShift s:ℝ) * |T*E 1 0-(1-1/(n:ℝ))*√K*E 1 1| +
    0.00001*E 0 0 + ((Left.dcShift s:ℝ)+0.00001) * |√K*D 1 0|

def charge (s : Strip) (n : ℕ) (K T x : ℝ) :=
  let D := Divide.first n (axis n K T) x
  0.005*|D 0 0| + (Left.dcShift s:ℝ)*|√K*(D 1 1+s.b.theta*moment n x 1 0)|

def Check (s : Strip) (n : ℕ) (K T x : ℝ) :=
  Feasible s (price s n K T x-loss s n K T x) (simpleWeight s n K x)
    |√K*angularN n x| (|aux s n K T x|+charge s n K T x)

private lemma perturbed {a h c g F L C : ℝ} (z m y : ℝ) (hm : 0 ≤ m)
    (hh : |h| ≤ L) (hc : |c| ≤ C) (hg : |g| ≤ 0.00001) (hf : F ≤ 1.00001) :
    a-(L*|z|+0.00001*m+(C+0.00001)*|y|) ≤ a-h*z-(F-1)*m-(c+g)*y := by
  have bound {w b : ℝ} (t : ℝ) (hw : |w| ≤ b) : w*t ≤ b*|t| := by
    simpa only [abs_mul] using (le_abs_self (w*t)).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg t) : |w*t| ≤ b*|t|)
  linarith only [bound z hh,bound y ((abs_add_le c g).trans (add_le_add hc hg)),
    mul_le_mul_of_nonneg_right hf hm]

private lemma perturbed_aux {j c f C : ℝ} (m y : ℝ)
    (hc : |c| ≤ C) (hf : |f| ≤ 0.005) : |j-f*m+c*y| ≤ |j|+(0.005*|m|+C*|y|) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,← add_assoc]
  refine add_le_add ((abs_sub j (f*m)).trans ?_) (mul_le_mul_of_nonneg_right hc (abs_nonneg y))
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hf (abs_nonneg m)) _

theorem Check.middle {s : Strip} {n : ℕ} {K T x t : ℝ} (h : Check s n K T x)
    (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : Bounds s n K)
    (hT : T ∈ Icc (0:ℝ) 1) (hm : 0 ≤ Divide.second n (axis n K T) x 0 0) :
    MiddleCheck hs t T x := by
  obtain ⟨hf,hg,hj⟩ := diagonal_bounds hs ht ht₀ he hb hT
  obtain ⟨hh,hc⟩ := shift_bounds hs ht ht₀ he hb
  have h₁ : |Divide.hShift hs t| ≤ (Left.dhShift s:ℝ) := by
    refine hh.trans_eq ?_
    cases s <;> norm_num [Left.dhShift]
  have h₂ : |Divide.cShift hs t| ≤ (Left.dcShift s:ℝ) := by
    refine hc.trans_eq ?_
    cases s <;> norm_num [Left.dcShift]
  let a := axis n K T
  let D := Divide.first n a x
  let E := Divide.second n a x
  have hA : price s n K T x-loss s n K T x ≤
      Divide.basePrice hs t T (diffAt a (diffAt a (angularG₀ n)) x) E -
        √K*Divide.linearPrice hs t T D := by
    refine (perturbed (a := price s n K T x) (T*E 1 0-(1-1/(n:ℝ))*√K*E 1 1) _
      (√K*D 1 0) hm h₁ h₂ hg hf).trans_eq ?_
    unfold price Divide.basePrice Divide.linearPrice Divide.column
    dsimp only [D,E,a]
    ring
  have hJ : |Divide.baseAux hs t T D + s.b.theta*√K*Divide.column hs t T (moment n x)| ≤
      |aux s n K T x|+charge s n K T x := by
    refine le_trans (le_of_eq (congrArg abs ?_))
      (perturbed_aux (j := aux s n K T x) (D 0 0) (√K*(D 1 1+s.b.theta*moment n x 1 0)) h₂ hj)
    unfold aux Divide.baseAux Divide.column
    dsimp only [D,a]
    ring
  obtain ⟨ha,hw,hv,hj'⟩ := Feasible.widen h hA le_rfl (le_refl |√K*angularN n x|) hJ
  exact middle_of_weight hs t T (simpleWeight_le hs x) ha hw hv hj'

end Budget
end SphericalCovering.AngularLoss.Exterior.C16.Cone
