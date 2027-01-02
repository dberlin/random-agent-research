module

public import FixedBox
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace SphericalCovering.FixedBox
open Real Set

/-! # Third- and fourth-order logarithmic enclosures

The positive abscissa may be arbitrarily close to zero. Cancel it in
both truncations before doing fixed-point arithmetic, then take the hull
of the signed endpoints before exponentiating. -/

private lemma rise {f d : ℝ → ℝ} (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (d x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ d x) {u : ℝ} (hu : 0 ≤ u) : f 0 ≤ f u := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))
  exact hm self_mem_Ici hu hu

/-- The sign of each derivative remainder holds for all nonnegative
arguments, not only in the convergence disk of the logarithm series. -/
theorem log_bracket {u : ℝ} (hu : 0 ≤ u) :
    u*(1-u*(1/2-u*(1/3-u/4))) ≤ log (1+u) ∧
    log (1+u) ≤ u*(1-u*(1/2-u/3)) := by
  let f := fun x : ℝ => x-x^2/2+x^3/3-log (1+x)
  let g := fun x : ℝ => x^4/4-f x
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (x^3/(1+x)) x := by
    have h := hasDerivAt_id' x
    have h₁ : 0 < 1+x := by positivity
    refine (((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.const_add 1).log h₁.ne')).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (x^4/(1+x)) x := by
    refine ((((hasDerivAt_id' x).pow 4).div_const 4).sub (hf x hx)).congr_deriv ?_
    norm_num
    field_simp
    ring
  have ha := rise (d := fun x => x^3/(1+x)) hf (fun _ _ => by positivity) hu
  have hb := rise (d := fun x => x^4/(1+x)) hg (fun _ _ => by positivity) hu
  norm_num [f,g] at ha hb
  constructor <;> linarith only [ha,hb]

theorem scaled_log_mem {x t r : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    let u := x*t
    log (1+u)*(r/x) ∈ uIcc (r*t*(1-u*(1/2-u*(1/3))))
      (r*t*(1-u*(1/2-u*(1/3-u*(1/4))))) := by
  let u := x*t
  have hu : 0 ≤ u := mul_nonneg hx.le ht
  obtain ⟨hl,hr⟩ := log_bracket hu
  have ha : t*(1-u*(1/2-u*(1/3-u*(1/4)))) ≤ log (1+u)/x := by
    rw [le_div_iff₀ hx]
    unfold u at *
    linarith only [hl]
  have hb : log (1+u)/x ≤ t*(1-u*(1/2-u*(1/3))) := by
    rw [div_le_iff₀ hx]
    unfold u at *
    linarith only [hr]
  dsimp only
  rw [show log (1+x*t)*(r/x) = r*(log (1+x*t)/x) by ring,mul_assoc r t,mul_assoc r t,mem_uIcc]
  rcases le_total 0 r with h|h
  · exact Or.inr ⟨mul_le_mul_of_nonneg_left ha h,mul_le_mul_of_nonneg_left hb h⟩
  exact Or.inl ⟨mul_le_mul_of_nonpos_left hb h,mul_le_mul_of_nonpos_left ha h⟩

def exponentBox (X T R : FixedBox) : FixedBox :=
  let U := X.mul T
  let RT := R.mul T
  let poly (Z : FixedBox) := RT.mul ((nat 1).sub (U.mul ((ratio 1 2).sub (U.mul Z))))
  let A := poly (ratio 1 3)
  let B := poly ((ratio 1 3).sub (U.mul (ratio 1 4)))
  A.join B

private theorem exponentBox_mem {X T R : FixedBox} {x t r : ℝ} (hx : X.Contains x)
    (ht : T.Contains t) (hr : R.Contains r) (hp : 0 < x) (hq : 0 ≤ t) :
    (exponentBox X T R).Contains (log (1+x*t)*(r/x)) := by
  have hu := hx.mul ht
  have h₁ : (nat 1).Contains 1 := by simpa using nat_at 1
  have h₂ : (ratio 1 2).Contains (1/2) := by simpa using ratio_at 1 2
  have h₃ : (ratio 1 3).Contains (1/3) := by simpa using ratio_at 1 3
  have h₄ : (ratio 1 4).Contains (1/4) := by simpa using ratio_at 1 4
  have hA := (hr.mul ht).mul (h₁.sub (hu.mul (h₂.sub (hu.mul h₃))))
  have hB := (hr.mul ht).mul (h₁.sub (hu.mul (h₂.sub (hu.mul (h₃.sub (hu.mul h₄))))))
  exact hA.join hB (scaled_log_mem hp hq)

def power (X T R : FixedBox) : FixedBox :=
  if T.ok && decide (0 ≤ T.lo) then (exponentBox X T R).exp else ⟨0,0,false⟩

theorem Contains.power {X T R : FixedBox} {x t r : ℝ} (hx : X.Contains x) (ht : T.Contains t)
    (hr : R.Contains r) (hp : 0 < x) : (X.power T R).Contains ((1+x*t)^(r/x)) := by
  unfold FixedBox.power
  split
  · rename_i h
    obtain ⟨hv,hl⟩ := (Bool.and_eq_true _ _).mp h
    have hl' : 0 ≤ T.lo := of_decide_eq_true hl
    have ht' : 0 ≤ t := (div_nonneg (by exact_mod_cast hl') (by norm_num [S])).trans (ht hv).1
    rw [rpow_def_of_pos (by positivity : 0 < 1+x*t)]
    exact (exponentBox_mem hx ht hr hp ht').exp
  · intro h
    contradiction

end SphericalCovering.FixedBox
