module

public import PromiseTaylorPrice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset
open scoped Classical

private lemma optimize {x h b D u : ℝ} (xp : 0 < x) (bp : 0 < b) (dn : 0 ≤ D)
    (paid : x / 1536 ≤ b) (eq : Real.sqrt h * x = 1)
    (curve : u ≤ 3*D/b + 60*D*Real.sqrt h) : u*x ≤ 4668*D := by
  have a : (3*D/b)*x ≤ 4608*D := by
    calc
      _ ≤ (3*D/b)*(1536*b) := mul_le_mul_of_nonneg_left (by linarith only [paid]) (by positivity)
      _ = (3*D/b*b)*1536 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ bp.ne']; ring
  apply (mul_le_mul_of_nonneg_right curve xp.le).trans
  rw [add_mul,mul_assoc (60*D),eq,mul_one]
  linarith only [a]

/-- Arity-independent lower bound for arbitrary partial outer and inner
functions. Every degree here is promise-only at error 1/3. -/
theorem cube_root {I : Type} [Fintype I] [Nonempty I] {J : I → Type} [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < udeg (ordinary (J i)) (g i) (1/3)) :
    let m := univ.inf' univ_nonempty (fun i => udeg (ordinary (J i)) (g i) (1/3))
    (udeg (ordinary I) f (1/3):ℝ) * (m:ℝ)^(1/3:ℝ) ≤
      4668 * (udeg (blocks J) (composition f g) (1/3):ℝ) := by
  let d := fun i => udeg (ordinary (J i)) (g i) (1/3)
  let m := univ.inf' univ_nonempty d
  have hm : 1 ≤ m := le_inf' univ_nonempty d (fun i _ => pos i)
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  let x := (m:ℝ)^(1/3:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow one (by norm_num)
  have xp : 0 < x := zero_lt_one.trans_le hx
  have cubed : x^3 = (m:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,Real.rpow_one]
  let h := (x⁻¹)^2
  have hp : 0 < h := by unfold h; positivity
  have hi : h ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx)
  have paid : h * m = x := by
    rw [← cubed]
    unfold h
    field_simp
  have root : Real.sqrt h * x = 1 := by
    rw [show h = (x⁻¹)^2 from rfl,Real.sqrt_sq (by positivity),inv_mul_cancel₀ xp.ne']
  obtain ⟨hb,price,cap⟩ := minimum_curve f g pos hp hi
  change h * (m:ℝ) / 1536 ≤ _ at price
  rw [paid] at price
  exact optimize xp (Nat.cast_pos.mpr hb) (Nat.cast_nonneg _) price root cap

end PartialComposition.Unbounded.PromiseTaylor
