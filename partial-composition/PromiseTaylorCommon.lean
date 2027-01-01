module

public import PromiseTaylorLegal
public import PromiseBoost

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {b L j : ℕ} {h : ℝ}

/-- Floor truncation loses no additive term. The input degree L is for error
1/9, obtained by the odd cubic on the promise of the composed function. -/
theorem common (f : Promise (Cube I)) (g : I → Promise (Cube B)) (hp : 0 < h)
    (hb : 0 < b) (low : ∀ i, b ≤ udeg (ordinary B) (g i) (1/(1+2*h))) :
    let D := udeg (blocks fun _ : I => B) (composition f g) (1/3)
    (udeg (ordinary I) f (1/3):ℝ) ≤ 3 * (D:ℝ) / b + (60:ℝ) * D * Real.sqrt h := by
  let A := blocks fun _ : I => B
  let F := composition f g
  let D := udeg A F (1/3)
  let L := udeg A F (1/9)
  let j := ⌊20 * L * Real.sqrt h⌋₊
  let R := fun i => Classical.choice (rows (g i) hb hp (low i))
  obtain ⟨p,ap⟩ := udeg_spec A F (by norm_num : (0:ℝ) ≤ 1/9)
  have pay : 20 * L * Real.sqrt h < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have a : udeg (ordinary I) f (1/3) ≤ L/b + j := extract R hp hb ap pay
  have amp : L ≤ 3 * D := promise_boost A F (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num) (by norm_num : ((1:ℝ)/3)^2 ≤ 1/9)
  have bill : ((L/b:ℕ):ℝ) ≤ 3 * (D:ℝ) / b := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr
    exact_mod_cast (Nat.div_mul_le_self L b).trans amp
  have loss : (j:ℝ) ≤ (60:ℝ) * D * Real.sqrt h := by
    have hL : (L:ℝ) ≤ 3 * D := by exact_mod_cast amp
    apply (Nat.floor_le (by positivity : 0 ≤ 20 * L * Real.sqrt h)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact le_trans (by exact_mod_cast a : (udeg (ordinary I) f (1/3):ℝ) ≤ ((L/b:ℕ):ℝ)+j)
    (add_le_add bill loss)

end PartialComposition.Unbounded.PromiseTaylor
