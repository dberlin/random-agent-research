module

public import PromiseCodeExample
public import PromiseTaylorLower

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

/-- The Taylor lower bound and the explicit decoder have matching order
for every k≥2 and d≥k², in particular for d=k³. -/
theorem matching {k d : ℕ} (two : 2 ≤ k) (large : k^2 ≤ d) :
    ∃ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B)
        (f : Promise (Cube I)) (g : Promise (Cube B)),
      let D := udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3)
      let x := (d:ℝ) * (udeg (ordinary B) g (1/3):ℝ)^(1/3:ℝ)
      udeg (ordinary I) f (1/3) = d ∧
      k^3 ≤ udeg (ordinary B) g (1/3) ∧ udeg (ordinary B) g (1/3) ≤ 200*k^3 ∧
      (d:ℝ)*k ≤ x ∧ x ≤ 4668*D ∧ D ≤ 1228*d*k := by
  obtain ⟨I,B,finI,ne,finB,f,g,e,lo,hi,upper⟩ := examples two large
  have gp : 0 < udeg (ordinary B) g (1/3) := lt_of_lt_of_le (by positivity) lo
  have h := PromiseTaylor.cube_root (J:=fun _ => B) f (fun _ => g) (fun _ => gp)
  refine ⟨I,B,finI,ne,finB,f,g,e,lo,hi,?_,?_,upper⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have base : (k:ℝ)^3 ≤ (udeg (ordinary B) g (1/3):ℝ) := by exact_mod_cast lo
    have root := Real.rpow_le_rpow (by positivity) base (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast (k:ℝ) 3,← Real.rpow_mul (Nat.cast_nonneg _),
      show (↑(3:ℕ):ℝ) * (1/3:ℝ) = 1 by norm_num,Real.rpow_one] at root
    exact root
  simpa only [e,inf'_const] using h

end PartialComposition.Unbounded.PromiseCode
