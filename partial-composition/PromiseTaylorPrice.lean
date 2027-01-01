module

public import PromiseTaylorPadding
public import DyadicBoost

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {J : I → Type} [∀ i,Fintype (J i)]

lemma weak_price {B : Type} [Fintype B] (g : Promise (Cube B)) {h : ℝ}
    (hp : 0 < h) (hi : h ≤ 1) :
    h * udeg (ordinary B) g (1/3) / 1536 ≤ (udeg (ordinary B) g (1/(1+2*h)):ℝ) := by
  have den : 0 < 1+2*h := by positivity
  have lt : 1/(1+2*h) < 1 := (div_lt_one den).mpr (by linarith)
  have gain : 2*h/3 ≤ 1-1/(1+2*h) := by
    rw [le_sub_comm,div_le_iff₀ den]
    nlinarith
  have a := dyadic_boost (by positivity) lt g
  linarith only [a,mul_le_mul_of_nonneg_right gain
    (Nat.cast_nonneg (α:=ℝ) (udeg (ordinary B) g (1/3)))]

/-- Parameterized arity-free lower estimate. The minimum is taken at the
weak error 1/(1+2h) on each inner promise, not on an extension. -/
theorem minimum_curve [Nonempty I] (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < udeg (ordinary (J i)) (g i) (1/3)) {h : ℝ} (hp : 0 < h) (hi : h ≤ 1) :
    let m := univ.inf' univ_nonempty (fun i => udeg (ordinary (J i)) (g i) (1/3))
    let b := univ.inf' univ_nonempty (fun i => udeg (ordinary (J i)) (g i) (1/(1+2*h)))
    let D := udeg (blocks J) (composition f g) (1/3)
    0 < b ∧ h * m / 1536 ≤ (b:ℝ) ∧
    (udeg (ordinary I) f (1/3):ℝ) ≤ 3 * (D:ℝ) / b + (60:ℝ) * D * Real.sqrt h := by
  let d := fun i => udeg (ordinary (J i)) (g i) (1/3)
  let u := fun i => udeg (ordinary (J i)) (g i) (1/(1+2*h))
  let m := univ.inf' univ_nonempty d
  let b := univ.inf' univ_nonempty u
  have hm : 0 < m := le_inf' univ_nonempty d (fun i _ => pos i)
  have lower : h * m / 1536 ≤ (b:ℝ) := by
    apply Nat.ceil_le.mp
    refine le_inf' univ_nonempty u (fun i _ => Nat.ceil_le.mpr ?_)
    have a : m ≤ d i := inf'_le d (mem_univ i)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) hp.le)
      (by norm_num)).trans (weak_price (g i) hp hi)
  have hb : 0 < b := (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) lower)
  exact ⟨hb,lower,curve f g hp hb (fun i => inf'_le u (mem_univ i))⟩

end PartialComposition.Unbounded.PromiseTaylor
