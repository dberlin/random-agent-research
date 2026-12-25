module
public import Colored
public import Rounding

@[expose] public section
namespace PartialComposition.Secret
open Round
open scoped Classical
noncomputable section

variable {I L W : Type}

/-- The total, positive DNF for one color. No uniqueness test occurs here. -/
def Family.colorOr (F : Family I L W) (b : Bool) (x : Cube I) : Prop :=
  ∃ w, F.Hits x w ∧ F.color w = b

theorem Family.color_mono (F : Family I L W) (b : Bool) : Monotone (F.colorOr b) := by
  rintro x y h ⟨w, ⟨u, hits⟩, c⟩
  refine ⟨w, ⟨u, fun j => ?_⟩, c⟩
  have e := h (F.key w j)
  rw [hits j] at e
  exact le_antisymm le_top e

theorem Family.color_extends (F : Family I L W) (b : Bool) {x : Cube I} {s : Bool}
    (legal : F.promise x = some s) : F.colorOr b x ↔ s = b := by
  obtain ⟨w, hit, color, uniq⟩ := F.legal.mp legal
  constructor
  · rintro ⟨v, h, c⟩
    rw [uniq v h, color] at c
    exact c
  · exact fun h => ⟨w, hit, color.trans h⟩

private theorem wide_bound {z : ℝ} (h : |z| ≤ 5/4) : |cubic z| ≤ 1 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have upper {x : ℝ} (a : -(5/4) ≤ x) : cubic x ≤ 1 := by
    rw [← sub_nonneg, Round.factor]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have neg := upper (x:=-z) (by linarith)
  rw [show cubic (-z) = -cubic z from odd 1 z] at neg
  exact abs_le.mpr ⟨by linarith, upper l⟩

private theorem wide_margin {z : ℝ} (l : 1/4 ≤ z) (u : z ≤ 5/4) : 1/3 ≤ cubic z := by
  have q : 0 ≤ (z-1/4)*(3-z^2-z/4-1/16) :=
    mul_nonneg (by linarith) (by nlinarith)
  unfold cubic; linarith

variable [Fintype I] {f : Promise (Cube I)} {d : ℕ} {p : Cube I → ℝ}

/-- An ordinary error-1/3 polynomial for any total extension of either color
    gives a globally bounded sign approximant after one cubic. -/
theorem extension_transfer (b : Bool) (g : Cube I → Prop)
    (ext : ∀ x s, f x = some s → (g x ↔ s = b))
    (deg : Deg (ordinary I).coord d p)
    (err : ∀ x, |p x - (if g x then 1 else 0)| ≤ 1/3) : bdeg f ≤ 3*d := by
  let z := fun x => (3/4:ℝ)*sgn b*(2*p x-1)
  have bound (x) : |z x| ≤ 5/4 := by
    have h := abs_le.mp (err x)
    unfold z
    rw [abs_mul, abs_mul, abs_sgn, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4), mul_one]
    have u : |2*p x-1| ≤ 5/3 := by
      rw [abs_le]
      split at h <;> constructor <;> linarith
    linarith
  have dz : Deg (ordinary I).coord d z := ((deg.smul 2).sub (Deg.constant 1)).smul _
  refine minimum (p:=fun x => cubic (z x)) ⟨?_, fun x => wide_bound (bound x), ?_⟩
  · exact iter_deg dz 1
  intro x s h
  have l : 1/4 ≤ sgn s * z x := by
    have e := abs_le.mp (err x)
    rw [ext x s h] at e
    cases b <;> cases s <;> norm_num [z, sgn] at e ⊢ <;> linarith
  have u := le_abs_self (sgn s * z x)
  rw [abs_mul, abs_sgn, one_mul] at u
  have m := wide_margin l (u.trans (bound x))
  cases s
  · simp only [sgn, Bool.false_eq_true, ite_false, neg_one_mul] at m ⊢
    rwa [show cubic (-z x) = -cubic (z x) from odd 1 _] at m
  · simpa [sgn] using m

/-- No quadratic postprocessor of the centered input can satisfy the global
    bound and both margins. This is not a lower bound on function degrees. -/
theorem no_quadratic (a b c : ℝ) :
    let Q := fun x : ℝ => a*x^2 + b*x + c
    ¬ (1/3 ≤ Q (1/3) ∧ Q (-1/3) ≤ -1/3 ∧ Q (5/3) ≤ 1 ∧ -1 ≤ Q (-5/3)) := by
  dsimp
  rintro ⟨u, v, x, y⟩
  linarith

theorem Family.color_degree (F : Family I L W) (b : Bool)
    (deg : Deg (ordinary I).coord d p)
    (err : ∀ x, |p x - (if F.colorOr b x then 1 else 0)| ≤ 1/3) :
    bdeg F.promise ≤ 3*d :=
  extension_transfer b _ (fun _ _ h => F.color_extends b h) deg err

#check Family.color_mono
#print axioms Family.color_mono
#check Family.color_extends
#print axioms Family.color_extends
#check extension_transfer
#print axioms extension_transfer
#check no_quadratic
#print axioms no_quadratic
#check Family.color_degree
#print axioms Family.color_degree
end
end PartialComposition.Secret
