module

public import PromiseTaylorEllipse

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset
open scoped Classical

variable {h : ℝ} {L : ℕ} {α : Type}

private lemma form_scalar (a : ℝ) :
    Form (ordinary Unit).coord 0 0 (fun _ (_ : Unit → ℂ) => (a:ℂ)) :=
  Form.scalar (Deg.const a)

private lemma affine_form (h : ℝ) :
    Form (ordinary Unit).coord 1 0 (fun _ (u : Unit → ℂ) => shift h (u ())) := by
  convert ((form_scalar (1+1/(4*h))).mono (by decide : 0 ≤ 1) le_rfl).add
    ((form_scalar (1/(4*h))).slot ()) using 1
  funext x u
  unfold shift
  push_cast
  ring

private lemma power_form (a h : ℝ) (n : ℕ) :
    Form (ordinary Unit).coord n 0 (fun _ (u : Unit → ℂ) => (a:ℂ)*shift h (u ())^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using form_scalar a
  | succ n ih =>
    simp only [pow_succ,← mul_assoc]
    exact ih.mul (affine_form h)

/-- Apply the ellipse inequality to the normalized real interval. Terms of
order above L may be indexed in the sum, but must vanish individually. -/
theorem growth (hp : 0 < h) (s : Finset α) (a : α → ℝ) (n : α → ℕ)
    (van : ∀ i ∈ s, L < n i → a i = 0)
    (bd : ∀ w : ℝ, 1 ≤ w → 2*h*(w-1) ≤ 1 → |∑ i ∈ s, a i * w^n i| ≤ 10/9)
    (w : ℂ) (hw : ‖w‖ ≤ 32) :
    ‖∑ i ∈ s, (a i:ℂ) * w^n i‖ ≤ 10/9 * Real.exp (20*Real.sqrt h)^L := by
  let F := fun (_ : Cube Unit) (u : Unit → ℂ) =>
    ((9/10:ℝ):ℂ) * ∑ i ∈ s, (a i:ℂ)*shift h (u ())^n i
  have form : Form (ordinary Unit).coord L 0 F := by
    have sum : Form (ordinary Unit).coord L 0 (fun _ (u : Unit → ℂ) =>
        ∑ i ∈ s, (a i:ℂ)*shift h (u ())^n i) := by
      apply Form.sum s (fun i _ u => (a i:ℂ)*shift h (u ())^n i)
      intro i hi
      rcases le_or_gt (n i) L with small|big
      · exact (power_form (a i) h _).mono small le_rfl
      · simp only [van i hi big,Complex.ofReal_zero,zero_mul]
        exact Form.zero
    simpa only [zero_add] using (form_scalar (9/10)).mul sum
  let x : Cube Unit := fun _ => false
  have unit (y : Unit → ℝ) (b : ∀ i, |y i| ≤ 1) : ‖F x (fun i => y i)‖ ≤ 1 := by
    let t := (y ()+1)/(4*h)
    have den : 0 < 4*h := by positivity
    have a0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp (b ())).1]) den.le
    have a1 : 2*h*((1+t)-1) ≤ 1 := by
      have e : t * (4*h) = y ()+1 := div_mul_cancel₀ _ den.ne'
      linarith only [e,(abs_le.mp (b ())).2]
    have e : shift h (y ()) = ((1+t:ℝ):ℂ) := by simp [shift,t]
    unfold F
    rw [e,← show ((∑ i ∈ s, a i * (1+t)^n i : ℝ):ℂ) =
        ∑ i ∈ s, (a i:ℂ) * ((1+t:ℝ):ℂ)^n i from by
          simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow],
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/10)]
    linarith only [bd (1+t) (by linarith) a1]
  have gain := Ellipse.growth form x unit (Real.exp (20*Real.sqrt h))
    (Real.one_lt_exp_iff.mpr (by positivity)) (fun _ => pull h w) (fun _ => -1)
    (fun _ => by norm_num) (fun _ => within hp hw)
  unfold F at gain
  rw [cancel hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/10)] at gain
  linarith only [gain]

end PartialComposition.Unbounded.PromiseTaylor
