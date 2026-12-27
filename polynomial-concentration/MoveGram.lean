module

public import MoveEnergy

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge
open scoped BigOperators RealInnerProductSpace

variable {X E : Type*}

/-- Finite Gram kernels, given as finite sums of scalar products. -/
inductive Gram : (X → X → ℝ) → Prop where
  | rank (a : X → ℝ) : Gram (fun x y => a x * a y)
  | add {f g} (hf : Gram f) (hg : Gram g) : Gram (fun x y => f x y + g x y)

theorem Gram.zero : Gram (fun _ _ : X => 0) := by simpa using Gram.rank (fun _ : X => 0)

theorem Gram.const {c : ℝ} (hc : 0 ≤ c) : Gram (fun _ _ : X => c) := by
  simpa only [Real.mul_self_sqrt hc] using Gram.rank (fun _ : X => Real.sqrt c)

theorem Gram.mul {f g : X → X → ℝ} (hf : Gram f) (hg : Gram g) : Gram (fun x y => f x y * g x y) := by
  induction hf with
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | rank a =>
    induction hg with
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | rank b =>
      have h (x y : X) : a x * a y * (b x * b y) = a x * b x * (a y * b y) := mul_mul_mul_comm .. 
      simp only [h]; exact .rank (fun x => a x * b x)

theorem Gram.pow {f : X → X → ℝ} (hf : Gram f) (n : ℕ) : Gram (fun x y => f x y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable [Fintype X]

/-- Elimination of a pivot in the Cauchy kernel. The vector multiplying the
kernel vanishes at zero diagonal entries. -/
theorem Gram.cauchy (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    Gram (fun x y => (if u x = 0 then (0 : ℝ) else 1) * (if u y = 0 then 0 else 1) / (u x + u y)) := by
  classical
  suffices ∀ (S : Finset X) (a : X → ℝ), (∀ x, x ∉ S → a x = 0) → (∀ x, u x = 0 → a x = 0) →
      Gram (fun x y => a x * a y / (u x + u y)) by
    exact this univ _ (by simp) (by intro x h; simp [h])
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha _
    have h (x : X) : a x = 0 := ha x (by simp)
    simp only [h, zero_mul, zero_div]; exact .zero
  | insert i S hi ih =>
    intro a ha hz
    by_cases hu0 : u i = 0
    · apply ih a _ hz
      intro x hx
      by_cases he : x = i
      · exact hz x (he.symm ▸ hu0)
      exact ha x (by simp [he,hx])
    have hr : 0 < u i := (hu i).lt_of_ne (Ne.symm hu0)
    let b (x : X) := a x * (u x - u i) / (u x + u i)
    let c (x : X) := a x / (u x + u i)
    have hb : Gram (fun x y => b x * b y / (u x + u y)) := by
      apply ih
      · intro x hx
        by_cases he : x = i
        · simp [b, he]
        · simp [b, ha x (by simp [he,hx])]
      · intro x hx; simp [b, hz x hx]
    have he (x y : X) : a x * a y / (u x + u y) =
        2*u i*(c x*c y) + b x*b y/(u x + u y) := by
      rcases (hu x).eq_or_lt with hx|hx
      · simp [b,c,hz x hx.symm]
      rcases (hu y).eq_or_lt with hy|hy
      · simp [b,c,hz y hy.symm]
      unfold b c; field_simp; ring
    simp only [he]
    exact ((Gram.const (by positivity : 0 ≤ 2*u i)).mul (.rank c)).add hb

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Gram.inner (P : X → E) : Gram (fun x y => ⟪P x,P y⟫) := by
  classical
  suffices ∀ (S : Finset X) (a : X → E), (∀ x, x ∉ S → a x = 0) →
      Gram (fun x y => ⟪a x,a y⟫) from this univ P (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    have h (x : X) : a x = 0 := ha x (by simp)
    simp only [h, inner_zero_left]; exact .zero
  | insert i S hi ih =>
    intro a ha
    by_cases h : a i = 0
    · apply ih
      intro x hx
      by_cases he : x = i
      · rwa [he]
      exact ha x (by simp [he,hx])
    let c := ‖a i‖^2
    have hc : 0 < c := by unfold c; positivity
    let b (x : X) := ⟪a x,a i⟫
    let w (x : X) := a x - (b x / c) • a i
    have hw : Gram (fun x y => ⟪w x,w y⟫) := by
      apply ih
      intro x hx
      by_cases he : x = i
      · simp [w, he, b, c, h]
      · simp [w, b, ha x (by simp [he,hx])]
    have he (x y : X) : ⟪a x,a y⟫ = c⁻¹*(b x*b y) + ⟪w x,w y⟫ := by
      unfold w b
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (a i) (a y), real_inner_self_eq_norm_sq]
      change _ = _ + (_ - (_ - _ * (_ * c)))
      field_simp; ring
    simp only [he]
    exact ((Gram.const (inv_pos.mpr hc).le).mul (.rank b)).add hw

theorem Gram.distance (P : X → E) : Gram (fun x y => 1-D (P x) (P y)) := by
  let u (x : X) := ‖P x‖^2
  let z (x : X) : ℝ := if u x = 0 then 1 else 0
  let a (x : X) : ℝ := if u x = 0 then 0 else 1
  have he (x y : X) : 1-D (P x) (P y) =
      z x*z y + 2 * (⟪P x,P y⟫ * (a x*a y/(u x+u y))) := by
    by_cases hx : P x = 0
    · by_cases hy : P y = 0 <;> simp [D,z,u,hx,hy]
    by_cases hy : P y = 0
    · simp [D,z,u,hx,hy]
    have hx' : 0 < ‖P x‖ := norm_pos_iff.mpr hx
    have hy' : 0 < ‖P y‖ := norm_pos_iff.mpr hy
    simp [D, z, a, u, hx, hy, norm_sub_sq_real]
    field_simp
    ring
  simp only [he]
  exact (Gram.rank z).add ((Gram.const (by norm_num : (0 : ℝ) ≤ 2)).mul
    ((Gram.inner P).mul (Gram.cauchy u (fun _ => sq_nonneg _))))

theorem Gram.power (P : X → E) (n : ℕ) : Gram (fun x y => (1-D (P x) (P y)/2)^n) := by
  apply Gram.pow
  have he (x y : X) : 1-D (P x) (P y)/2 = 1/2*(1 + (1-D (P x) (P y))) := by ring
  simp only [he]
  exact (Gram.const (by norm_num : (0 : ℝ) ≤ 1/2)).mul ((Gram.const zero_le_one).add (.distance P))

end Move
#print axioms Move.Gram.power
