module

public import SmallReserve

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Smooth Form Disk
open scoped Classical
variable {I J Ω : Type} {x : J → Ω → ℝ} {A : ℕ → I → Ω → ℝ} {F : Field Ω I}
  {g b : Ω → ℝ} {d c j : ℕ}

lemma coefficient {p : Polynomial ℂ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : ℂ, ‖t‖ ≤ r → ‖p.eval t‖ ≤ M) (a : ℕ) : ‖p.coeff a‖ ≤ M * (2/r)^a := by
  induction a generalizing p M with
  | zero => rw [pow_zero,mul_one,Polynomial.coeff_zero_eq_eval_zero]; exact h 0 (by simpa using hr.le)
  | succ a ih =>
    rw [pow_succ',← mul_assoc,← Polynomial.coeff_divX]
    exact ih (remainder hr h)

def near (F : Field Ω I) (A : ℕ → I → Ω → ℝ) (d j : ℕ) (b : Ω → ℝ) :=
  ∀ i < j, ∀ z w, (∀ t, ‖w t-(A i t z:ℂ)‖ ≤ δ i-δ j) → ‖F z w‖ ≤ b z*2^(k d i+1)

def step (A : ℕ → I → Ω → ℝ) (j : ℕ) (t : I) (z : Ω) := A (j+1) t z - A j t z

def child (b g : Ω → ℝ) (j a : ℕ) (z : Ω) := b z * (2/reach j (g z))^a

/-- A single sequence is controlled on the whole cube with g=1 and on
    the legal subset with g=2. No change in the resulting polynomial. -/
def Rapid (A : ℕ → I → Ω → ℝ) (g : Ω → ℝ) :=
  ∀ j i z, |step A j i z| * g z ^ (4^(j+1) : ℕ) ≤ 2 * err j

lemma move (h : Rapid A g) (i : I) (z : Ω) (s : ℂ) (hs : ‖s‖ ≤ reach j (g z)) :
    ‖(step A j i z : ℂ) * s‖ ≤ δ j - δ (j+1) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
  rw [reach,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h j i z) (by linarith [large j])).trans (space j)

lemma propagate (f : Form x d c F) (hg : ∀ z, 1 ≤ g z) (h : Rapid A g)
    (q : near F A d (j+1) b) (a : ℕ) :
    near (part F (step A j) a) A d j (child b g j a) := by
  intro i hi z w v
  rw [part,child,mul_right_comm (b z)]
  apply coefficient (by linarith [reach_le j (hg z)] : 0 < reach j (g z))
  intro s hs
  rw [(f.line_poly ..).eval]
  apply q i (by omega)
  intro t
  rw [add_sub_right_comm]
  exact (norm_add_le ..).trans (by linarith only [v t,move h t z s hs])

lemma child_nonneg (hb : ∀ z, 0 ≤ b z) (hg : ∀ z, 1 ≤ g z) (j a : ℕ) (z : Ω) :
    0 ≤ child b g j a z := by
  have hr : 0 < reach j (g z) := by linarith [reach_le j (hg z)]
  exact mul_nonneg (hb z) (by positivity)

def allowance (j : ℕ) : ℝ := (1-u j)/32

lemma allowance_nonneg (j : ℕ) : 0 ≤ allowance j := by unfold allowance; linarith [small j]

lemma normalize {z : Ω} {m a : ℕ} {e : ℝ} (hg : 1 ≤ g z) (he : 0 ≤ e)
    (bound : e * g z ^ rest j m a ≤ child b g j a z * allowance j) :
    e * g z ^ m ≤ b z * ratio j ^ a * allowance j := by
  have gp : 0 < g z := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (rest_le j m a)) he).trans ?_
  rw [pow_add,mul_comm (g z ^ (a*4^(j+1))),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq ?_
  rw [child,mul_right_comm _ (allowance j),mul_assoc (b z),discount _ _ hg]

lemma accumulate {z : Ω} {m N : ℕ} {e : ℕ → ℝ} (hg : 1 ≤ g z) (hb : 0 ≤ b z)
    (nonneg : ∀ a, 0 ≤ e a)
    (h : ∀ a ∈ range N, e a * g z ^ rest j m a ≤ child b g j a z * allowance j) :
    (∑ a ∈ range N, e a) * g z ^ m ≤ b z * (1+4/R j) * allowance j := by
  rw [sum_mul]
  refine (sum_le_sum fun a ha => normalize hg (nonneg a) (h a ha)).trans ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (allowance_nonneg j)
  apply mul_le_mul_of_nonneg_left _ hb
  obtain ⟨lo,hi⟩ := ratio_mem j
  refine (geometric lo hi N).trans_eq ?_
  rw [ratio]
  ring

end PartialComposition.SmallError
