module
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A finite obstruction to polynomial approximation on a grid. `SquareGrid`
proves the required `Smooth` estimate using centered finite differences. -/
namespace MissingWord
open Polynomial
noncomputable section

def residual (f : ℝ → ℝ) (x : ℝ) := f x + (x - 1) * f 0 - x * f 1

def Smooth (S : Finset ℝ) (d : ℕ) (L lipBound : ℝ) : Prop :=
  ∀ q : ℝ[X], q.natDegree ≤ d → (∀ x ∈ S, |q.eval x| ≤ 3 * L) →
    ∀ x ∈ S, ∀ y ∈ S, |q.eval x - q.eval y| ≤ lipBound * |x - y|

structure Bands (S : Finset ℝ) (f : ℝ → ℝ) (ε L τ k m r : ℝ) : Prop where
  nonneg : 0 ≤ L
  grid : ∀ x ∈ S, 3 ≤ x
  left : k ∈ S
  middle : m ∈ S
  right : r ∈ S
  order : k ≤ m
  spacing : k + r = 2 * m
  base : |residual f 2| + 4 * ε ≤ 2 * L
  growth : ∀ x ∈ S, |residual f x| + 2 * x * ε ≤ x * (x - 1) * (L * (x - 1))
  high : 4 * τ * (k * (k - 1)) ≤ residual f k - 2 * k * ε
  low : ∀ x, x = m ∨ x = r → |residual f x| + 2 * x * ε ≤ x * (x - 1) * τ

private theorem newton (p : ℝ[X]) :
    ∃ (c : ℝ) (q : ℝ[X]), q.natDegree ≤ p.natDegree ∧
      ∀ x, residual (fun y => p.eval y) x = x * (x - 1) * (c + (x - 2) * q.eval x) := by
  let step (a : ℝ) (u : ℝ[X]) := u /ₘ (X - C a)
  have dec (a : ℝ) (u : ℝ[X]) (x : ℝ) :
      u.eval x = u.eval a + (x - a) * (step a u).eval x := by
    have h := congrArg (fun v : ℝ[X] => v.eval x) (modByMonic_add_div u (X - C a))
    simpa only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub,
      eval_X, step] using h.symm
  have deg (a : ℝ) (u : ℝ[X]) : (step a u).natDegree ≤ u.natDegree := by
    unfold step
    rw [natDegree_divByMonic _ (monic_X_sub_C a)]
    exact Nat.sub_le _ _
  let v := step 0 p
  let w := step 1 v
  refine ⟨w.eval 2, step 2 w, (deg 2 w).trans ((deg 1 v).trans (deg 0 p)), ?_⟩
  intro x
  have hx : p.eval x = p.eval 0 + (x - 0) * v.eval x := dec 0 p x
  have h1 : p.eval 1 = p.eval 0 + (1 - 0) * v.eval 1 := dec 0 p 1
  have hv : v.eval x = v.eval 1 + (x - 1) * w.eval x := dec 1 v x
  simp only [residual]
  rw [hx, h1, hv, dec 2 w x]
  ring

private theorem perturb {f g : ℝ → ℝ} {ε x : ℝ} (hx : 1 ≤ x)
    (h0 : |g 0 - f 0| ≤ ε) (h1 : |g 1 - f 1| ≤ ε) (h : |g x - f x| ≤ ε) :
    |residual g x - residual f x| ≤ 2 * x * ε := by
  rw [show residual g x - residual f x = (g x - f x) + (x - 1) * (g 0 - f 0) -
    x * (g 1 - f 1) by unfold residual; ring]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (show 0 ≤ x by linarith)]
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ x by linarith)]

/-- A large residual at k and small residuals at two distant anchors force
variation of the third divided difference. -/
theorem grid_gap {S : Finset ℝ} {f : ℝ → ℝ} {ε L τ k m r lipBound : ℝ} {d : ℕ}
    (b : Bands S f ε L τ k m r) (smooth : Smooth S d L lipBound)
    (p : ℝ[X]) (degree : p.natDegree ≤ d)
    (approx : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x ∈ S → |p.eval x - f x| ≤ ε) :
    τ ≤ (k - 2) * (lipBound * (m - k)) + (r - 2) * (lipBound * (r - m)) := by
  obtain ⟨c,q,dq,eq⟩ := newton p
  let R (x : ℝ) := c + (x - 2) * q.eval x
  have hk := b.grid k b.left
  have hr := b.grid r b.right
  have err (x : ℝ) (hx : x = 2 ∨ x ∈ S) :
      |x * (x - 1) * R x - residual f x| ≤ 2 * x * ε := by
    have hx1 : 1 ≤ x := by
      rcases hx with h | h
      · linarith
      · linarith [b.grid x h]
    rw [show x * (x - 1) * R x = residual (fun y => p.eval y) x from (eq x).symm]
    exact perturb (g := fun y => p.eval y) hx1 (approx 0 (.inl rfl))
      (approx 1 (.inr (.inl rfl))) (approx x (.inr (.inr hx)))
  have bound (x : ℝ) (h : x = 2 ∨ x ∈ S) :
      x * (x - 1) * |R x| ≤ |residual f x| + 2 * x * ε := by
    have hx : 2 ≤ x := h.elim (fun e => le_of_eq e.symm) (fun e => by linarith [b.grid x e])
    have e := (abs_sub_abs_le_abs_sub (x * (x - 1) * R x) (residual f x)).trans (err x h)
    rw [abs_mul (x * (x - 1)), abs_of_nonneg (show 0 ≤ x * (x - 1) by nlinarith)] at e
    linarith
  have cc : |c| ≤ L := by
    have h := bound 2 (.inl rfl)
    simp only [R, sub_self, zero_mul, add_zero] at h
    linarith [b.base]
  have small (x : ℝ) (h : x ∈ S) : |q.eval x| ≤ 3 * L := by
    have hx := b.grid x h
    have hR : |R x| ≤ L * (x - 1) := by
      apply le_of_mul_le_mul_left _ (show 0 < x * (x - 1) by nlinarith)
      exact (bound x (.inr h)).trans (b.growth x h)
    have diff := (abs_sub (R x) c).trans (add_le_add hR cc)
    rw [show R x - c = (x - 2) * q.eval x by unfold R; ring, abs_mul,
      abs_of_nonneg (show 0 ≤ x - 2 by linarith)] at diff
    apply le_of_mul_le_mul_left _ (show 0 < x - 2 by linarith)
    nlinarith [b.nonneg]
  have hi : 4 * τ ≤ R k := by
    apply le_of_mul_le_mul_left _ (show 0 < k * (k - 1) by nlinarith)
    linarith [b.high, (abs_le.mp (err k (.inr b.left))).1]
  have lo (x : ℝ) (h : x = m ∨ x = r) (hs : x ∈ S) : |R x| ≤ τ := by
    apply le_of_mul_le_mul_left _ (show 0 < x * (x - 1) by nlinarith [b.grid x hs])
    exact (bound x (.inr hs)).trans (b.low x h)
  have lip := smooth q (dq.trans degree) small
  have a := lip k b.left m b.middle
  have z := lip r b.right m b.middle
  rw [abs_sub_comm k m, abs_of_nonneg (sub_nonneg.mpr b.order)] at a
  rw [abs_of_nonneg (show 0 ≤ r - m by linarith [b.spacing, b.order])] at z
  have am := (abs_le.mp (lo m (.inl rfl) b.middle)).2
  have ar := (abs_le.mp (lo r (.inr rfl) b.right)).1
  unfold R at hi am ar
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp a).2 (show 0 ≤ k - 2 by linarith),
    mul_le_mul_of_nonneg_left (abs_le.mp z).2 (show 0 ≤ r - 2 by linarith),
    congrArg (fun x => x * q.eval m) b.spacing]

#print axioms grid_gap
end
end MissingWord
