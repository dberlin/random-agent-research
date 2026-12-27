module

public import JumpCharge

@[expose] public section
noncomputable section
namespace SpectralTransport

variable {α B d : ℝ} {J : ℝ → ℝ} {U : ℝ → ℝ → ℝ}

/-- Below one quarter, it suffices to descend from the next larger live rate.
The distance travelled is at least `α * x` at every step from a positive `x`. -/
theorem rate_induction (ha : 0 < α) (hs : α ≤ 1/4) (P : ℝ → Prop)
    (base : ∀ a, 1/4 ≤ a → a ≤ 1 → P a)
    (step : ∀ h, 0 < h → h ≤ 1/2 → P h → P ((1-α)*h))
    (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) : P x := by
  have p : 0 < α*x := mul_pos ha hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (α*x))
  suffices ∀ m : ℕ, ∀ a : ℝ, x ≤ a → a ≤ 1 → 1 ≤ a + m*(α*x) → P a by
    exact this n x le_rfl hu (by linarith [(div_lt_iff₀ p).mp hn])
  intro m
  induction m with
  | zero =>
    intro a _ u l
    simp only [Nat.cast_zero, zero_mul, add_zero] at l
    exact base a (by linarith) u
  | succ m ih =>
    intro a xa u l
    by_cases b : 1/4 ≤ a
    · exact base a b u
    have q : 0 < 1-α := by linarith
    let h := a / (1-α)
    have e : (1-α)*h = a := mul_div_cancel₀ _ q.ne'
    have v : 0 < h := div_pos (hx.trans_le xa) q
    have w : h ≤ 1/2 := (div_le_iff₀ q).mpr (by linarith)
    have xh : x ≤ h := by linarith [mul_pos ha v]
    have rise : α*x ≤ α*h := mul_le_mul_of_nonneg_left xh ha.le
    have next : P h := ih h xh (by linarith) (by rw [Nat.cast_succ] at l; linarith)
    exact e ▸ step h v w next

/-- The unit cap, small-parameter comparison, and the two one-increment
bounds. The additive noise allowance is expressed in units of `B` so the
same certificate applies regardless of the bound used to pay for noise. -/
structure Estimates (α B d : ℝ) (J : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < α
  small : α ≤ 1/4
  budget : 2 ≤ B
  degree : 1 ≤ d
  firstZero : J 0 = 0
  capZero : ∀ v, 0 ≤ v → U 0 v = 0
  first : ∀ a, 0 ≤ a → a ≤ 1 → J a ≤ 1
  cap : ∀ a v, 0 ≤ a → a ≤ 1 → 0 ≤ v → U a v ≤ 1
  linear : ∀ a v, 0 ≤ a → a ≤ 1 → 0 ≤ v → d*v ≤ 1 → U a v ≤ 2*(d*v)*J a
  thin : ∀ h, 0 < h → h ≤ 1/2 →
    J ((1-α)*h) ≤ (1-α)*J h + α/4*(B*Real.sqrt h)
  transport : ∀ h v, 0 < h → h ≤ 1/2 → 0 ≤ v →
    U ((1-α)*h) v ≤ U h ((1-α)*v) + α/4*(B*Real.sqrt h)

variable (e : Estimates α B d J U)
include e

theorem first_bound (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) : J a ≤ B * Real.sqrt a := by
  have b : 0 ≤ B := by linarith [e.budget]
  rcases ha.eq_or_lt with h | h
  · simp [← h, e.firstZero]
  refine rate_induction e.positive e.small (fun x => J x ≤ B * Real.sqrt x) ?_ ?_ a h hu
  · intro x hx ux
    have s : 1/2 ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
    exact (e.first x (by linarith) ux).trans (by nlinarith [e.budget])
  · intro x hx ux ih
    have q : 0 < 1-α := by linarith [e.small]
    have r := Real.sq_sqrt q.le
    have lo : 1-α ≤ Real.sqrt (1-α) := by nlinarith [Real.sqrt_nonneg (1-α), e.positive]
    have better : 1-2*α/3 ≤ Real.sqrt (1-α) := by
      nlinarith [e.positive, e.small, mul_le_mul_of_nonneg_left e.small e.positive.le]
    have up := mul_le_mul_of_nonneg_left ih q.le
    have c := mul_le_mul_of_nonneg_right better (mul_nonneg b (Real.sqrt_nonneg x))
    have pos := mul_nonneg e.positive.le (mul_nonneg b (Real.sqrt_nonneg x))
    rw [Real.sqrt_mul q.le]
    linarith [e.thin x hx ux]

private theorem small_v {a v : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 ≤ v) (w : d*v ≤ 1) :
    U a v ≤ 2 * (B * Real.sqrt (a*(d*v))) := by
  have p : 0 ≤ d*v := mul_nonneg (by linarith [e.degree]) hv
  have g : d*v ≤ Real.sqrt (d*v) := by
    nlinarith [Real.sq_sqrt p, Real.sqrt_nonneg (d*v)]
  have t := mul_le_mul_of_nonneg_left (first_bound e a ha hu) (show 0 ≤ 2*(d*v) by linarith)
  have u := mul_le_mul_of_nonneg_left g
    (mul_nonneg (show 0 ≤ B by linarith [e.budget]) (Real.sqrt_nonneg a))
  rw [Real.sqrt_mul ha]
  linarith [e.linear a v ha hu hv w]

/-- Backwards induction transports the invariant `a*d*v`. Only above the
small-parameter region do we need to reserve `B * √a` for the remaining steps. -/
theorem capped_bound (a v : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 ≤ v) :
    U a v ≤ 5 * (B * Real.sqrt (a*(d*v))) := by
  have b : 0 ≤ B := by linarith [e.budget]
  have z : 0 ≤ B*Real.sqrt (a*(d*v)) := mul_nonneg b (Real.sqrt_nonneg _)
  by_cases w : d*v ≤ 1
  · linarith [small_v e ha hu hv w]
  rcases ha.eq_or_lt with h | h
  · rw [← h, e.capZero v hv]; simp
  let P := fun x : ℝ => ∀ y : ℝ, 0 ≤ y → 1 < d*y →
    U x y + B*Real.sqrt x ≤ 5 * (B * Real.sqrt (x*(d*y)))
  suffices P a by linarith [this v hv (by linarith), mul_nonneg b (Real.sqrt_nonneg a)]
  refine rate_induction e.positive e.small P ?_ ?_ a h hu
  · intro x hx ux y hy dy
    have s : 1/2 ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
    have l : 1 ≤ B*Real.sqrt x := by nlinarith [e.budget]
    have r : x ≤ x*(d*y) := by nlinarith
    have t := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt r) b
    linarith [e.cap x y (by linarith) ux hy]
  · intro x hx ux ih y hy dy
    have q : 0 < 1-α := by linarith [e.small]
    have vy := mul_nonneg q.le hy
    have lx : x ≤ 1 := by linarith
    have p : 1/2 ≤ d*((1-α)*y) := by
      have t := mul_le_mul_of_nonneg_left dy.le q.le
      linarith [e.small]
    have sub : U x ((1-α)*y) + B*Real.sqrt x ≤ 5*(B*Real.sqrt (x*(d*((1-α)*y)))) := by
      by_cases w' : d*((1-α)*y) ≤ 1
      · have a' := small_v e hx.le lx vy w'
        have j : x ≤ 4*(x*(d*((1-α)*y))) := by nlinarith
        have k : Real.sqrt x ≤ 2*Real.sqrt (x*(d*((1-α)*y))) := by
          have l : 0 ≤ x*(d*((1-α)*y)) := mul_nonneg hx.le (by linarith)
          nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt l, Real.sqrt_nonneg (x*(d*((1-α)*y)))]
        linarith [mul_le_mul_of_nonneg_left k b, mul_nonneg b (Real.sqrt_nonneg (x*(d*((1-α)*y))))]
      · exact ih _ vy (by linarith)
    have r : Real.sqrt (1-α) ≤ 1-α/2 := by
      nlinarith [Real.sq_sqrt q.le, sq_nonneg (Real.sqrt (1-α)-1)]
    have t := mul_le_mul_of_nonneg_right r (mul_nonneg b (Real.sqrt_nonneg x))
    have nonneg := mul_nonneg e.positive.le (mul_nonneg b (Real.sqrt_nonneg x))
    rw [show (1-α)*x*(d*y) = x*(d*((1-α)*y)) by ring, Real.sqrt_mul q.le]
    linarith [e.transport x y hx ux hy]

end SpectralTransport
