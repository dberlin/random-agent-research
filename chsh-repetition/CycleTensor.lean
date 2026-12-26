module
public import CycleVectors
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace CHSH
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

/-- Number of failed CHSH coordinates for questions `x,y` and answers `a,b`. -/
def losses {n : ℕ} (x y a b : Word n) : ℕ :=
  ∑ i, if (a i ^^ b i) = (x i && y i) then 0 else 1

private def joinBit {n : ℕ} (x : Word n) (s : Bool) : Word (n+1) :=
  Fin.cons (α := fun _ => Bool) s x

private lemma splitSum {n : ℕ} (f : Word (n+1) → ℝ) :
    ∑ x, f x = ∑ x : Word n, ∑ s, f (joinBit x s) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private def first {n : ℕ} (f : Word (n+1) → Word (n+1)) (x : Word n) (s : Bool) :=
  f (joinBit x s) 0

private def rest {n : ℕ} (f : Word (n+1) → Word (n+1)) (x : Word n) (s : Bool) : Word n :=
  fun i => f (joinBit x s) i.succ

private lemma splitPayoff {n : ℕ} (z : ℝ) (f g : Word (n+1) → Word (n+1))
    (x y : Word n) (s t : Bool) :
    z ^ losses (joinBit x s) (joinBit y t) (f (joinBit x s)) (g (joinBit y t)) =
      (if (first f x s ^^ first g y t) = (s && t) then 1 else z) *
      z ^ losses x y (rest f x s) (rest g y t) := by
  unfold losses
  rw [Fin.sum_univ_succ, pow_add]
  simp only [joinBit, Fin.cons_zero, Fin.cons_succ, first, rest, apply_ite (z ^ ·),
    pow_zero, pow_one]
  rfl

private lemma selectBit {X : Type} [Fintype X] (h R : X → Bool → ℝ)
    (hh : ∀ x s, 0 ≤ h x s) :
    ∃ S : X → Bool, (∑ x, ∑ s, h x s * R x s) ≤ ∑ x, (∑ s, h x s) * R x (S x) := by
  let S := fun x => decide (R x false ≤ R x true)
  refine ⟨S, Finset.sum_le_sum fun x _ => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hh x s)
  by_cases e : R x false ≤ R x true
  · cases s <;> simp [S, e]
  · cases s <;> simp [S, e, le_of_not_ge e]

/-- Select a single branch for the entire residual answer, first rowwise against
all weighted columns and then columnwise against the selected rows. -/
private lemma selectBoth {X : Type} [Fintype X] (h k : X → Bool → ℝ)
    (hh : ∀ x s, 0 ≤ h x s) (hk : ∀ y t, 0 ≤ k y t)
    (R : X → Bool → X → Bool → ℝ) :
    ∃ S T : X → Bool,
      (∑ x, ∑ s, ∑ y, ∑ t, h x s * (k y t * R x s y t)) ≤
      ∑ x, ∑ y, (∑ s, h x s) * ((∑ t, k y t) * R x (S x) y (T y)) := by
  obtain ⟨S, hS⟩ := selectBit h (fun x s => ∑ y, ∑ t, k y t * R x s y t) hh
  obtain ⟨T, hT⟩ := selectBit k (fun y t => ∑ x, (∑ s, h x s) * R x (S x) y t) hk
  refine ⟨S, T, ?_⟩
  simp only [Finset.mul_sum] at hS hT
  refine hS.trans (le_trans (le_of_eq ?_) (hT.trans (le_of_eq ?_)))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  · rw [Finset.sum_comm]
    simp only [mul_left_comm]

variable {μ z : ℝ} {P : Bool → (Bool → Bool) → Bool → Coord → ℝ}

private def branch {n : ℕ} (P : Bool → (Bool → Bool) → Bool → Coord → ℝ)
    (bob : Bool) (f : Word (n+1) → Word (n+1)) (h : Word (n+1) → ℝ)
    (c : Coord) (x : Word n) (s : Bool) := h (joinBit x s) * P bob (first f x) s c

private lemma energy (cert : QuestionCertificate μ z P) {n : ℕ}
    (bob : Bool) (f : Word (n+1) → Word (n+1)) (h : Word (n+1) → ℝ) :
    (∑ c, ∑ x, (∑ s, branch P bob f h c x s) ^ 2) = μ * ∑ x, h x ^ 2 := by
  rw [Finset.sum_comm, splitSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [branch, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  have move (c : Coord) (t : Bool) := mul_mul_mul_comm (h (joinBit x s))
    (P bob (first f x) s c) (h (joinBit x t)) (P bob (first f x) t c)
  simp_rw [move, ← Finset.mul_sum, cert.gram]
  simp [mul_comm]

private lemma expand (cert : QuestionCertificate μ z P) (hz : 0 ≤ z) {n : ℕ}
    (f g : Word (n+1) → Word (n+1)) (h k : Word (n+1) → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    (∑ x, ∑ y, h x * (k y * z ^ losses x y (f x) (g y))) ≤
    ∑ c, ∑ x, ∑ s, ∑ y, ∑ t, branch P false f h c x s *
      (branch P true g k c y t * z ^ losses x y (rest f x s) (rest g y t)) := by
  simp_rw [splitSum, Finset.sum_comm (γ := Coord) (α := Word n),
    Finset.sum_comm (γ := Coord) (α := Bool)]
  simp_rw [Finset.sum_comm (γ := Coord) (α := Word n),
    Finset.sum_comm (γ := Coord) (α := Bool)]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ => ?_
  rw [splitPayoff]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cert.cross (first f x) (first g y) s t)
      (pow_nonneg hz (losses x y (rest f x s) (rest g y t)))) (hk (joinBit y t)))
    (hh (joinBit x s))) ?_
  simp only [Finset.sum_mul, Finset.mul_sum, branch]
  exact Finset.sum_le_sum fun c _ => le_of_eq (by ring)

/-- Counting-measure quadratic form bound. Neither player's output at any
coordinate is required to be determined by a prefix of their questions. -/
theorem QuestionCertificate.tensor (cert : QuestionCertificate μ z P) (hz : 0 ≤ z)
    {n : ℕ} (f g : Word n → Word n) (h k : Word n → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    2 * (∑ x, ∑ y, h x * (k y * z ^ losses x y (f x) (g y))) ≤
      μ ^ n * ((∑ x, h x ^ 2) + ∑ y, k y ^ 2) := by
  induction n with
  | zero =>
    simp only [Fintype.sum_unique, losses, Finset.univ_eq_empty, Finset.sum_empty,
      pow_zero, one_mul, mul_one]
    have bound (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
      linarith [sq_nonneg (a - b)]
    exact bound _ _
  | succ n ih =>
    refine (mul_le_mul_of_nonneg_left (expand cert hz f g h k hh hk)
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ c, μ ^ n * ((∑ x, (∑ s, branch P false f h c x s) ^ 2) +
          ∑ y, (∑ t, branch P true g k c y t) ^ 2) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have ha : ∀ x s, 0 ≤ branch P false f h c x s :=
          fun x s => mul_nonneg (hh _) (cert.nonneg _ _ _ _)
        have hb : ∀ y t, 0 ≤ branch P true g k c y t :=
          fun y t => mul_nonneg (hk _) (cert.nonneg _ _ _ _)
        obtain ⟨S, T, hST⟩ := selectBoth _ _ ha hb
          (fun x s y t => z ^ losses x y (rest f x s) (rest g y t))
        exact (mul_le_mul_of_nonneg_left hST (by norm_num : (0 : ℝ) ≤ 2)).trans
          (ih (fun x => rest f x (S x)) (fun y => rest g y (T y))
            (fun x => ∑ s, branch P false f h c x s)
            (fun y => ∑ t, branch P true g k c y t)
            (fun x => Finset.sum_nonneg fun s _ => ha x s)
            (fun y => Finset.sum_nonneg fun t _ => hb y t))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, energy cert, energy cert, pow_succ]
        ring

/-- Uniform independent input words; both responses are unrestricted functions. -/
theorem QuestionCertificate.moment (cert : QuestionCertificate μ z P) (hz : 0 ≤ z)
    {n : ℕ} (f g : Word n → Word n) :
    (∑ x, ∑ y, z ^ losses x y (f x) (g y)) / 4 ^ n ≤ (μ / 2) ^ n := by
  have h := cert.tensor hz f g (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one)
  simp [Word] at h
  rw [div_le_iff₀ (by positivity), ← mul_pow, show μ / 2 * 4 = μ * 2 by ring, mul_pow]
  linarith

/-- The payoff matrix acting on a real test vector (counting measure). -/
def applyPayoff {n : ℕ} (z : ℝ) (f g : Word n → Word n) (k : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ y, k y * z ^ losses x y (f x) (g y)

/-- The common certificate bounds the squared norm even for signed inputs. -/
theorem QuestionCertificate.normSq (cert : QuestionCertificate μ z P) (hz : 0 ≤ z)
    (hm : 0 < μ) {n : ℕ} (f g : Word n → Word n) (k : Word n → ℝ) :
    ∑ x, applyPayoff z f g k x ^ 2 ≤ (μ ^ n) ^ 2 * ∑ y, k y ^ 2 := by
  let h := applyPayoff z f g (fun y => |k y|)
  have pos : ∀ x, 0 ≤ h x := fun x => Finset.sum_nonneg fun y _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg hz _)
  have cmp (x : Word n) : |applyPayoff z f g k x| ≤ h x := by
    unfold applyPayoff
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun y _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hz _)]
  have up := cert.tensor hz f g h (fun y => μ ^ n * |k y|) pos
    (fun y => mul_nonneg (pow_nonneg hm.le _) (abs_nonneg _))
  have row (x : Word n) : (∑ y, h x * (μ ^ n * |k y| * z ^ losses x y (f x) (g y))) =
      μ ^ n * h x ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum]
    change h x * (μ ^ n * h x) = _
    ring
  simp_rw [row, mul_pow, sq_abs, ← Finset.mul_sum] at up
  have hb := (mul_le_mul_iff_right₀ (pow_pos hm n)).mp
    (show μ ^ n * (2 * ∑ x, h x ^ 2) ≤ μ ^ n * ((∑ x, h x ^ 2) + (μ ^ n)^2 * ∑ y, k y ^ 2)
      by rw [mul_left_comm]; exact up)
  refine le_trans (b := ∑ x, h x ^ 2) (Finset.sum_le_sum fun x _ => ?_) (by linarith)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cmp x) 2

/-- Product of the unnormalized one-game Perron coordinates. -/
def perron {n : ℕ} (q : ℝ) (x : Word n) : ℝ := ∏ i, if x i then q else 1

def zeroAnswers {n : ℕ} (_ : Word n) : Word n := fun _ => false

private lemma perron_cons {n : ℕ} (q : ℝ) (x : Word n) (s : Bool) :
    perron q (joinBit x s) = (if s then q else 1) * perron q x := by
  simp [perron, Fin.prod_univ_succ, joinBit]

/-- The all-zero strategy has the predicted eigenvalue at every scale. -/
theorem zero_eigen {q : ℝ} (hq : 0 < q) {n : ℕ} (x : Word n) :
    applyPayoff (1 + q - 1 / q) zeroAnswers zeroAnswers (perron q) x =
      (1 + q) ^ n * perron q x := by
  induction n with
  | zero => simp [applyPayoff, losses, perron]
  | succ n ih =>
    obtain ⟨⟨s,x⟩, rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Bool)).surjective x
    let z := 1 + q - 1 / q
    change applyPayoff z zeroAnswers zeroAnswers (perron q) (joinBit x s) =
      (1 + q) ^ (n+1) * perron q (joinBit x s)
    have e (y : Word n) : (∑ t, perron q (joinBit y t) *
        z ^ losses (joinBit x s) (joinBit y t) (zeroAnswers (joinBit x s))
          (zeroAnswers (joinBit y t))) =
        ((1 + q) * (if s then q else 1)) *
          (perron q y * z ^ losses x y (zeroAnswers x) (zeroAnswers y)) := by
      simp only [Fintype.sum_bool, perron_cons, splitPayoff]
      have tail (u : Word n) (b : Bool) : rest zeroAnswers u b = zeroAnswers u := rfl
      cases s <;> simp [tail, first, zeroAnswers, z] <;> field_simp <;> ring
    rw [applyPayoff, splitSum]
    simp_rw [e, ← Finset.mul_sum]
    rw [perron_cons, pow_succ]
    unfold applyPayoff at ih
    unfold z
    rw [ih]
    ring

private theorem highTilt_parameters {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1) :
    0 < q ∧ 0 ≤ 1 + q - 1 / q ∧ 1 + q - 1 / q ≤ 1 := by
  have hq : 0 < q := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg q),
      mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (q ^ 2))]
  have h := mul_nonneg (sub_nonneg.mpr (show q ^ 2 ≤ 1 from pow_le_one₀ hq.le h₁))
    (sub_nonneg.mpr hstar)
  refine ⟨hq, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hq]
    linarith [pow_nonneg hq.le 7]
  · have : 1 ≤ 1 / q := (le_div_iff₀ hq).mpr (by simpa)
    linarith

/-- Exact unrestricted operator bound: the inequality holds for every
strategy and every real vector, and a nonzero vector attains it. -/
theorem highTilt_sharp {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1) (n : ℕ) :
    let z := 1 + q - 1 / q
    (∀ (f g : Word n → Word n) (k : Word n → ℝ),
      ∑ x, applyPayoff z f g k x ^ 2 ≤ ((1 + q) ^ n) ^ 2 * ∑ y, k y ^ 2) ∧
    ∃ (f g : Word n → Word n) (k : Word n → ℝ), k ≠ 0 ∧
      ∑ x, applyPayoff z f g k x ^ 2 = ((1 + q) ^ n) ^ 2 * ∑ y, k y ^ 2 := by
  obtain ⟨hq,hz,_⟩ := highTilt_parameters hstar h₁
  refine ⟨(highTilt_local hstar h₁).normSq hz (by positivity),
    zeroAnswers,zeroAnswers,perron q,?_,?_⟩
  · intro h
    have bad := congrFun h (fun _ => false)
    simp [perron] at bad
  · simp only [zero_eigen hq, mul_pow, Finset.mul_sum]

/-- Sharp high-tilt moment bound, including the cutoff and `q = 1`. -/
theorem highTilt_moment {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1)
    {n : ℕ} (f g : Word n → Word n) :
    (∑ x, ∑ y, (1 + q - 1 / q) ^ losses x y (f x) (g y)) / 4 ^ n ≤
      ((1 + q) / 2) ^ n := by
  exact (highTilt_local hstar h₁).moment (highTilt_parameters hstar h₁).2.1 f g

/-- Bound the actual threshold event without dropping the integer rounding. -/
theorem highTilt_threshold {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1)
    {n : ℕ} (f g : Word n → Word n) (r : ℕ) :
    (1 + q - 1 / q) ^ r * ((∑ x, ∑ y, if losses x y (f x) (g y) ≤ r then (1:ℝ) else 0) /
      4 ^ n) ≤ ((1 + q) / 2) ^ n := by
  obtain ⟨_,hz,hu⟩ := highTilt_parameters hstar h₁
  rw [← mul_div_assoc]
  refine le_trans ?_ (highTilt_moment hstar h₁ f g)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  · rename_i h
    rw [mul_one]
    exact pow_le_pow_of_le_one hz hu h
  · rw [mul_zero]; exact pow_nonneg hz _

end
end CHSH
