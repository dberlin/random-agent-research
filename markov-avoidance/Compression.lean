import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression by scores on actual candidates

`I` indexes prefix copies at one state, `Y` indexes continuations, and `f i y`
is the mask for cells touching the prefix. The selector sees only the numerical
matrix and the weights. Potentials and tests always use the true suffix law.
-/

namespace MarkovAvoidance
open Finset
noncomputable section

variable {I Y : Type*} [Fintype I] [Fintype Y]

def gram (q : Y → ℝ) (f : I → Y → ℝ) (i a : I) : ℝ :=
  ∑ y, q y * (f i y * f a y)

def score (K : I → I → ℝ) (w : I → ℝ) (c : I → ℕ) (k : ℕ) (a : I) : ℝ :=
  2 * (∑ i, (c i - (k : ℝ) * w i) * K i a) + K a a

def residual (w : I → ℝ) (f : I → Y → ℝ) (c : I → ℕ) (n : ℕ) (y : Y) : ℝ :=
  ∑ i, (c i - (n : ℝ) * w i) * f i y

def potential (q : Y → ℝ) (w : I → ℝ) (f : I → Y → ℝ) (c : I → ℕ) (n : ℕ) : ℝ :=
  ∑ y, q y * residual w f c n y ^ 2

variable {q : Y → ℝ} {w : I → ℝ} {f : I → Y → ℝ} {K : I → I → ℝ} {γ : ℝ}

/-- Entrywise accuracy suffices; the table need not be positive semidefinite. -/
theorem score_error (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i a, |K i a - gram q f i a| ≤ γ)
    {c : I → ℕ} {n : ℕ} (hc : ∑ i, c i = n) (a : I) :
    |score K w c (n + 1) a - score (gram q f) w c (n + 1) a| ≤
      (4 * ((n : ℝ) + 1) - 1) * γ := by
  have hc' : ∑ i, (c i : ℝ) = n := by exact_mod_cast hc
  let d := fun i => (c i : ℝ) - ((n : ℝ) + 1) * w i
  have h : |∑ i, d i * (K i a - gram q f i a)| ≤ ((n : ℝ) + (n + 1)) * γ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, ((c i : ℝ) + ((n : ℝ) + 1) * w i) * γ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have hi := hw i
        refine mul_le_mul ?_ (hK i a) (abs_nonneg _) (by positivity)
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)])
      _ = _ := by rw [← sum_mul, sum_add_distrib, hc', ← mul_sum, hw1, mul_one]
  unfold score
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib]
  simp only [← mul_sub, Nat.cast_add, Nat.cast_one]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp [d] at h
  linarith [hK a a]

section Cells
open scoped Classical
variable {C τ X : Type*} [Fintype C] [DecidableEq τ]

/-- Restrict a list of conjunctions to the suffix. A cell survives in this list
only if it touches the past and passes every past test. Its remaining time set
can be empty, in which case that residual cell always fires. -/
def active (times : C → Finset τ) (test : C → τ → X → Prop) (past : Finset τ)
    (x : τ → X) : Finset C :=
  univ.filter fun c => (times c ∩ past).Nonempty ∧ ∀ j ∈ times c ∩ past, test c j (x j)

def avoid (times : C → Finset τ) (test : C → τ → X → Prop) (cells : Finset C)
    (x : τ → X) : ℝ :=
  if ∃ c ∈ cells, ∀ j ∈ times c, test c j (x j) then 0 else 1

variable (times : C → Finset τ) (test : C → τ → X → Prop) (past : Finset τ)

theorem arity_drop {n : ℕ} (ht : ∀ c, (times c).card ≤ n + 1)
    (x : τ → X) {c : C} (hc : c ∈ active times test past x) :
    (times c \ past).card ≤ n := by
  obtain ⟨j, hj⟩ := (mem_filter.mp hc).2.1
  obtain ⟨htj, hpj⟩ := mem_inter.mp hj
  have hlt : times c \ past ⊂ times c := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (mem_sdiff.mp (h htj)).2 hpj
  exact Nat.le_of_lt_succ ((card_lt_card hlt).trans_le (ht c))

private theorem avoid_or {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : P ↔ Q ∨ R) :
    (if P then (0 : ℝ) else 1) = (if Q then 0 else 1) * (if R then 0 else 1) := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [h, hQ, hR]

/-- Untouched cells, including originally empty conjunctions, give the common
suffix multiplier. They never enter the table used to select the prefixes. -/
theorem future_factorization (x y : τ → X) :
    avoid times test univ (fun j => if j ∈ past then x j else y j) =
      avoid (fun c => times c \ past) test (active times test past x) y *
      avoid times test (univ.filter fun c => ¬(times c ∩ past).Nonempty) y := by
  have he :
      (∃ c ∈ (univ : Finset C), ∀ j ∈ times c, test c j (if j ∈ past then x j else y j)) ↔
      (∃ c ∈ active times test past x, ∀ j ∈ times c \ past, test c j (y j)) ∨
      (∃ c ∈ univ.filter (fun c => ¬(times c ∩ past).Nonempty), ∀ j ∈ times c, test c j (y j)) := by
    constructor
    · rintro ⟨c, hc, h⟩
      by_cases ht : (times c ∩ past).Nonempty
      · left
        refine ⟨c, mem_filter.mpr ⟨hc, ht, ?_⟩, ?_⟩
        · intro j hj
          obtain ⟨hj', hp⟩ := mem_inter.mp hj
          simpa [hp] using h j hj'
        · intro j hj
          obtain ⟨hj', hp⟩ := mem_sdiff.mp hj
          simpa [hp] using h j hj'
      · right
        refine ⟨c, mem_filter.mpr ⟨hc, ht⟩, fun j hj => ?_⟩
        have hp : j ∉ past := fun hj' => ht ⟨j, mem_inter.mpr ⟨hj, hj'⟩⟩
        simpa [hp] using h j hj
    · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
      · refine ⟨c, mem_univ _, fun j hj => ?_⟩
        split
        next hp => exact (mem_filter.mp hc).2.2 j (mem_inter.mpr ⟨hj, hp⟩)
        next hp => exact h j (mem_sdiff.mpr ⟨hj, hp⟩)
      · refine ⟨c, mem_univ _, fun j hj => ?_⟩
        have hp : j ∉ past := fun hj' => (mem_filter.mp hc).2 ⟨j, mem_inter.mpr ⟨hj, hj'⟩⟩
        simpa [hp] using h j hj
  exact avoid_or he

omit [Fintype I] [Fintype C] [DecidableEq τ] in
/-- A single suffix avoidance calculation on the union of residual lists
computes a Gram entry. No product construction on cells is needed. -/
theorem gram_union (q : Y → ℝ) (cells : I → Finset C) (suffix : Y → τ → X) (i a : I) :
    gram q (fun b y => avoid times test (cells b) (suffix y)) i a =
      ∑ y, q y * avoid times test (cells i ∪ cells a) (suffix y) := by
  apply sum_congr rfl
  intro y _
  unfold avoid
  have he : (∃ c ∈ cells i ∪ cells a, ∀ j ∈ times c, test c j (suffix y j)) ↔
      (∃ c ∈ cells i, ∀ j ∈ times c, test c j (suffix y j)) ∨
      (∃ c ∈ cells a, ∀ j ∈ times c, test c j (suffix y j)) := by
    simp only [mem_union]
    grind
  exact congrArg (q y * ·) (avoid_or he).symm

end Cells

variable [LinearOrder I] [Nonempty I]

/-- Use the least index among minimizers. -/
def pick (J : I → ℝ) : I :=
  (univ.filter fun i => ∀ j, J i ≤ J j).min' (by
    obtain ⟨a, _, ha⟩ := exists_min_image univ J univ_nonempty
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, fun j => ha j (mem_univ _)⟩⟩)

theorem pick_le (J : I → ℝ) (b : I) : J (pick J) ≤ J b := by
  have h : pick J ∈ univ.filter (fun i => ∀ j, J i ≤ J j) := min'_mem _ _
  exact (mem_filter.mp h).2 b

def bump (c : I → ℕ) (a i : I) : ℕ := c i + if i = a then 1 else 0

def counts (K : I → I → ℝ) (w : I → ℝ) : ℕ → I → ℕ
  | 0 => fun _ => 0
  | n + 1 =>
    let c := counts K w n
    bump c (pick (score K w c (n + 1)))

theorem counts_total (K : I → I → ℝ) (w : I → ℝ) (n : ℕ) : ∑ i, counts K w n i = n := by
  induction n with
  | zero => simp [counts]
  | succ n ih => simp [counts, bump, sum_add_distrib, ih]

variable (q w f) in
omit [Nonempty I] in
/-- The candidate-independent part uses the old counts but the new target. -/
theorem potential_bump (c : I → ℕ) (k : ℕ) (a : I) :
    potential q w f (bump c a) k = potential q w f c k + score (gram q f) w c k a := by
  have hr (y : Y) : residual w f (bump c a) k y = residual w f c k y + f a y := by
    simp only [residual, bump, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_sub_right_comm (c _ : ℝ), add_mul, sum_add_distrib]
    simp [ite_mul]
  have hs : ∑ i, ((c i : ℝ) - k * w i) * gram q f i a =
      ∑ y, q y * residual w f c k y * f a y := by
    simp only [gram, residual, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  unfold potential score
  rw [hs]
  simp only [hr, gram, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

variable (q w f) in
omit [Nonempty I] in
private theorem bump_average (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hf : ∀ i y, |f i y| ≤ 1)
    (c : I → ℕ) (n : ℕ) :
    ∑ a, w a * potential q w f (bump c a) (n + 1) ≤ potential q w f c n + 1 := by
  have point (y : Y) : ∑ a, w a * residual w f (bump c a) (n + 1) y ^ 2 ≤
      residual w f c n y ^ 2 + 1 := by
    let u := ∑ i, w i * f i y
    let r := residual w f c n y
    have hr (a : I) : residual w f (bump c a) (n + 1) y = r - u + f a y := by
      simp only [r, u, residual, bump, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, add_mul, one_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      simp [ite_mul]
      ring
    calc
      _ ≤ ∑ a, (w a * ((r - u)^2 + 1) + (2 * (r - u)) * (w a * f a y)) := by
        apply sum_le_sum
        intro a _
        rw [hr]
        have hsq : f a y ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [hf a y, abs_nonneg (f a y)]
        linarith [mul_le_mul_of_nonneg_left hsq (hw a)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, hw1]
        change 1 * ((r - u)^2 + 1) + 2 * (r - u) * u ≤ r ^ 2 + 1
        nlinarith [sq_nonneg u]
  unfold potential
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y, q y * ∑ a, w a * residual w f (bump c a) (n + 1) y ^ 2 := by
      simp only [mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => by ring
    _ ≤ ∑ y, q y * (residual w f c n y ^ 2 + 1) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (point y) (hq y)
    _ = _ := by simp only [mul_add, mul_one, sum_add_distrib, hq1]

/-- The actual sequence selected from the approximate scores satisfies the true
potential bound. With exact entries one takes `γ = 0`. -/
theorem greedy_potential (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hf : ∀ i y, |f i y| ≤ 1)
    (hγ : 0 ≤ γ) (hK : ∀ i a, |K i a - gram q f i a| ≤ γ) (m : ℕ) :
    potential q w f (counts K w m) m ≤ (m : ℝ) + 4 * m * (m + 1) * γ := by
  induction m with
  | zero => simp [potential, residual, counts]
  | succ n ih =>
    let c := counts K w n
    let a := pick (score K w c (n + 1))
    let e := 8 * ((n : ℝ) + 1) * γ
    have hd (b : I) : potential q w f (bump c a) (n + 1) - e ≤
        potential q w f (bump c b) (n + 1) := by
      rw [potential_bump, potential_bump]
      have h := score_error hw hw1 hK (counts_total K w n)
      have ha := (abs_le.mp (h a)).1
      have hb := (abs_le.mp (h b)).2
      have hmin : score K w c (n + 1) a ≤ score K w c (n + 1) b := pick_le _ b
      unfold e
      unfold c at *
      linarith
    have hmean := (sum_le_sum (s := univ) fun b _ =>
      mul_le_mul_of_nonneg_left (hd b) (hw b)).trans (bump_average q w f hw hw1 hq hq1 hf c n)
    rw [← sum_mul, hw1, one_mul] at hmean
    change potential q w f (bump c a) (n + 1) ≤ _
    push_cast
    unfold e at hmean
    change potential q w f c n ≤ _ at ih
    linarith

/-- The difference of the uniform selected mean and the incoming weighted mean,
tested against a *common* future function. -/
def discrepancy (q : Y → ℝ) (w : I → ℝ) (f : I → Y → ℝ) (K : I → I → ℝ)
    (m : ℕ) (g : Y → ℝ) : ℝ :=
  ∑ y, q y * ((∑ i, ((counts K w m i : ℝ) / m) * f i y) -
    ∑ i, w i * f i y) * g y

theorem future_test (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hf : ∀ i y, |f i y| ≤ 1)
    (hγ : 0 ≤ γ) (hK : ∀ i a, |K i a - gram q f i a| ≤ γ)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) (hbudget : 1 / (m : ℝ) + 8 * γ ≤ d ^ 2)
    (g : Y → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    |discrepancy q w f K m g| ≤ d := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let r := residual w f (counts K w m) m
  have hp : ∑ y, q y * r y ^ 2 ≤ ((m : ℝ) * d) ^ 2 := by
    refine (greedy_potential hw hw1 hq hq1 hf hγ hK m).trans ?_
    have h := mul_le_mul_of_nonneg_left hbudget (sq_nonneg (m : ℝ))
    rw [mul_add, show (m : ℝ)^2 * (1 / m) = m by field_simp] at h
    linarith [mul_nonneg (mul_nonneg hm'.le (sub_nonneg.mpr hm1)) hγ]
  have he : (m : ℝ) * discrepancy q w f K m g = ∑ y, q y * r y * g y := by
    unfold discrepancy
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← mul_assoc, mul_left_comm (m : ℝ), mul_sub, mul_sum, mul_sum]
    have hr : r y = ∑ i, ((m : ℝ) * ((counts K w m i : ℝ) / m * f i y) -
        (m : ℝ) * (w i * f i y)) := by
      apply sum_congr rfl
      intro i _
      field_simp
    rw [hr, sum_sub_distrib]
  let t := (m : ℝ) * d
  have ht : 0 < t := mul_pos hm' hd
  apply le_of_mul_le_mul_left _ hm'
  rw [← abs_of_pos hm', ← abs_mul, abs_of_pos hm', he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ y, (q y * r y ^ 2 + q y * t ^ 2) := by
      apply sum_le_sum
      intro y _
      rw [abs_mul, abs_mul, abs_of_nonneg (hq y)]
      have h1 : 2 * t * (q y * |r y| * |g y|) ≤ 2 * t * (q y * |r y|) := by
        have := hq y
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hg y))
          (by positivity)
      refine h1.trans ?_
      have h2 := mul_nonneg (hq y) (sq_nonneg (|r y| - t))
      rw [sub_sq, sq_abs] at h2
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hq1]
      change _ ≤ 2 * t * t
      change _ ≤ t ^ 2 at hp
      linarith

variable {S Z : Type*} [Fintype S] [Fintype Z]

/-- A reachable state has one incoming weight for every predecessor and copy.
The second equality keeps arbitrary path-dependent payoffs, not just marginals. -/
theorem preselection {π P : S → ℝ} {p : ℝ} (hp : 0 < p)
    (hπ : ∑ r, π r * P r = p) {m : ℕ} (hm : 0 < m) (F : S → Fin m → ℝ) :
    (∑ r, ∑ _j : Fin m, π r * P r / ((m : ℝ) * p)) = 1 ∧
    p * (∑ r, ∑ j, π r * P r / ((m : ℝ) * p) * F r j) =
      ∑ r, ∑ j, π r * P r / (m : ℝ) * F r j := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul, hπ]
    field_simp
  · simp only [mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by field_simp

/-- A positive final sum yields a clean, positive-support record even when
zero-marginal states are included in the output table. -/
theorem positive_witness {m : ℕ} (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (clean : S → Fin m → Bool)
    (h : 0 < ∑ s, ∑ j, if clean s j then π s / (m : ℝ) else 0) :
    ∃ s j, 0 < π s ∧ clean s j = true := by
  by_contra hnone
  apply (not_le.mpr h)
  apply sum_nonpos
  intro s _
  apply sum_nonpos
  intro j _
  split
  next hc =>
    have hz : π s = 0 := le_antisymm (not_lt.mp fun hp => hnone ⟨s, j, hp, hc⟩) (hπ s)
    simp [hz]
  next => exact le_rfl

/-- The approximate-Gram parameters, expressed with a lower bound on the
integer list length so that rounding upward is harmless. -/
theorem compression_budget {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {m : ℕ}
    (hm : 2 * (T / ε) ^ 2 ≤ (m : ℝ)) :
    1 / (m : ℝ) + 8 * (ε ^ 2 / (16 * T ^ 2)) ≤ (ε / T) ^ 2 := by
  have hpos : 0 < 2 * (T / ε) ^ 2 := by positivity
  refine (add_le_add_left (one_div_le_one_div_of_le hpos hm) _).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- Data at a reachable state. The numerical table is fixed before the choice of test. -/
structure Table (I Y : Type*) [Fintype I] [Fintype Y] (γ : ℝ) where
  q : Y → ℝ
  w : I → ℝ
  f : I → Y → ℝ
  K : I → I → ℝ
  hw : ∀ i, 0 ≤ w i
  hw1 : ∑ i, w i = 1
  hq : ∀ y, 0 ≤ q y
  hq1 : ∑ y, q y = 1
  hf : ∀ i y, |f i y| ≤ 1
  hK : ∀ i a, |K i a - gram q f i a| ≤ γ

/-- Given the hybrid factorization at each step, the *same* tables work for the
sign test of the final sublaw discrepancy. There is no width or factor-two loss. -/
theorem hybrid_l1 (hγ : 0 ≤ γ) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d)
    (hbudget : 1 / (m : ℝ) + 8 * γ ≤ d ^ 2)
    (t : ℕ) (μ : ℕ → Z → ℝ) (π : ℕ → S → ℝ) (A : ℕ → S → Table I Y γ)
    (hπ : ∀ j < t, ∀ s, 0 ≤ π j s) (hπ1 : ∀ j < t, ∑ s, π j s = 1)
    (hstep : ∀ j < t, ∀ b : Z → ℝ, (∀ z, |b z| ≤ 1) →
      ∃ g : S → Y → ℝ, (∀ s y, |g s y| ≤ 1) ∧
        (∑ z, b z * (μ (j + 1) z - μ j z)) =
          ∑ s, π j s * discrepancy (A j s).q (A j s).w (A j s).f (A j s).K m (g s)) :
    ∑ z, |μ t z - μ 0 z| ≤ t * d := by
  let b : Z → ℝ := fun z => if μ 0 z ≤ μ t z then 1 else -1
  have hb (z : Z) : |b z| ≤ 1 := by unfold b; split <;> simp
  let F := fun j => ∑ z, b z * μ j z
  have h (j : ℕ) (hj : j < t) : F (j + 1) - F j ≤ d := by
    obtain ⟨g, hg, he⟩ := hstep j hj b hb
    unfold F
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    rw [he]
    calc
      _ ≤ ∑ s, π j s * d := by
        apply sum_le_sum
        intro s _
        let a := A j s
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (future_test a.hw a.hw1
          a.hq a.hq1 a.hf hγ a.hK hm hd hbudget (g s) (hg s))) (hπ j hj s)
      _ = d := by rw [← sum_mul, hπ1 j hj, one_mul]
  have he : ∑ z, |μ t z - μ 0 z| = F t - F 0 := by
    unfold F
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    unfold b
    split
    next hz => rw [abs_of_nonneg (sub_nonneg.mpr hz)]; ring
    next hz => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))]; ring
  rw [he, ← sum_range_sub F t]
  simpa using sum_le_sum (s := range t) fun j hj => h j (mem_range.mp hj)

end
end MarkovAvoidance
