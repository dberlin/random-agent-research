import Mathlib

/-!
# Sketches, correlations and wired thresholds

All expectations are uniform. The first shift may be restricted to any subgroup,
parametrized by a homomorphism; subsequent shifts are unrestricted. The decoder
expands only the residue coordinate, never the alphabet of sketch values.
-/

namespace WiredThresholds

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

private lemma norm_mean_le {X : Type*} [Fintype X] (f : X → ℂ) :
    ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  exact RCLike.norm_expect_le (K := ℂ)

private lemma mean_sq_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x) ^ 2 := by
  simpa only [mul_one, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))

section Shifts

variable {G D : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup D] [Fintype D]

/-- Multiplicative difference, with the shifted copy conjugated. -/
def diff (f : G → ℂ) (h x : G) : ℂ := f x * conj (f (x + h))

/-- Averaging a coset mean over all base points gives the original mean. -/
lemma mean_translate (φ : D →+ G) (f : G → ℂ) :
    (𝔼 x, 𝔼 h, f (x + φ h)) = 𝔼 x, f x := by
  rw [expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := D) (𝔼 x, f x))
  exact expect_congr rfl fun h _ => Fintype.expect_equiv (Equiv.addRight (φ h)) _ f fun _ => rfl

/-- Exact common-coset energy identity. The two samples can be replaced
by a uniform base point and an independent uniform displacement. -/
theorem coset_energy (φ : D →+ G) (f : G → ℂ) :
    (𝔼 x, ‖𝔼 h, f (x + φ h)‖ ^ 2) = (𝔼 h, 𝔼 x, diff f (φ h) x).re := by
  have hconj (g : D → ℂ) : conj (𝔼 i, g i) = 𝔼 i, conj (g i) := by
    simp [Fintype.expect_eq_sum_div_card]
  have hpair (x : G) : ‖𝔼 h, f (x + φ h)‖ ^ 2 =
      (𝔼 h, 𝔼 k, diff f (φ k) (x + φ h)).re := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      hconj, Fintype.expect_mul_expect]
    congr 1
    refine expect_congr rfl fun h _ => ?_
    symm
    apply Fintype.expect_equiv (Equiv.addLeft h)
    intro k
    simp only [diff, Equiv.coe_addLeft, map_add, add_assoc]
  simp_rw [hpair]
  rw [← Complex.re_expect, mean_translate φ (fun x => 𝔼 k, diff f (φ k) x), expect_comm]

/-- A weight constant on cosets is removed *before* taking differences.
There is no factor for the number of values of the weight. -/
theorem sketch_square (φ : D →+ G) (w f : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hinv : ∀ x h, w (x + φ h) = w x) :
    ‖𝔼 x, w x * f x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, diff f (φ h) x‖ := by
  have hmean : (𝔼 x, w x * f x) = 𝔼 x, w x * 𝔼 h, f (x + φ h) := by
    rw [← mean_translate φ (fun x => w x * f x)]
    simp_rw [hinv, mul_expect]
  rw [hmean]
  calc
    _ ≤ (𝔼 x, ‖𝔼 h, f (x + φ h)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_mean_le _).trans (expect_le_expect fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw x)
    _ ≤ 𝔼 x, ‖𝔼 h, f (x + φ h)‖ ^ 2 := mean_sq_le _
    _ ≤ _ := by
      rw [coset_energy, Complex.re_expect]
      exact expect_le_expect fun _ _ => Complex.re_le_norm _

/-- Mean absolute correlation after `j` independent full shifts. -/
def shiftMean : ℕ → (G → ℂ) → ℝ
  | 0, f => ‖𝔼 x, f x‖
  | j + 1, f => 𝔼 h, shiftMean j (diff f h)

lemma shiftMean_sq (j : ℕ) (f : G → ℂ) : shiftMean j f ^ 2 ≤ shiftMean (j + 1) f := by
  induction j generalizing f with
  | zero =>
    simpa only [shiftMean, one_mul, AddMonoidHom.id_apply] using
      sketch_square (AddMonoidHom.id G) (fun _ => 1) f (by simp) (by simp)
  | succ j ih =>
    change (𝔼 h, shiftMean j (diff f h)) ^ 2 ≤ 𝔼 h, shiftMean (j + 1) (diff f h)
    exact (mean_sq_le _).trans (expect_le_expect fun _ _ => ih _)

/-- One kernel shift followed by `j` full shifts. -/
theorem sketch_differencing (φ : D →+ G) (w f : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hinv : ∀ x h, w (x + φ h) = w x) (j : ℕ) :
    ‖𝔼 x, w x * f x‖ ^ 2 ^ (j + 1) ≤ 𝔼 h, shiftMean j (diff f (φ h)) := by
  induction j with
  | zero => simpa [shiftMean] using sketch_square φ w f hw hinv
  | succ j ih =>
    rw [pow_succ 2 (j + 1), pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    exact (mean_sq_le _).trans (expect_le_expect fun _ _ => shiftMean_sq j _)

/-- When a chart has reached degree zero, the outer modulus is taken at
fixed free argument `y`. Squaring restores a full average at each shift,
so a different chart may subsequently be used. -/
theorem chart_square {Y : Type*} [Fintype Y] [Nonempty Y] (f : G → Y → ℂ)
    (w : Y → ℂ) (hw : ∀ y, ‖w y‖ ≤ 1) :
    (𝔼 y, ‖𝔼 x, w y * f x y‖) ^ 2 ≤
      𝔼 h, ‖𝔼 y, 𝔼 x, f x y * conj (f (x + h) y)‖ := by
  have energy (y : Y) : ‖𝔼 x, f x y‖ ^ 2 =
      (𝔼 h, 𝔼 x, f x y * conj (f (x + h) y)).re := by
    have tr (x : G) : (𝔼 h, f (x + h) y) = 𝔼 h, f h y :=
      Fintype.expect_equiv (Equiv.addLeft x) _ (fun h => f h y) fun _ => rfl
    simpa only [AddMonoidHom.id_apply, tr, Fintype.expect_const, diff] using
      coset_energy (AddMonoidHom.id G) (fun x => f x y)
  calc
    _ ≤ (𝔼 y, ‖𝔼 x, f x y‖) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      apply expect_le_expect
      intro y _
      rw [← mul_expect, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw y)
    _ ≤ 𝔼 y, ‖𝔼 x, f x y‖ ^ 2 := mean_sq_le _
    _ ≤ _ := by
      simp_rw [energy, ← Complex.re_expect]
      rw [expect_comm, Complex.re_expect]
      exact expect_le_expect fun _ _ => Complex.re_le_norm _

end Shifts

section Axes

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- From independent uniform axes, change one coordinate to prescribe
the row weight modulo five. Three is the inverse of two. -/
def axisLaw (j : I) (r : ZMod 5) (u : I → ZMod 5) : I → ZMod 5 :=
  u + Pi.single j (3 * r - ∑ i, u i)

private lemma sum_axis_shift (u : I → ZMod 5) (i : I) (δ : ZMod 5) :
    (∑ k, (u + Pi.single i δ : I → ZMod 5) k) = (∑ k, u k) + δ := by
  simp [Pi.single_apply, sum_add_distrib]

theorem axisLaw_residue (j : I) (r : ZMod 5) (u : I → ZMod 5) :
    2 * (∑ i, axisLaw j r u i) = r := by
  rw [axisLaw, sum_axis_shift, show (∑ i, u i) + (3 * r - ∑ i, u i) = 3 * r by abel, ← mul_assoc,
    show 2 * (3 : ZMod 5) = 1 by decide, one_mul]

/-- Every summand may ignore a different axis. All use the same row law,
including when the ignored axis is the coordinate adjusted by the sampler. -/
theorem axisLaw_balance {J : Type*} [Fintype J] (j : I) (r s : ZMod 5)
    (term : J → (I → ZMod 5) → ℝ)
    (ignores : ∀ l, ∃ i, ∀ u δ, term l (u + Pi.single i δ) = term l u) :
    (𝔼 u, ∑ l, term l (axisLaw j r u)) = 𝔼 u, ∑ l, term l (axisLaw j s u) := by
  rw [expect_sum_comm, expect_sum_comm]
  apply sum_congr rfl
  intro l _
  obtain ⟨i, hi⟩ := ignores l
  apply Fintype.expect_equiv (Equiv.addRight (Pi.single i (3 * s - 3 * r) : I → ZMod 5))
  intro u
  have transport : axisLaw j s (u + Pi.single i (3 * s - 3 * r)) =
      axisLaw j r u + Pi.single i (3 * s - 3 * r) := by
    unfold axisLaw
    rw [sum_axis_shift, show 3 * s - ((∑ k, u k) + (3 * s - 3 * r)) =
      3 * r - ∑ k, u k by abel, add_right_comm]
  change term l (axisLaw j r u) = term l (axisLaw j s (u + Pi.single i (3 * s - 3 * r)))
  rw [transport, hi]

end Axes

section Collision

variable {X Y T : Type*} [Fintype T] [Nonempty T]

/-- If the heavy score agrees pointwise and each light score has the same
mean on two row laws, the columns cannot have different residues. The row
laws are represented by uniform seeds and may depend on the pair of columns. -/
theorem collision_obstruction (row : X → ZMod 5) (col : Y → ZMod 5)
    (heavy light : X → Y → ℝ)
    (exactScore : ∀ x y, 0 < heavy x y + light x y ↔ row x + col y = 0)
    (a b : Y) (ha hb : T → X) (ra : ∀ t, row (ha t) = -col a)
    (rb : ∀ t, row (hb t) = -col b) (agree : ∀ x, heavy x a = heavy x b)
    (la : (𝔼 t, light (ha t) a) = 𝔼 t, light (hb t) a)
    (lb : (𝔼 t, light (ha t) b) = 𝔼 t, light (hb t) b) : col a = col b := by
  by_contra h
  have diag (y : Y) (r : T → X) (hr : ∀ t, row (r t) = -col y) :
      0 < 𝔼 t, (heavy (r t) y + light (r t) y) := by
    apply expect_pos _ univ_nonempty
    exact fun t _ => (exactScore _ _).2 (by rw [hr, neg_add_cancel])
  have off (y z : Y) (r : T → X) (hr : ∀ t, row (r t) = -col y) (hne : col y ≠ col z) :
      (𝔼 t, (heavy (r t) z + light (r t) z)) ≤ 0 := by
    refine expect_le univ_nonempty fun t _ => le_of_not_gt fun ht => hne ?_
    have he := (exactScore _ _).1 ht
    rwa [hr, neg_add_eq_zero] at he
  have haa := diag a ha ra
  have hbb := diag b hb rb
  have hab := off a b ha ra h
  have hba := off b a hb rb (Ne.symm h)
  simp only [expect_add_distrib, agree, la, lb] at haa hbb hab hba
  linarith

/-- Extend the column phase by zero on signatures never attained. -/
theorem bounded_decoder {Y S : Type*} (data : Y → S) (phase : Y → ℂ)
    (unit : ∀ y, ‖phase y‖ = 1) (determines : ∀ a b, data a = data b → phase a = phase b) :
    ∃ decode : S → ℂ, (∀ s, ‖decode s‖ ≤ 1) ∧ ∀ y, phase y * decode (data y) = 1 := by
  classical
  let decode (s : S) := if h : ∃ y, data y = s then conj (phase h.choose) else 0
  refine ⟨decode, ?_, ?_⟩
  · intro s
    unfold decode
    split <;> simp [unit]
  · intro y
    have h : ∃ z, data z = data y := ⟨y, rfl⟩
    rw [show decode (data y) = conj (phase h.choose) from dite_eq_left h,
      determines _ _ h.choose_spec, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
    norm_num

end Collision

section Fourier

variable {R S X : Type*} [AddCommGroup R] [Fintype R]

/-- Normalized coefficient in the residue argument alone. -/
def coeff (decode : S → R → ℂ) (χ : AddChar R ℂ) (s : S) : ℂ :=
  𝔼 r, χ (-r) * decode s r

lemma coeff_bound (decode : S → R → ℂ) (hd : ∀ s r, ‖decode s r‖ ≤ 1)
    (χ : AddChar R ℂ) (s : S) : ‖coeff decode χ s‖ ≤ 1 := by
  refine (norm_mean_le _).trans (expect_le univ_nonempty fun r _ => ?_)
  rw [norm_mul, χ.norm_apply, one_mul]
  exact hd _ _

/-- Fourier inversion with arbitrary side information `s`. -/
theorem residue_inversion (decode : S → R → ℂ) (s : S) (v : R) :
    (∑ χ : AddChar R ℂ, coeff decode χ s * χ v) = decode s v := by
  classical
  simp_rw [coeff, expect_mul]
  rw [← expect_sum_comm]
  calc
    _ = 𝔼 r, (∑ χ : AddChar R ℂ, χ (v + -r)) * decode s r := by
      apply expect_congr rfl
      intro r _
      rw [sum_mul]
      exact sum_congr rfl fun χ _ => by rw [χ.map_add_eq_mul]; ring
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
      exact expect_boole_mul _ _

/-- A mode-wise bound costs the size of the residue group, with no
cardinality assumption at all on the sketch alphabet. -/
theorem decoder_count [Fintype X] [Nonempty X] (A : X → S) (res : X → R) (phase : X → ℂ)
    (decode : S → R → ℂ) (hd : ∀ s r, ‖decode s r‖ ≤ 1)
    (correct : ∀ x, phase x * decode (A x) (res x) = 1) (ε : ℝ)
    (bound : ∀ (χ : AddChar R ℂ) (w : S → ℂ), (∀ s, ‖w s‖ ≤ 1) →
      ‖𝔼 x, w (A x) * (phase x * χ (res x))‖ ≤ ε) :
    1 ≤ Fintype.card R * ε := by
  have expand (x : X) :
      (∑ χ : AddChar R ℂ, coeff decode χ (A x) * (phase x * χ (res x))) = 1 := by
    rw [← correct x, ← residue_inversion decode, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  calc
    1 = ‖𝔼 x, ∑ χ : AddChar R ℂ, coeff decode χ (A x) * (phase x * χ (res x))‖ := by
      simp_rw [expand, Fintype.expect_one, norm_one]
    _ ≤ _ := by
      rw [expect_sum_comm]
      refine (norm_sum_le _ _).trans ?_
      have h := sum_le_card_nsmul univ _ ε
        (fun (χ : AddChar R ℂ) _ => bound χ (coeff decode χ) (coeff_bound decode hd χ))
      simpa only [card_univ, AddChar.card_eq, nsmul_eq_mul] using h

/-- The remaining analytic input after factoring off the invariant terms.
The kernel can depend on the mode but cannot depend on the column. -/
def ShiftBound {G : Type*} [AddCommGroup G] [Fintype G]
    (A : G → S) (res : G → R) (phase : G → ℂ) (j : ℕ) (ε : ℝ) : Prop :=
  ∀ χ : AddChar R ℂ, ∃ (φ : G →+ G) (v f : G → ℂ),
    (∀ x, phase x * χ (res x) = v x * f x) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
    (∀ x h, A (x + φ h) = A x) ∧ (∀ x h, v (x + φ h) = v x) ∧
    (𝔼 h, shiftMean j (diff f (φ h))) ≤ ε ^ 2 ^ (j + 1)

/-- Each mode may use its own first-shift kernel and heavy factor `v`.
Only correlations of the remaining unweighted functions have to be bounded.
A surjection onto a kernel can be used as the shift map `φ`. -/
theorem decoder_from_shifts {G : Type*} [AddCommGroup G] [Fintype G]
    (A : G → S) (res : G → R) (phase : G → ℂ) (decode : S → R → ℂ)
    (hd : ∀ s r, ‖decode s r‖ ≤ 1) (correct : ∀ x, phase x * decode (A x) (res x) = 1)
    (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (modes : ShiftBound A res phase j ε) :
    1 ≤ Fintype.card R * ε := by
  apply decoder_count A res phase decode hd correct ε
  intro χ w hw
  obtain ⟨φ, v, f, factor, hv, hA, hinv, bound⟩ := modes χ
  simp_rw [factor, ← mul_assoc]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) hε (by positivity : (2 : ℕ) ^ (j + 1) ≠ 0)).mp
  refine (sketch_differencing φ (fun x => w (A x) * v x) f ?_ ?_ j).trans bound
  · intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hv _)
  · intro x h
    rw [hA, hinv]

end Fourier

section Cut

/-- The number of rows in the cut. Using reals for the charges keeps both
floor losses explicit without coercions in the polynomial estimates. -/
def cutSize (n U d : ℝ) : ℝ := ⌊n ^ 2 / (100 * d * (n + U))⌋₊

/-- Budget for row parities of a light test. -/
def lightBudget (n U d α : ℝ) : ℝ := ⌊α * cutSize n U d⌋₊

private lemma floor_half (x : ℝ) (hx : 2 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one x]

/-- The rank charge fits in one quarter of the column dimension. Here `L`
may count all recorded ports, not just independent ones. -/
theorem cut_rank {n U d L : ℝ} (hn : 0 < n) (hu : 0 ≤ U) (hd : 1 ≤ d)
    (hL : L * n ≤ d * U * cutSize n U d) :
    100 * cutSize n U d ≤ n ∧ L ≤ (n - cutSize n U d) / 4 := by
  have hd' : 0 < d := by linarith
  have hk : 0 ≤ cutSize n U d := by unfold cutSize; positivity
  have upper : cutSize n U d * (100 * d * (n + U)) ≤ n ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have small : 100 * cutSize n U d ≤ n := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = cutSize n U d * (100 * 1 * n) := by ring
      _ ≤ cutSize n U d * (100 * d * (n + U)) := by gcongr; linarith
      _ ≤ _ := by simpa only [sq] using upper
  have port : 100 * L ≤ n := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = 100 * (L * n) := by ring
      _ ≤ 100 * (d * U * cutSize n U d) := by gcongr
      _ = cutSize n U d * (100 * d * U) := by ring
      _ ≤ cutSize n U d * (100 * d * (n + U)) := by gcongr; linarith
      _ ≤ _ := by simpa only [sq] using upper
  exact ⟨small, by linarith⟩

/-- Heavy count after both floors. `α` is the constant multiplying the
row count in the light budget, and `H * b ≤ d * U` is the incidence charge. -/
theorem cut_heavy {n U d α H : ℝ} (hn : 0 < n) (hu : 0 ≤ U) (hd : 1 ≤ d)
    (hα : 0 < α) (hH : 0 ≤ H)
    (hsize : 2 ≤ n ^ 2 / (100 * d * (n + U))) (hbudget : 2 ≤ α * cutSize n U d)
    (hinc : H * lightBudget n U d α ≤ d * U) :
    α * H * n ^ 2 ≤ 400 * d ^ 2 * U * (n + U) := by
  have hd' : 0 < d := by linarith
  have hk : n ^ 2 ≤ 2 * cutSize n U d * (100 * d * (n + U)) :=
    (div_le_iff₀ (by positivity)).mp (floor_half _ hsize)
  have hb : α * cutSize n U d ≤ 2 * lightBudget n U d α := floor_half _ hbudget
  calc
    _ ≤ α * H * (2 * cutSize n U d * (100 * d * (n + U))) := by gcongr
    _ = 200 * H * (α * cutSize n U d) * d * (n + U) := by ring
    _ ≤ 200 * H * (2 * lightBudget n U d α) * d * (n + U) := by gcongr
    _ = 400 * (H * lightBudget n U d α) * d * (n + U) := by ring
    _ ≤ 400 * (d * U) * d * (n + U) := by gcongr
    _ = _ := by ring

/-- The counting inequality forces a quartic constraint on the charge.
`q` includes the loss in the exponent and its constant. -/
theorem charge_quartic {n U d α C q : ℝ} {H : ℕ} (hn : 0 < n) (hu : 0 ≤ U)
    (hα : 0 < α) (hc : 0 < C)
    (heavy : α * H * n ^ 2 ≤ 400 * d ^ 2 * U * (n + U))
    (count : 1 ≤ (6 : ℝ) ^ H * (C * Real.exp (-(q * n ^ 2 / (n + U)))))
    (absorb : 2 * Real.log C * (n + U) ≤ q * n ^ 2) :
    α * q * n ^ 4 ≤ 800 * Real.log 6 * d ^ 2 * U * (n + U) ^ 2 := by
  have hlog := Real.log_le_log zero_lt_one count
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hc.ne' (by positivity), Real.log_exp] at hlog
  have hexp : q * n ^ 2 ≤ (H * Real.log 6 + Real.log C) * (n + U) := by
    apply (div_le_iff₀ (by positivity)).mp
    linarith
  have hq : q * n ^ 2 ≤ 2 * H * Real.log 6 * (n + U) := by linarith
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  calc
    _ = α * (q * n ^ 2) * n ^ 2 := by ring
    _ ≤ α * (2 * H * Real.log 6 * (n + U)) * n ^ 2 := by gcongr
    _ = 2 * Real.log 6 * (α * H * n ^ 2) * (n + U) := by ring
    _ ≤ 2 * Real.log 6 * (400 * d ^ 2 * U * (n + U)) * (n + U) := by gcongr
    _ = _ := by ring

/-- Conversion to the four-thirds scale. The last two scale hypotheses
exclude the linear regime and absorb the fixed prefactor, respectively. -/
theorem four_thirds {n U d α q B D : ℝ} (hn : 0 < n) (hu : 0 ≤ U) (hd : 1 ≤ d)
    (quartic : α * q * n ^ 4 ≤ 800 * Real.log 6 * d ^ 2 * U * (n + U) ^ 2)
    (large : 3200 * Real.log 6 * d ^ 2 < α * q * n)
    (scale : 3200 * Real.log 6 * d ^ 2 * Real.exp (-3 * B * D) ≤ α * q) :
    n ^ ((4 : ℝ) / 3) * Real.exp (-B * D) ≤ U := by
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hd' : 0 < d := by linarith
  have hnu : n ≤ U := by
    by_contra! h
    have hbad : α * q * n ^ 4 ≤ 3200 * Real.log 6 * d ^ 2 * n ^ 3 := by
      refine quartic.trans ?_
      calc
        _ ≤ 800 * Real.log 6 * d ^ 2 * n * (n + n) ^ 2 := by gcongr
        _ = _ := by ring
    linarith only [hbad, mul_lt_mul_of_pos_right large (by positivity : 0 < n ^ 3)]
  apply (pow_le_pow_iff_left₀ (by positivity) hu (by decide : 3 ≠ (0 : ℕ))).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, ← Real.exp_nat_mul,
    show ((4 : ℝ) / 3) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show ((3 : ℕ) : ℝ) * (-B * D) = -3 * B * D by push_cast; ring]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3200 * Real.log 6 * d ^ 2)
  calc
    _ = 3200 * Real.log 6 * d ^ 2 * Real.exp (-3 * B * D) * n ^ 4 := by ring
    _ ≤ α * q * n ^ 4 := by gcongr
    _ ≤ _ := quartic
    _ ≤ 800 * Real.log 6 * d ^ 2 * U * (U + U) ^ 2 := by gcongr
    _ = _ := by ring

/-- Finite lower-bound reduction. The inputs concerning the representation
are the port and incidence charges, agreement of heavy scores, matching
row laws for the light scores, and an unweighted shifted-correlation bound.
The decoder, counting inequality and charge comparison are conclusions. -/
theorem threshold_four_thirds {X G T : Type*} [AddCommGroup G] [Fintype G]
    [Fintype T] [Nonempty T] {L H j : ℕ} {n U d α C q B D : ℝ}
    (row : X → ZMod 5) (col : G → ZMod 5) (heavy light : X → G → ℝ)
    (A : G → Fin L → ZMod 2) (res : G → Fin H → ZMod 6) (phase : ZMod 5 → ℂ)
    (unit : ∀ r, ‖phase r‖ = 1)
    (exactScore : ∀ x y, 0 < heavy x y + light x y ↔ row x + col y = 0)
    (agree : ∀ a b, A a = A b → res a = res b → ∀ x, heavy x a = heavy x b)
    (laws : ∀ a b, A a = A b → res a = res b → ∃ ha hb : T → X,
      (∀ t, row (ha t) = -col a) ∧ (∀ t, row (hb t) = -col b) ∧
      (𝔼 t, light (ha t) a) = (𝔼 t, light (hb t) a) ∧
      (𝔼 t, light (ha t) b) = (𝔼 t, light (hb t) b))
    (hn : 0 < n) (hu : 0 ≤ U) (hd : 1 ≤ d) (hα : 0 < α) (hc : 0 < C)
    (hsize : 2 ≤ n ^ 2 / (100 * d * (n + U))) (hbudget : 2 ≤ α * cutSize n U d)
    (hport : L * n ≤ d * U * cutSize n U d)
    (hinc : H * lightBudget n U d α ≤ d * U)
    (modes : L ≤ (n - cutSize n U d) / 4 →
      ShiftBound A res (phase ∘ col) j (C * Real.exp (-(q * n ^ 2 / (n + U)))))
    (absorb : 2 * Real.log C * (n + U) ≤ q * n ^ 2)
    (large : 3200 * Real.log 6 * d ^ 2 < α * q * n)
    (scale : 3200 * Real.log 6 * d ^ 2 * Real.exp (-3 * B * D) ≤ α * q) :
    n ^ ((4 : ℝ) / 3) * Real.exp (-B * D) ≤ U := by
  have determines : ∀ a b, (A a, res a) = (A b, res b) → (phase ∘ col) a = (phase ∘ col) b := by
    intro a b hab
    obtain ⟨hA, hr⟩ := Prod.mk.inj hab
    obtain ⟨ha, hb, ra, rb, la, lb⟩ := laws a b hA hr
    exact congrArg phase (collision_obstruction row col heavy light exactScore a b ha hb ra rb
      (agree a b hA hr) la lb)
  obtain ⟨decode, hd', correct⟩ :=
    bounded_decoder (fun y => (A y, res y)) (phase ∘ col) (fun y => unit _) determines
  have count := decoder_from_shifts A res (phase ∘ col) (fun s r => decode (s, r))
    (fun _ _ => hd' _) correct j _ (by positivity) (modes (cut_rank hn hu hd hport).2)
  rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at count
  have hh := cut_heavy hn hu hd hα (by positivity) hsize hbudget hinc
  exact four_thirds hn hu hd (charge_quartic hn hu hα hc hh count absorb) large scale

end Cut

section Fibers

variable {K : Type*} [Group K] {n : ℕ}

/-- Ordered word product; no commutativity assumption on the alphabet. -/
def ordered (w : Fin n → K) : K := (List.ofFn w).prod

/-- Left and right masks are shared between adjacent letters. -/
def mask (w : Fin n → K) (u : Fin (n + 1) → K) (i : Fin n) : K :=
  (u i.castSucc)⁻¹ * w i * u i.succ

theorem ordered_mask (w : Fin n → K) (u : Fin (n + 1) → K) :
    ordered (mask w u) = (u 0)⁻¹ * ordered w * u (Fin.last n) := by
  induction n with
  | zero => simp [ordered, Fin.last]
  | succ n ih =>
    have tail : (fun i : Fin n => mask w u i.succ) =
        mask (fun i => w i.succ) (fun i => u i.succ) := rfl
    unfold ordered
    rw [List.ofFn_succ, List.prod_cons, tail, ← ordered, ih, List.ofFn_succ, List.prod_cons]
    change (u 0)⁻¹ * w 0 * u (Fin.succ 0) *
      ((u (Fin.succ 0))⁻¹ * ordered (fun i : Fin n => w i.succ) * u (Fin.last (n + 1))) = _
    simp [ordered, mul_assoc]

/-- Hold the initial endpoint fixed and let the terminal mask vary. -/
def openMask (w u : Fin n → K) : Fin n → K := mask w (Fin.cons 1 u)

lemma openMask_injective (w : Fin n → K) : Function.Injective (openMask w) := by
  intro u v h
  have he (i : Fin (n + 1)) :
      (Fin.cons 1 u : Fin (n + 1) → K) i = (Fin.cons 1 v : Fin (n + 1) → K) i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi := congrFun h i
      unfold openMask mask at hi
      rw [ih] at hi
      exact mul_left_cancel hi
  exact funext fun i => by simpa using he i.succ

lemma ordered_openMask (w u : Fin (n + 1) → K) :
    ordered (openMask w u) = ordered w * u (Fin.last n) := by
  rw [openMask, ordered_mask, Fin.cons_zero, inv_one, one_mul]
  exact congrArg (ordered w * ·) (Fin.cons_succ _ _ (Fin.last n))

/-- With both endpoints fixed to the identity, arbitrary internal masks
parametrize the entire product fiber bijectively. -/
def junctionEquiv [Fintype K] (w : Fin (n + 1) → K) :
    (Fin n → K) ≃ {z : Fin (n + 1) → K // ordered z = ordered w} :=
  Equiv.ofBijective
    (fun u => ⟨openMask w (Fin.snoc u 1), by rw [ordered_openMask, Fin.snoc_last, mul_one]⟩)
    (by
      constructor
      · intro u v h
        have hs := openMask_injective w (congrArg Subtype.val h)
        simpa using congrArg Fin.init hs
      · intro z
        obtain ⟨u, hu⟩ := Finite.surjective_of_injective (openMask_injective w) z.val
        have last : u (Fin.last n) = 1 := by
          have h := z.property
          rw [← hu, ordered_openMask] at h
          exact mul_left_cancel (h.trans (mul_one _).symm)
        refine ⟨Fin.init u, Subtype.ext ?_⟩
        change openMask w (Fin.snoc (Fin.init u) 1) = z.val
        rw [← last, Fin.snoc_init_self, hu])

variable [Fintype K] [DecidableEq K]

def fiberMean (F : (Fin (n + 1) → K) → ℂ) (z : K) : ℂ :=
  𝔼 w : {w : Fin (n + 1) → K // ordered w = z}, F w.val

theorem junction_average (F : (Fin (n + 1) → K) → ℂ) (w : Fin (n + 1) → K) :
    (𝔼 u : Fin n → K, F (openMask w (Fin.snoc u 1))) = fiberMean F (ordered w) :=
  Fintype.expect_equiv (junctionEquiv w) _ _ fun _ => rfl

private lemma fiberMean_bound (F : (Fin (n + 1) → K) → ℂ) (hf : ∀ w, ‖F w‖ ≤ 1)
    (z : K) : ‖fiberMean F z‖ ≤ 1 := by
  let _ : Nonempty {w : Fin (n + 1) → K // ordered w = z} :=
    ⟨⟨Fin.cons z (fun _ => 1), by simp [ordered, List.ofFn_succ, List.ofFn_const]⟩⟩
  exact (norm_mean_le _).trans (expect_le univ_nonempty fun _ _ => hf _)

/-- A signed cube projection hitting two products transfers every fixed-mask
correlation bound to a product-fiber gap, paying twice the sign bias. -/
theorem product_fiber_gap {X : Type*} [Fintype X] [Nonempty X]
    (F : (Fin (n + 1) → K) → ℂ) (hf : ∀ w, ‖F w‖ ≤ 1)
    (w : X → Fin (n + 1) → K) (bit : X → Bool) (a b : K)
    (hit : ∀ x, ordered (w x) = if bit x then b else a)
    (ε ρ : ℝ) (bias : ‖𝔼 x, if bit x then (-1 : ℂ) else 1‖ ≤ ρ)
    (fixed : ∀ u : Fin n → K, ‖𝔼 x, (if bit x then (-1 : ℂ) else 1) *
      F (openMask (w x) (Fin.snoc u 1))‖ ≤ ε) :
    ‖fiberMean F a - fiberMean F b‖ ≤ 2 * ε + 2 * ρ := by
  let s (x : X) : ℂ := if bit x then -1 else 1
  let m (x : X) := fiberMean F (ordered (w x))
  have hcorr : ‖𝔼 x, s x * m x‖ ≤ ε := by
    unfold m
    simp_rw [← junction_average, mul_expect]
    rw [expect_comm]
    exact (norm_mean_le _).trans (expect_le univ_nonempty fun u _ => fixed u)
  have pair : 2 * (𝔼 x, s x * m x) = fiberMean F a - fiberMean F b +
      (𝔼 x, s x) * (fiberMean F a + fiberMean F b) := by
    rw [mul_expect, expect_mul, ← Fintype.expect_const (ι := X) (fiberMean F a - fiberMean F b),
      ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    unfold s m
    rw [hit]
    split <;> ring
  have hs : ‖𝔼 x, s x‖ ≤ ρ := bias
  have hm : ‖fiberMean F a + fiberMean F b‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [fiberMean_bound F hf a, fiberMean_bound F hf b])
  rw [eq_sub_of_add_eq (Eq.symm pair)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hs
  rw [mul_comm 2 ρ]
  gcongr

end Fibers

end
end WiredThresholds
