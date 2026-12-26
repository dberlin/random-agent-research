module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar part of the small-ball estimate. `M s` is the envelope at witness degree
`k+s`. No construction of the envelopes or proof of `OneStep` is used here. -/

noncomputable section
namespace RadiusCascade
open Finset

variable {d k j s i l : ℕ} {L M : ℕ → ℝ} {r : ℕ → ℕ} {h b R : ℝ}

def B (d k : ℕ) : ℝ := 128 * Real.sqrt (d * ((k : ℝ) + d))

def transition (d k : ℕ) (L : ℕ → ℝ) (s l : ℕ) : ℝ :=
  min 1 ((B d k ^ (l - s) * L l / L s) ^ 2)

theorem transition_eq : transition d k L s l =
    min 1 (B d k ^ (2 * (l - s)) * L l ^ 2 / L s ^ 2) := by
  rw [transition, div_pow, mul_pow, Nat.mul_comm 2, pow_mul]

def direct (L : ℕ → ℝ) (r : ℕ → ℕ) (h : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then (if L 0 ≤ 2 * h then 1 else 0)
  else min 1 ((r l : ℝ) ^ (-(1 / 2 : ℝ)) + (h / L l) ^ (1 / (l : ℝ)))

def prefactor (d k : ℕ) : ℝ := 10 ^ 5 * (d : ℝ) ^ 3 * 9 ^ d * Real.sqrt ((k : ℝ) + d)

/-- The input recurrence. A missing destination contributes zero automatically;
there is no hypothesis at a missing source. -/
def OneStep (d k : ℕ) (L : ℕ → ℝ) (r : ℕ → ℕ) (h : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ i ≤ d, 0 < L i → M i ≤ prefactor d k * direct L r h i +
    4 * ∑ l ∈ Ico (i + 1) (d + 1), transition d k L i l * M l

private theorem tr_nonneg : 0 ≤ transition d k L s l :=
  le_min zero_le_one (sq_nonneg _)

private theorem tr_self (hs : 0 < L s) : transition d k L s s = 1 := by
  simp [transition, div_self hs.ne']

private theorem tr_zero (hl : L l = 0) : transition d k L s l = 0 := by
  simp [transition, hl]

/-- A path may be contracted at any present intermediate layer. -/
theorem contract (hsi : s ≤ i) (hil : i ≤ l) (hi : 0 < L i) :
    transition d k L s i * transition d k L i l ≤ transition d k L s l := by
  unfold transition
  refine le_min ((mul_le_of_le_one_left tr_nonneg (min_le_left _ _)).trans (min_le_left _ _)) ?_
  refine (mul_le_mul (min_le_right _ _) (min_le_right _ _) tr_nonneg (sq_nonneg _)).trans ?_
  rw [← mul_pow, show l - s = (i - s) + (l - i) by omega, pow_add]
  apply le_of_eq
  congr 1
  rw [div_mul_div_comm, mul_mul_mul_comm, mul_comm (L i), ← mul_assoc,
    mul_div_mul_right _ _ hi.ne']

private theorem geometric (hi : i ≤ d) (A : ℝ) :
    A + 4 * ∑ l ∈ Ico (i + 1) (d + 1), A * 5 ^ (d - l) = A * 5 ^ (d - i) := by
  let f (l : ℕ) := A * 5 ^ (d + 1 - l)
  have ht := sum_Ico_sub f (Nat.succ_le_succ hi)
  have he : 4 * ∑ l ∈ Ico (i + 1) (d + 1), A * 5 ^ (d - l) =
      -(f (d + 1) - f (i + 1)) := by
    rw [← ht, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hld := (mem_Ico.mp hl).2
    dsimp [f]
    rw [Nat.add_sub_add_right, show d + 1 - l = d - l + 1 by omega, pow_succ]
    ring
  rw [he]
  simp [f]

/-- Backwards induction with a fixed starting layer. `A` bounds the *individual*
transported direct costs, not any of the unknowns `M`. -/
theorem cascade (hL : ∀ l ≤ d, 0 ≤ L l) (hM : ∀ l ≤ d, 0 ≤ M l)
    (step : OneStep d k L r h M) (hs : s ≤ d) (hLs : 0 < L s)
    {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l ∈ Icc s d, 0 < L l → transition d k L s l * direct L r h l ≤ A) :
    M s ≤ prefactor d k * A * 5 ^ (d - s) := by
  have hc : 0 ≤ prefactor d k := by unfold prefactor; positivity
  have bound : ∀ i, s ≤ i → i ≤ d → 0 < L i →
      transition d k L s i * M i ≤ prefactor d k * A * 5 ^ (d - i) := by
    apply Nat.strong_decreasing_induction
    · exact ⟨d, fun _ hlt _ hle => (not_lt_of_ge hle hlt).elim⟩
    intro i ih hsi hid hi
    refine (mul_le_mul_of_nonneg_left (step i hid hi) tr_nonneg).trans ?_
    rw [mul_add, mul_left_comm _ (prefactor d k), mul_left_comm _ (4 : ℝ), mul_sum,
      ← geometric hid]
    refine add_le_add (mul_le_mul_of_nonneg_left (ha i (mem_Icc.mpr ⟨hsi, hid⟩) hi) hc)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) (by norm_num))
    obtain ⟨hil, hld⟩ := mem_Ico.mp hl
    have hld' : l ≤ d := by omega
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (contract hsi (by omega : i ≤ l) hi) (hM l hld')).trans ?_
    rcases (hL l hld').eq_or_lt with he | hp
    · rw [tr_zero he.symm, zero_mul]
      positivity
    exact ih l hil (by omega) hld' hp
  simpa only [tr_self hLs, one_mul] using bound s le_rfl hs hLs

private theorem direct_nonneg (hl : 0 ≤ L l) (hh : 0 ≤ h) : 0 ≤ direct L r h l := by
  unfold direct
  split_ifs <;> positivity

/-- The retained-layer bound, including the exact `45^d` cost. -/
theorem layers (hL : ∀ l ≤ d, 0 ≤ L l) (hh : 0 ≤ h) (hM : ∀ l ≤ d, 0 ≤ M l)
    (step : OneStep d k L r h M) (hs : s ≤ d) (hLs : 0 < L s) :
    M s ≤ 10 ^ 5 * (d : ℝ) ^ 3 * 45 ^ d * Real.sqrt ((k : ℝ) + d) *
      ∑ l ∈ Icc s d, transition d k L s l * direct L r h l := by
  have nn : ∀ l ∈ Icc s d, 0 ≤ transition d k L s l * direct L r h l :=
    fun l hl => mul_nonneg tr_nonneg (direct_nonneg (hL l (mem_Icc.mp hl).2) hh)
  refine (cascade hL hM step hs hLs (sum_nonneg nn) (fun _ hl _ => single_le_sum nn hl)).trans ?_
  have hp : (5 : ℝ) ^ (d - s) ≤ 5 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hc : 0 ≤ prefactor d k := by unfold prefactor; positivity
  refine (mul_le_mul_of_nonneg_left hp (mul_nonneg hc (sum_nonneg nn))).trans_eq ?_
  rw [prefactor, show (45 : ℝ) = 9 * 5 by norm_num, mul_pow]
  ring

/-- The only scalar load input: a cover by `r l` coordinates hits at least a
quarter of the mass, and each coordinate has load at most `b²`. -/
def Load (j d : ℕ) (L : ℕ → ℝ) (r : ℕ → ℕ) (b : ℝ) : Prop :=
  ∀ l ∈ Icc j d, 0 < l → 0 < L l → L l ^ 2 ≤ 4 * (r l : ℝ) * b ^ 2

/-- Counting hit sets only once is enough. `sets l` is the family in level `l`;
no optimality assumption on the covering coordinates is needed. -/
theorem load_of_cover {ι : Type*} [DecidableEq ι] (sets : ℕ → Finset (Finset ι))
    (w : Finset ι → ℝ) (hw : ∀ S, 0 ≤ w S)
    (cover : ∀ l ∈ Icc j d, 0 < l → 0 < L l → ∃ U : Finset ι, U.card = r l ∧
      L l ^ 2 / 4 ≤ ∑ S ∈ sets l with ∃ i ∈ U, i ∈ S, w S)
    (site : ∀ l ∈ Icc j d, 0 < l → ∀ i : ι, ∑ S ∈ sets l with i ∈ S, w S ≤ b ^ 2) :
    Load j d L r b := by
  intro l hl hl0 hp
  obtain ⟨U, hU, hit⟩ := cover l hl hl0 hp
  have hu : L l ^ 2 / 4 ≤ ∑ i ∈ U, ∑ S ∈ sets l with i ∈ S, w S := by
    refine hit.trans ?_
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun S _ => ?_
    have nn : ∀ i ∈ U, 0 ≤ if i ∈ S then w S else 0 := by
      intro i _
      split
      · exact hw S
      · exact le_rfl
    split
    · rename_i he
      obtain ⟨i, hi, hiS⟩ := he
      simpa only [ite_eq_left hiS] using single_le_sum nn hi
    exact sum_nonneg nn
  have hsum := hu.trans (sum_le_card_nsmul U _ (b ^ 2) (fun i _ => site l hl hl0 i))
  rw [nsmul_eq_mul, hU] at hsum
  linarith only [hsum]

private theorem direct_le (hd : 0 < d) (hl : l ∈ Icc j d) (hp : 0 < L l)
    (load : Load j d L r b) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    direct L r h l ≤ 2 * b / L l + (2 * h / L l) ^ (1 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold direct
  split
  · rename_i he
    subst l
    split
    · rename_i hlarge
      exact le_add_of_nonneg_of_le (by positivity)
        (Real.one_le_rpow ((one_le_div hp).mpr hlarge) (by positivity))
    · positivity
  rename_i hl0
  have hl' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl0
  have hmass := load l hl (Nat.pos_of_ne_zero hl0) hp
  have hr : (0 : ℝ) < r l := by
    by_contra! hnr
    exact (not_lt_of_ge (hmass.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnr) (sq_nonneg b)))) (by positivity)
  have hcover : (r l : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * b / L l := by
    rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hr) hp).mpr
    rw [one_mul, ← sq_le_sq₀ hp.le (by positivity), mul_pow, Real.sq_sqrt hr.le]
    linarith only [hmass]
  have hscale : h / L l ≤ 2 * h / L l :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  rcases le_total (h / L l) 1 with hsmall | hlarge
  · refine (min_le_right _ _).trans (add_le_add hcover ?_)
    have hld : (l : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hl).2
    exact (Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity) hsmall
      (one_div_le_one_div_of_le hl' hld) (fun _ he => (ne_of_gt (by positivity) he).elim)).trans
        (Real.rpow_le_rpow (by positivity) hscale (by positivity))
  exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity)
    (Real.one_le_rpow (hlarge.trans hscale) (by positivity)))

/-- Interpolation between the two caps on the transition, before specializing
the exponent to `1` and `1/d`. -/
theorem transport {α q : ℝ} (hd : 0 < d) (hs : 0 < L s) (hl : 0 < L l)
    (hq : 0 ≤ q) (hα : 0 ≤ α) (hα' : α ≤ 2) :
    transition d k L s l * (q / L l) ^ α ≤ (B d k ^ (l - s) * q / L s) ^ α := by
  let y := B d k ^ (l - s) * L l / L s
  have hy : 0 < y := by unfold y B; positivity
  have ht : transition d k L s l ≤ y ^ α := by
    change min 1 (y ^ 2) ≤ _
    rcases le_total y 1 with h | h
    · refine (min_le_right _ _).trans ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge hy h hα'
    exact (min_le_left _ _).trans (Real.one_le_rpow h hα)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (q / L l) ^ α)).trans_eq ?_
  rw [← Real.mul_rpow hy.le (by positivity : 0 ≤ q / L l)]
  congr 1
  unfold y
  field_simp

private theorem largest (hj : j ≤ d) (hL : ∀ l ≤ d, 0 ≤ L l) (hR : 0 < R)
    (hR2 : R ^ 2 = ∑ l ∈ Icc j d, L l ^ 2) :
    ∃ s ∈ Icc j d, 0 < L s ∧ R ≤ ((d : ℝ) + 1) * L s := by
  obtain ⟨s, hs, hm⟩ := exists_max_image (Icc j d) L ⟨j, mem_Icc.mpr ⟨le_rfl, hj⟩⟩
  have hLs := hL s (mem_Icc.mp hs).2
  have hbound : R ≤ ((d : ℝ) + 1) * L s := by
    apply (sq_le_sq₀ hR.le (by positivity)).mp
    rw [hR2, mul_pow]
    refine (sum_le_sum (s := Icc j d) (g := fun _ => L s ^ 2) (fun l hl =>
      (sq_le_sq₀ (hL l (mem_Icc.mp hl).2) hLs).mpr (hm l hl))).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc : (↑(d + 1 - j) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.sub_le (d + 1) j
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨s, hs, ?_, hbound⟩
  exact lt_of_le_of_ne hLs fun he => by rw [← he, mul_zero] at hbound; exact hR.not_ge hbound

private theorem degree_sqrt (hd : 0 < d) (k : ℕ) :
    Real.sqrt ((k : ℝ) + d) ≤ d * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
    B d k ≤ (128 * d) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkd : (k : ℝ) + d ≤ d * ((k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : Real.sqrt (d * ((k : ℝ) + d)) ≤ d * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hkd (by positivity)
  constructor
  · exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) hd1)).trans hsq
  rw [B, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

private def budget (d : ℕ) : ℝ := 2 * ((d : ℝ) + 1) * (128 * (d : ℝ)) ^ d

private theorem budget_one (hd : 0 < d) : 1 ≤ budget d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

private theorem degree_power (hd : 0 < d) (hjs : j ≤ s) (hsl : s ≤ l) (hld : l ≤ d) :
    B d k ^ (l - s) ≤ (128 * (d : ℝ)) ^ d *
      ((k : ℝ) + 1) ^ (((d : ℝ) - j) / 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  refine (pow_le_pow_left₀ (by unfold B; positivity) (degree_sqrt hd k).2 (l - s)).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ k + 1)]
  refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega : l - s ≤ d))
    (Real.rpow_le_rpow_of_exponent_le h1 ?_) (by positivity) (by positivity)
  rw [Nat.cast_sub hsl]
  linarith [show (j : ℝ) ≤ s by exact_mod_cast hjs, show (l : ℝ) ≤ d by exact_mod_cast hld]

private theorem scaled_transport {α q : ℝ} (hd : 0 < d) (hjs : j ≤ s) (hsl : s ≤ l)
    (hld : l ≤ d) (hs : 0 < L s) (hl : 0 < L l) (hR : 0 < R)
    (hlarge : R ≤ ((d : ℝ) + 1) * L s)
    (hq : 0 ≤ q) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    transition d k L s l * (2 * q / L l) ^ α ≤
      budget d * ((k : ℝ) + 1) ^ ((((d : ℝ) - j) / 2) * α) * (q / R) ^ α := by
  let v := ((k : ℝ) + 1) ^ (((d : ℝ) - j) / 2)
  have hv : 0 ≤ v := by unfold v; positivity
  have hb := budget_one hd
  have hb0 : 0 ≤ budget d := zero_le_one.trans hb
  have hbase : B d k ^ (l - s) * (2 * q) / L s ≤ budget d * v * (q / R) := by
    have hratio : 1 / L s ≤ ((d : ℝ) + 1) / R :=
      (div_le_div_iff₀ hs hR).mpr (by simpa using hlarge)
    calc
      _ = B d k ^ (l - s) * (2 * q) * (1 / L s) := by ring
      _ ≤ ((128 * (d : ℝ)) ^ d * v) * (2 * q) * (((d : ℝ) + 1) / R) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (degree_power hd hjs hsl hld) (by positivity))
          hratio (by positivity) (by positivity)
      _ = _ := by unfold budget; ring
  refine (transport hd hs hl (by positivity : 0 ≤ 2 * q) hα (by linarith)).trans ?_
  refine (Real.rpow_le_rpow (by unfold B; positivity) hbase hα).trans ?_
  rw [Real.mul_rpow (mul_nonneg hb0 hv) (by positivity : 0 ≤ q / R),
    Real.mul_rpow hb0 hv, Real.rpow_mul (by positivity : (0 : ℝ) ≤ k + 1)]
  have hb' : (budget d) ^ α ≤ budget d := by
    simpa using Real.rpow_le_rpow_of_exponent_le hb hα'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg hv _)) (by positivity)

/-- A single explicit constant independent of the witness degree and tail index. -/
def C (d : ℕ) : ℝ :=
  10 ^ 5 * (d : ℝ) ^ 4 * 45 ^ d * (2 * ((d : ℝ) + 1) * (128 * (d : ℝ)) ^ d)

/-- All upper tails, including the translated (`j=0`) and centered (`j=1`)
scales. The hypothesis on `μ` just embeds the original witness in the envelopes. -/
theorem upper {μ : ℝ} (hd : 0 < d) (hj : j ≤ d) (hL : ∀ l ≤ d, 0 ≤ L l)
    (hR : 0 < R) (hR2 : R ^ 2 = ∑ l ∈ Icc j d, L l ^ 2)
    (hb : 0 ≤ b) (load : Load j d L r b) (hh : 0 ≤ h)
    (hM : ∀ l ≤ d, 0 ≤ M l) (step : OneStep d k L r h M)
    (hμ : ∀ s ∈ Icc j d, 0 < L s → μ ≤ M s) :
    μ ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) - j + 1) / 2) * (b / R) +
      ((k : ℝ) + 1) ^ (1 - (j : ℝ) / (2 * d)) * (h / R) ^ (1 / (d : ℝ))) := by
  obtain ⟨s, hs, hLs, hlarge⟩ := largest hj hL hR hR2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  let u := (k : ℝ) + 1
  let a := ((d : ℝ) - j) / 2
  let e := 1 / (d : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1 := (div_le_one hd0).mpr hd1
  let A := budget d * u ^ a * (b / R) + budget d * u ^ (a * e) * (h / R) ^ e
  have hA : 0 ≤ A := by
    have hb0 := zero_le_one.trans (budget_one hd)
    unfold A
    positivity
  have hdir : ∀ l ∈ Icc s d, 0 < L l → transition d k L s l * direct L r h l ≤ A := by
    intro l hl hp
    obtain ⟨hsl, hld⟩ := mem_Icc.mp hl
    have hjs := (mem_Icc.mp hs).1
    have hc := direct_le hd (mem_Icc.mpr ⟨hjs.trans hsl, hld⟩) hp load hb hh
    refine (mul_le_mul_of_nonneg_left hc tr_nonneg).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (scaled_transport hd hjs hsl hld hLs hp hR hlarge hh he.le he1)
    simpa only [mul_one, Real.rpow_one] using
      (scaled_transport (k := k) hd hjs hsl hld hLs hp hR hlarge hb zero_le_one le_rfl)
  refine (hμ s hs hLs).trans ((cascade hL hM step (mem_Icc.mp hs).2 hLs hA hdir).trans ?_)
  have hpre : prefactor d k ≤ 10 ^ 5 * (d : ℝ) ^ 3 * 9 ^ d * (d * u ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (degree_sqrt hd k).1 (by positivity)
  have h5 : (5 : ℝ) ^ (d - s) ≤ 5 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hpre hA) h5 (by positivity)
    (by positivity)).trans_eq ?_
  have hfirst : ((d : ℝ) - j + 1) / 2 = 1 / 2 + a := by unfold a; ring
  have hsecond : 1 - (j : ℝ) / (2 * d) = 1 / 2 + a * e := by
    unfold a e
    field_simp
    ring
  rw [hfirst, hsecond, Real.rpow_add hu, Real.rpow_add hu, C, show (45 : ℝ) = 9 * 5 by norm_num,
    mul_pow]
  unfold A budget u
  ring

theorem C_bound (hd : 0 < d) : C d ≤ (10 ^ 5 * (d : ℝ)) ^ (8 * d) := by
  let x := 10 ^ 5 * (d : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ x := by unfold x; linarith
  have hx : 0 ≤ x := zero_le_one.trans h1
  have ha : (10 : ℝ) ^ 5 ≤ x := by unfold x; linarith
  have hb : (d : ℝ) ≤ x := by unfold x; linarith
  have hc : (45 : ℝ) ≤ x := by unfold x; linarith
  have he : 2 * ((d : ℝ) + 1) ≤ x := by unfold x; linarith
  have hf : 128 * (d : ℝ) ≤ x := by unfold x; linarith
  calc
    _ ≤ x * x ^ 4 * x ^ d * (x * x ^ d) := by
      unfold C
      exact mul_le_mul (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb 4)
        (by positivity) hx) (pow_le_pow_left₀ (by positivity) hc d) (by positivity)
        (by positivity)) (mul_le_mul he (pow_le_pow_left₀ (by positivity) hf d)
        (by positivity) hx) (by positivity) (by positivity)
    _ = x ^ (1 + 4 + d + (1 + d)) := by simp only [pow_add, pow_one]
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

open Filter Topology

private theorem direct_right (l : ℕ) :
    Tendsto (fun t => direct L r t l) (𝓝[>] h) (𝓝 (direct L r h l)) := by
  have ht : Tendsto (fun t => t) (𝓝[>] h) (𝓝 h) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  by_cases hl : l = 0
  · simp only [direct, hl, ite_true]
    split
    · rename_i hle
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t hgt
      change h < t at hgt
      rw [ite_eq_left (by linarith : L 0 ≤ 2 * t)]
    · rename_i hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(ht.const_mul 2).eventually_lt_const (lt_of_not_ge hn)] with t hlt
      rw [ite_eq_right (not_le_of_gt hlt)]
  simp only [direct, ite_eq_right hl]
  exact tendsto_const_nhds.min (tendsto_const_nhds.add
    ((ht.div_const (L l)).rpow_const (Or.inr (by positivity))))

/-- A right limit transfers the retained-layer estimate to closed balls, even
at radius zero. The envelope `E t m` is indexed by actual witness degree `m`. -/
theorem layers_closed {μ : ℝ} {E : ℝ → ℕ → ℝ} (hL : ∀ l ≤ d, 0 ≤ L l) (hh : 0 ≤ h)
    (hs : s ≤ d) (hLs : 0 < L s) (hE : ∀ t > h, ∀ l ≤ d, 0 ≤ E t (k + l))
    (step : ∀ t > h, OneStep d k L r t (fun l => E t (k + l)))
    (hμ : ∀ t > h, μ ≤ E t (k + s)) :
    μ ≤ 10 ^ 5 * (d : ℝ) ^ 3 * 45 ^ d * Real.sqrt ((k : ℝ) + d) *
      ∑ l ∈ Icc s d, transition d k L s l * direct L r h l := by
  have ht := tendsto_finsetSum (f := fun l t => transition d k L s l * direct L r t l)
    (a := fun l => transition d k L s l * direct L r h l) (Icc s d)
    (fun l _ => (direct_right (h := h) l).const_mul _)
  refine ge_of_tendsto (ht.const_mul _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht'
  exact (hμ t ht').trans (layers hL (hh.trans (le_of_lt ht')) (hE t ht') (step t ht') hs hLs)

/-- It suffices to construct envelopes for strictly larger radii. In particular
the one-step analytic input is never required at zero. -/
theorem upper_closed {μ : ℝ} {E : ℝ → ℕ → ℝ} (hd : 0 < d) (hj : j ≤ d)
    (hL : ∀ l ≤ d, 0 ≤ L l) (hR : 0 < R) (hR2 : R ^ 2 = ∑ l ∈ Icc j d, L l ^ 2)
    (hb : 0 ≤ b) (load : Load j d L r b) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (step : ∀ t > h, OneStep d k L r t (fun l => E t (k + l)))
    (dom : ∀ t > h, ∀ l ≤ d, μ ≤ E t (k + l)) :
    μ ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) - j + 1) / 2) * (b / R) +
      ((k : ℝ) + 1) ^ (1 - (j : ℝ) / (2 * d)) * (h / R) ^ (1 / (d : ℝ))) := by
  have ht : Tendsto (fun t => t) (𝓝[>] h) (𝓝 h) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr := (ht.div_const R).rpow_const (p := 1 / (d : ℝ)) (Or.inr (by positivity))
  refine ge_of_tendsto ((tendsto_const_nhds.add (hr.const_mul _)).const_mul _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht'
  exact upper hd hj hL hR hR2 hb load (hh.trans (le_of_lt ht'))
    (fun l hl => hμ.trans (dom t ht' l hl)) (step t ht')
    (fun l hl _ => dom t ht' l (mem_Icc.mp hl).2)

theorem centered {μ β : ℝ} {E : ℝ → ℕ → ℝ} (hd : 0 < d)
    (hL : ∀ l ≤ d, 0 ≤ L l) (hR2 : ∑ l ∈ Icc 1 d, L l ^ 2 = 1)
    (hb : 0 ≤ β) (load : Load 1 d L r β) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (step : ∀ t > h, OneStep d k L r t (fun l => E t (k + l)))
    (dom : ∀ t > h, ∀ l ≤ d, μ ≤ E t (k + l)) :
    μ ≤ C d * (((k : ℝ) + 1) ^ ((d : ℝ) / 2) * β +
      ((k : ℝ) + 1) ^ (1 - 1 / (2 * (d : ℝ))) * h ^ (1 / (d : ℝ))) := by
  simpa only [Nat.cast_one, sub_add_cancel, div_one] using
    upper_closed hd (show 1 ≤ d from hd) hL zero_lt_one (by rw [hR2, one_pow])
      hb load hh hμ step dom

theorem translated {μ β : ℝ} {E : ℝ → ℕ → ℝ} (hd : 0 < d)
    (hL : ∀ l ≤ d, 0 ≤ L l) (hR2 : ∑ l ∈ Icc 0 d, L l ^ 2 = 1)
    (hb : 0 ≤ β) (load : Load 0 d L r β) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (step : ∀ t > h, OneStep d k L r t (fun l => E t (k + l)))
    (dom : ∀ t > h, ∀ l ≤ d, μ ≤ E t (k + l)) :
    μ ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) * β +
      ((k : ℝ) + 1) * h ^ (1 / (d : ℝ))) := by
  simpa only [Nat.cast_zero, sub_zero, zero_div, Real.rpow_one, div_one] using
    upper_closed hd (Nat.zero_le d) hL zero_lt_one (by rw [hR2, one_pow])
      hb load hh hμ step dom

/-- A witness type may already restrict to nonzero polynomial weights. -/
def envelope {W : Type*} (deg : W → ℕ) (mass : W → ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  sSup ((fun w => mass w t) '' {w | deg w ≤ m})

/-- Supremum formulation. Apart from `OneStep`, only the scalar data of the
layers and the elementary range and monotonicity of ball probabilities enter. -/
theorem upper_witness {W : Type*} {deg : W → ℕ} {mass : W → ℝ → ℝ}
    (hd : 0 < d) (hj : j ≤ d) (hL : ∀ l ≤ d, 0 ≤ L l)
    (hR : 0 < R) (hR2 : R ^ 2 = ∑ l ∈ Icc j d, L l ^ 2)
    (hb : 0 ≤ b) (load : Load j d L r b) (hh : 0 ≤ h)
    (prob : ∀ w t, 0 ≤ t → mass w t ∈ Set.Icc (0 : ℝ) 1)
    (mono : ∀ w, MonotoneOn (mass w) (Set.Ici 0))
    (step : ∀ t > 0, OneStep d k L r t (fun l => envelope deg mass t (k + l)))
    (w : W) (hw : deg w ≤ k) :
    mass w h ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) - j + 1) / 2) * (b / R) +
      ((k : ℝ) + 1) ^ (1 - (j : ℝ) / (2 * d)) * (h / R) ^ (1 / (d : ℝ))) := by
  refine upper_closed (E := envelope deg mass) (k := k) hd hj hL hR hR2 hb load hh
    (prob w h hh).1 (fun t ht => step t (hh.trans_lt ht)) ?_
  intro t ht l _
  have ht0 := hh.trans ht.le
  refine (mono w hh ht0 ht.le).trans (le_csSup ?_ ?_)
  · refine ⟨1, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact (prob v t ht0).2
  exact ⟨w, hw.trans (Nat.le_add_right k l), rfl⟩

end RadiusCascade
