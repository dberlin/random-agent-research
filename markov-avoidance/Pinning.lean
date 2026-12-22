import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinned laws, first-hit estimation and prefix prices

A killed row contains `P(u,v) B(v)`, where `B` is the membership pin at this
step. In the first-hit calculation, each path carries the finite set of cell
indices it realizes. Indices are distinct even when the cells coincide.
-/

namespace MarkovAvoidance
open Finset
noncomputable section

variable {S : Type*} [Fintype S]

structure KilledRow (S : Type*) where
  entry : S → S → ℝ
  nonneg : ∀ u v, 0 ≤ entry u v

def survival : List (KilledRow S) → S → ℝ
  | [], _ => 1
  | P :: Ps, u => ∑ v, P.entry u v * survival Ps v

theorem survival_nonneg (Ps : List (KilledRow S)) (u : S) : 0 ≤ survival Ps u := by
  induction Ps generalizing u with
  | nil => simp [survival]
  | cons P Ps ih => exact sum_nonneg fun v _ => mul_nonneg (P.nonneg u v) (ih v)

def bridge (P : KilledRow S) (Ps : List (KilledRow S)) (u v : S) : ℝ :=
  P.entry u v * survival Ps v / survival (P :: Ps) u

theorem bridge_law (P : KilledRow S) (Ps : List (KilledRow S)) (u : S)
    (h : 0 < survival (P :: Ps) u) :
    (∑ v, bridge P Ps u v) = 1 ∧ ∀ v, 0 ≤ bridge P Ps u v ∧
      (0 < bridge P Ps u v → 0 < P.entry u v ∧ 0 < survival Ps v) := by
  constructor
  · simp only [bridge, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ h.ne'
  intro v
  have hP := P.nonneg u v
  have hs := survival_nonneg Ps v
  refine ⟨div_nonneg (mul_nonneg hP hs) h.le, ?_⟩
  intro hv
  constructor
  · exact hP.lt_of_ne fun he => by simp [bridge, ← he] at hv
  · exact hs.lt_of_ne fun he => by simp [bridge, ← he] at hv

def killedMass : List (KilledRow S) → S → List S → ℝ
  | [], _, [] => 1
  | P :: Ps, u, v :: vs => P.entry u v * killedMass Ps v vs
  | _, _, _ => 0

def bridgeMass : List (KilledRow S) → S → List S → ℝ
  | [], _, [] => 1
  | P :: Ps, u, v :: vs => bridge P Ps u v * bridgeMass Ps v vs
  | _, _, _ => 0

/-- Telescoping holds on *all* paths, including a transition to a state of
zero remaining survival. No division by that state's survival is required. -/
theorem bridge_identity (Ps : List (KilledRow S)) (u : S) (vs : List S) :
    survival Ps u * bridgeMass Ps u vs = killedMass Ps u vs := by
  induction Ps generalizing u vs with
  | nil => cases vs <;> simp [survival, bridgeMass, killedMass]
  | cons P Ps ih =>
    cases vs with
    | nil => simp [bridgeMass, killedMass]
    | cons v vs =>
      rw [bridgeMass, killedMass, ← ih, ← mul_assoc, bridge]
      have h := survival_nonneg (P :: Ps) u
      rcases h.eq_or_lt with hz | hp
      · have hs : P.entry u v * survival Ps v ≤ survival (P :: Ps) u :=
          single_le_sum (f := fun w => P.entry u w * survival Ps w)
            (fun w _ => mul_nonneg (P.nonneg u w) (survival_nonneg Ps w)) (mem_univ v)
        have hzero := le_antisymm (hs.trans hz.ge) (mul_nonneg (P.nonneg u v) (survival_nonneg Ps v))
        rw [← hz, zero_mul, zero_mul, ← mul_assoc, hzero, zero_mul]
      · field_simp

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [LinearOrder I]

def risk (p : Ω → ℝ) (hits : Ω → Finset I) : ℝ :=
  ∑ x, if (hits x).Nonempty then p x else 0

def pinMass (p : Ω → ℝ) (hits : Ω → Finset I) (i : I) : ℝ :=
  ∑ x, if i ∈ hits x then p x else 0

def firstMass (p : Ω → ℝ) (hits : Ω → Finset I) (i : I) : ℝ :=
  ∑ x, if i ∈ hits x ∧ ∀ j ∈ hits x, i ≤ j then p x else 0

theorem first_partition (p : Ω → ℝ) (hits : Ω → Finset I) :
    ∑ i, firstMass p hits i = risk p hits := by
  unfold firstMass risk
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  split
  next h =>
    let a := (hits x).min' h
    have ha : a ∈ hits x := min'_mem _ _
    have hle : ∀ j ∈ hits x, a ≤ j := fun j hj => min'_le _ _ hj
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ⟨ha, hle⟩]
    intro i _ hi
    exact ite_eq_right fun he => hi (le_antisymm (he.2 a ha) (hle i he.1))
  next h =>
    exact sum_eq_zero fun i _ => ite_eq_right fun he => h ⟨i, he.1⟩

theorem pin_bounds {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hits : Ω → Finset I) (i : I) :
    0 ≤ firstMass p hits i ∧ firstMass p hits i ≤ pinMass p hits i ∧
      pinMass p hits i ≤ risk p hits := by
  refine ⟨sum_nonneg fun x _ => ?_, sum_le_sum fun x _ => ?_, sum_le_sum fun x _ => ?_⟩
  · split; exacts [hp x, le_rfl]
  · split
    next h => rw [ite_eq_left h.1]
    next => split; exacts [hp x, le_rfl]
  · split
    next h => rw [ite_eq_left (show (hits x).Nonempty from ⟨i, h⟩)]
    next => split; exacts [hp x, le_rfl]

/-- A zero pin contributes zero for any value of `z i`; its conditional
probability need not be estimated. -/
def upperRisk (p : Ω → ℝ) (hits : Ω → Finset I) (z : I → ℝ) (a : ℝ) : ℝ :=
  min 1 (∑ i, pinMass p hits i * min 1 (z i + a))

/-- Error is paid on each *pin*, not on a conditional first-hit probability
bounded away from zero. The budget also allows the empty cell list. -/
theorem relative_pinning {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hits : Ω → Finset I) (z : I → ℝ) {a η : ℝ} (ha : 0 ≤ a)
    (hbudget : (Fintype.card I : ℝ) * (2 * a) ≤ η)
    (hz : ∀ i, 0 < pinMass p hits i → |z i - firstMass p hits i / pinMass p hits i| ≤ a) :
    risk p hits ≤ upperRisk p hits z a ∧ upperRisk p hits z a ≤ (1 + η) * risk p hits := by
  have hr : 0 ≤ risk p hits := sum_nonneg fun x _ => by split; exacts [hp x, le_rfl]
  have hr1 : risk p hits ≤ 1 := by
    rw [← hp1]
    exact sum_le_sum fun x _ => by split; exacts [le_rfl, hp x]
  have step (i : I) : firstMass p hits i ≤ pinMass p hits i * min 1 (z i + a) ∧
      pinMass p hits i * min 1 (z i + a) ≤ firstMass p hits i + 2 * a * risk p hits := by
    obtain ⟨hf, hb, hb'⟩ := pin_bounds hp hits i
    rcases (hf.trans hb).eq_or_lt with he | hpos
    · have hf0 := le_antisymm (hb.trans he.ge) hf
      rw [← he, hf0, zero_mul, zero_add]
      exact ⟨le_rfl, by positivity⟩
    have herr := abs_le.mp (hz i hpos)
    have hc : firstMass p hits i / pinMass p hits i ≤ min 1 (z i + a) := by
      exact le_min ((div_le_iff₀ hpos).mpr (by simpa using hb)) (by linarith)
    refine ⟨by rw [mul_comm]; exact (div_le_iff₀ hpos).mp hc, ?_⟩
    have hu : min 1 (z i + a) - 2 * a ≤ firstMass p hits i / pinMass p hits i := by
      linarith [min_le_right (1 : ℝ) (z i + a)]
    linarith [(le_div_iff₀ hpos).mp hu, mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 * a by positivity)]
  constructor
  · refine le_min hr1 ?_
    rw [← first_partition]
    exact sum_le_sum fun i _ => (step i).1
  · refine (min_le_right _ _).trans ((sum_le_sum fun i _ => (step i).2).trans ?_)
    rw [sum_add_distrib, first_partition, sum_const, card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hbudget hr]

def price (η : ℝ) (n : ℕ) (u : ℝ) : ℝ := min 1 ((1 + η) ^ n * u)

/-- One factor per remaining transition absorbs the child estimator's relative
slack. No consistency among the numerical estimates at different nodes is assumed. -/
theorem price_dominates {η u : ℝ} (hη : 0 ≤ η) (n : ℕ) (P r U : S → ℝ)
    (hP : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1) (hu : ∑ s, P s * r s ≤ u)
    (hU : ∀ s, 0 < P s → U s ≤ (1 + η) * r s) :
    ∑ s, P s * price η n (U s) ≤ price η (n + 1) u := by
  apply le_min
  · refine le_trans (b := ∑ s, P s) (sum_le_sum fun s _ => ?_) hP1.le
    exact mul_le_of_le_one_right (hP s) (min_le_left _ _)
  calc
    _ ≤ ∑ s, (1 + η) ^ (n + 1) * (P s * r s) := by
      apply sum_le_sum
      intro s _
      rcases (hP s).eq_or_lt with he | hpos
      · simp [← he]
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (hU s hpos) (by positivity))) hpos.le).trans_eq ?_
      rw [pow_succ]
      ring
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem growth_budget {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    (1 - (n : ℝ) * η) * (1 + η) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc, mul_right_comm _ ((1 + η) ^ n)]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg η)]

/-- The exponent at the root plus one more relative estimation factor fits the
requested tolerance, including a horizon of length zero. -/
theorem root_price {ε ρ u : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (T : ℕ)
    (hlo : ρ ≤ u) (hhi : u ≤ (1 + ε / (2 * ((T : ℝ) + 1))) * ρ) :
    ρ ≤ price (ε / (2 * ((T : ℝ) + 1))) T u ∧
    price (ε / (2 * ((T : ℝ) + 1))) T u ≤ (1 + ε) * ρ := by
  let η := ε / (2 * ((T : ℝ) + 1))
  have hη : 0 ≤ η := by unfold η; positivity
  have hg := growth_budget hη (T + 1)
  rw [Nat.cast_succ, show ((T : ℝ) + 1) * η = ε / 2 by unfold η; field_simp] at hg
  have hg' : (1 + η) ^ (T + 1) ≤ 1 + ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - ε / 2 by linarith)
    exact hg.trans (by nlinarith)
  constructor
  · exact le_min hρ1 (hlo.trans (le_mul_of_one_le_left (hρ.trans hlo)
      (one_le_pow₀ (show 1 ≤ 1 + η by linarith))))
  · refine (min_le_right _ _).trans ?_
    calc
      _ ≤ (1 + η) ^ T * ((1 + η) * ρ) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ _ := by rw [← mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right hg' hρ

theorem price_leaf (η : ℝ) (bad : Bool) :
    price η 0 (if bad then 1 else 0) = if bad then 1 else 0 := by
  cases bad <;> simp [price]

/-- Strict descent below the cap only needs the supported children. -/
theorem supported_child (P C : S → ℝ) (hP : ∀ s, 0 ≤ P s)
    (hP1 : ∑ s, P s = 1) {u : ℝ} (h : ∑ s, P s * C s ≤ u) (hu : u < 1) :
    ∃ s, 0 < P s ∧ C s < 1 := by
  by_contra hnone
  have hle : ∑ s, P s ≤ ∑ s, P s * C s := by
    apply sum_le_sum
    intro s _
    rcases (hP s).eq_or_lt with he | hp
    · simp [← he]
    exact le_mul_of_one_le_right hp.le (not_lt.mp fun hc => hnone ⟨s, hp, hc⟩)
  exact hu.not_ge (hP1.ge.trans (hle.trans h))

end
end MarkovAvoidance
