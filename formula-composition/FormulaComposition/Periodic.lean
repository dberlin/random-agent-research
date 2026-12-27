module

public import FormulaComposition.PhaseTail
public import FormulaComposition.RawPhase
public import FormulaComposition.PeriodicExpansion
public import FormulaComposition.Composition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Periodic

open Real Finset

variable {k u m : ℕ} [NeZero m]

noncomputable def budget (c : ℝ) (m k u : ℕ) := c *
  max (kappa m ^ 2 * (k : ℝ) ^ 2) (kappa m * (k : ℝ) ^ 2 * blockScale k u)

def Hard (A : Finset (ZMod m)) (γ L : ℝ) (R : Tables k (Bits u)) : Prop :=
  ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
    let ψ := fun x => f.eval (flatten x)
    |overlap (fun x => boolInd (ψ x)) (centered A R)| ≤ γ ∧
    expUnif (fun x => boolInd (ψ x == value A R x)) ≤
      max (density A) (1 - density A) + 3 * γ

omit [NeZero m] in
private theorem hard_of_centered {L γ : ℝ} (hL : 0 ≤ L) (A : Finset (ZMod m))
    (R : Tables k (Bits u))
    (h : ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
      |overlap (fun x => boolInd (f.eval (flatten x))) (centered A R)| ≤ γ) :
    Hard A γ L R := by
  have hc := h (.const true) (by simpa [RawFormula.leaves] using hL)
  simp only [RawFormula.eval, boolInd, ite_true, overlap, one_mul] at hc
  intro f hf
  let ψ := fun x => boolInd (f.eval (flatten x))
  let b := max (density A) (1 - density A)
  have hid (x) : boolInd (f.eval (flatten x) == value A R x) ≤
      b + (-1) * centered A R x + 2 * (ψ x * centered A R x) := by
    have h₁ : density A ≤ b := le_max_left _ _
    have h₂ : 1 - density A ≤ b := le_max_right _ _
    unfold centered ψ
    cases f.eval (flatten x) <;> cases value A R x <;> norm_num [boolInd] <;> linarith
  refine ⟨h f hf, (expUnif_mono hid).trans ?_⟩
  rw [expUnif_add, expUnif_add, expUnif_const, expUnif_mul, expUnif_mul 2]
  have hh : expUnif (fun x => ψ x * centered A R x) ≤ γ := (abs_le.mp (h f hf)).2
  change _ ≤ b + 3 * γ
  linarith [(abs_le.mp hc).1]

omit [NeZero m] in
private theorem size_identity {C : ℝ} (hC : 0 < C) (hm : 2 ≤ m) (hk : 1 ≤ k) (u : ℕ) :
    compositionSize C (kappa m * k) (compositionScale k u k (kappa m * k)) =
      budget (1 / (6 * 4096 ^ 2 * C ^ 2)) m k u := by
  have hp := (kappa_bounds hm).1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold compositionSize compositionScale budget
  rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

private theorem periodic_fixed {γ C : ℝ} (hγ : 0 < γ) (hC : 1 ≤ C)
    (ha : ApproxAt (γ / 2) C) (hm : 2 ≤ m) (A : Finset (ZMod m)) (hA : A.Nonempty)
    (hk : 1 ≤ k) (hu : 4 ≤ u) (hv : C ≤ kappa m * k / 4096)
    (he : exp (-(kappa m * k) / 1024) * A.card ≤ γ / 2) :
    prob (fun R : Tables k (Bits u) =>
      ¬ Hard A γ (budget (1 / (6 * 4096 ^ 2 * C ^ 2)) m k u) R) ≤
      m * exp (-(k : ℝ) * 2 ^ u / 64) := by
  let v := kappa m * k
  let τ := exp (-v / 512)
  have hτ : 0 ≤ τ := (exp_pos _).le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hN : 16 ≤ Fintype.card (Bits u) := by
    simpa [Bits] using (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
  have hcard : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  have hκ := kappa_bounds hm
  have hq : 0 ≤ kappa m * k := by linarith
  have hC0 : 0 < C := by linarith
  have hs : 0 ≤ budget (1 / (6 * 4096 ^ 2 * C ^ 2)) m k u := by
    unfold budget; exact mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
  have herror : γ / 2 + exp (v / 4096) * (A.card * τ) ≤ γ := by
    unfold τ
    rw [← mul_assoc, mul_right_comm, ← exp_add]
    have h : exp (v / 4096 + -v / 512) ≤ exp (-v / 1024) := exp_le_exp.mpr (by
      unfold v; linarith)
    have hh := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg A.card)).trans he
    linarith
  have htail (w : (Fin k → Bits u) → ℝ) (hw : ∀ x, |w x| = 1) :
      prob (fun R => A.card * τ < |overlap w (centered A R)|) ≤
        m * exp (-(k : ℝ) * 2 ^ u / 32) := by
    let I := univ.erase (0 : ZMod m)
    let P (j : ZMod m) (R : Tables k (Bits u)) :=
      τ ≤ |overlap w (fun x => (coeff A j * wave (ZMod.stdAddChar j) R x).re)|
    have hf (j) (hj : j ∈ I) : prob (P j) ≤ exp (-(k : ℝ) * 2 ^ u / 32) := by
      rw [← hcard]
      exact phase_tail hκ.1.le hκ.2 (by linarith) hN (unit_root _) (separated_root hm j
        (mem_erase.mp hj).1) (coeff_norm A j) w hw
    refine le_trans (prob_mono ?_) ((prob_union I P _ hf).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ I)) (exp_pos _).le))
    intro R hbad
    by_contra hgood
    apply hbad.not_ge
    exact centered_test A hA R w hτ fun j hj => le_of_not_gt fun hh =>
      hgood ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hh.le⟩
  have hraw : prob (fun R => ∃ T : Finset (Coord k u), (T.card : ℝ) ≤ v / 4096 ∧
      A.card * τ < |overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (centered A R)|) ≤
      m * exp (-(k : ℝ) * 2 ^ u / 32) := by
    have hh := envelope_tail (k := k) hN
    rw [hcard] at hh
    refine le_trans (prob_mono ?_) (hh.trans ?_)
    · rintro R ⟨T, hT, hfail⟩
      by_contra hgood
      apply hfail.not_ge
      apply centered_test _ hA _ _ hτ
      intro j hj
      exact raw_phase (unit_root j) (separated_root hm _ hj) hκ.1.le hκ.2 (coeff_norm A j)
        R (le_of_not_gt hgood) T (by unfold v at hT; linarith)
    · refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hm')
      exact exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ k * 2 ^ u by positivity])
  have h := weighted_composition ha (by positivity) hC hk (by omega) (Nat.cast_nonneg k)
    hv (Nat.cast_nonneg m) (by positivity) herror boolInd (.inr rfl) (centered A)
    (fun R => expUnif_le_const (centered_bound A R)) htail hraw
  rw [size_identity hC0 hm hk] at h
  refine le_trans (prob_mono ?_) h
  intro R hbad
  by_contra hgood
  exact hbad (hard_of_centered hs A R fun f hf => le_of_not_gt fun hh => hgood ⟨f, hf, hh⟩)

/-- Theorem 2, including varying composite moduli. A singleton support
(in particular MOD) does not pay the logarithmic threshold in m. -/
theorem periodic_predicates (wang : Wang) (γ : ℝ) (hγ : 0 < γ) (huγ : γ ≤ 1 / 2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (u k m : ℕ) [NeZero m], 4 ≤ u → 2 ≤ m →
      ∀ A : Finset (ZMod m), A.Nonempty →
        (K * logb 2 (2 * m) ≤ kappa m * k ∨ (A.card = 1 ∧ K ≤ kappa m * k)) →
        prob (fun R : Tables k (Bits u) => ¬ Hard A γ (budget c m k u) R) ≤
          m * exp (-(k : ℝ) * 2 ^ u / 64) := by
  obtain ⟨C, hC, ha⟩ := wang (γ / 2) (by positivity) (by linarith)
  have hC0 : 0 < C := by linarith
  let K := 4096 * (C + 1 / γ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1 / (6 * 4096 ^ 2 * C ^ 2), K, by positivity, hK, ?_⟩
  intro u k m _ hu hm A hA h
  let v := kappa m * k
  have hγ' : 0 < 1 / γ := by positivity
  have hv : K ≤ v ∧ log A.card ≤ v / 2048 := by
    rcases h with h | ⟨h₁, h₂⟩
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hm0 : (0 : ℝ) < m := by linarith
      have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
      have hlog := log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 2 * m by linarith)
      have hb : 1 ≤ logb 2 (2 * m) := (le_div_iff₀ h₂).mpr (by simpa using hlog)
      have hc : log A.card ≤ logb 2 (2 * m) := by
        have hc' : (A.card : ℝ) ≤ m := Nat.cast_le.mpr (by simpa using card_le_univ A)
        refine (log_le_log (Nat.cast_pos.mpr (card_pos.mpr hA))
          (show (A.card : ℝ) ≤ 2 * m by linarith)).trans ?_
        rw [logb, le_div_iff₀ h₂]
        exact mul_le_of_le_one_right (by linarith)
          (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      have hK' : 2048 ≤ K := by unfold K; linarith
      refine ⟨(le_mul_of_one_le_right hK.le hb).trans h, ?_⟩
      unfold v
      linarith [mul_le_mul_of_nonneg_right hK' (show 0 ≤ logb 2 (2 * m) by linarith)]
    · refine ⟨h₂, ?_⟩
      rw [h₁, Nat.cast_one, log_one]; exact div_nonneg (hK.le.trans h₂) (by norm_num)
  have hvK : 4096 * (C + 1 / γ) ≤ kappa m * k := hv.1
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hvK
    exact hK.not_ge hvK
  refine periodic_fixed hγ hC ha hm A hA hk hu (by linarith) ?_
  have hA' : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hx : exp (-v / 2048) ≤ γ / 2 := by
    rw [show -v / 2048 = -(v / 2048) by ring, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have hh : 2 / γ ≤ v / 2048 := by
      rw [show 2 / γ = 2 * (1 / γ) by ring]
      unfold v; linarith
    linarith [(div_le_iff₀ hγ).mp hh, mul_le_mul_of_nonneg_left (add_one_le_exp (v / 2048)) hγ.le]
  refine le_trans ?_ hx
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne' hA'.ne',
    log_exp, log_exp]
  change -v / 1024 + log A.card ≤ -v / 2048
  linarith [hv.2]

end FormulaComposition.Periodic
