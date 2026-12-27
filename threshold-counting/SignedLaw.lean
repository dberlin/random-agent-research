module

public import Basic

@[expose] public section

/-!
# Signed conditional estimates of a finite joint law

The intermediate vectors need not be laws, even before mixing: a failed guard
contributes no mass. Accuracy is tested on all events, not just on atoms.
The constructions use finite sums and field operations and run over `ℚ`.
-/

namespace ThresholdCounting.SignedLaw
open Finset

variable {R Ω : Type} [Field R] [LinearOrder R]

/-- The event characterization of TV when both vectors are probability laws. -/
def Close (v p : Ω → R) (ε : R) : Prop :=
  ∀ s : Finset Ω, |(∑ y ∈ s, v y) - ∑ y ∈ s, p y| ≤ ε

section Guard
variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq Ω]

/-- Retain successful trials and project their answers, without renormalizing. -/
def guarded (w : X → R) (f : X → K) (ok : K → Bool) (out : K → Ω) (y : Ω) : R :=
  ∑ x, if ok (f x) ∧ out (f x) = y then w x else 0

omit [LinearOrder R] in
private lemma guarded_mass (w : X → R) (f : X → K) (ok : K → Bool) (out : K → Ω)
    (s : Finset Ω) :
    ∑ y ∈ s, guarded w f ok out y =
      ∑ x, if ok (f x) && decide (out (f x) ∈ s) then w x else 0 := by
  unfold guarded
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  cases ok (f x) <;> simp

/-- The empirical trials and the exact distribution can have different sample
spaces. The only input guarantee is the Boolean-event bound on joint answers. -/
theorem guarded_error (w : X → R) (p : Y → R) (f : X → K) (g : Y → K)
    (ok : K → Bool) (out : K → Ω) {δ : R}
    (h : ∀ event : K → Bool,
      |(∑ x, if event (f x) then w x else 0) - ∑ y, if event (g y) then p y else 0| ≤ δ) :
    Close (guarded w f ok out) (guarded p g ok out) δ := by
  intro s
  rw [guarded_mass, guarded_mass]
  exact h fun k => ok k && decide (out k ∈ s)

end Guard

variable [Fintype Ω] [IsStrictOrderedRing R]

/-- Clip negative coordinates and divide by the total retained mass. -/
def repair (v : Ω → R) : Ω → R :=
  let z := ∑ y, max (v y) 0
  fun y => max (v y) 0 / z

/-- The full event certifies positive mass. For the upper bound after clipping,
use only the nonnegative part of each event. After scaling, one side of the
bound survives directly and the other follows from the complementary event. -/
theorem repair_spec {v p : Ω → R} {ε : R} (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (h : Close v p ε) (he : ε < 1) :
    0 < ∑ y, v y ∧ 0 < ∑ y, max (v y) 0 ∧
    (∀ y, 0 ≤ repair v y) ∧ (∑ y, repair v y = 1) ∧ Close (repair v) p ε := by
  classical
  let z := ∑ y, max (v y) 0
  have hv : 0 < ∑ y, v y := by linarith only [mass, (abs_le.mp (h univ)).1, he]
  have hz : 0 < z := hv.trans_le (sum_le_sum fun y _ => le_max_left _ _)
  have total : ∑ y, repair v y = 1 := by
    simp only [repair, ← sum_div]
    exact div_self hz.ne'
  refine ⟨hv, hz, fun y => div_nonneg (le_max_right _ _) hz.le, total, ?_⟩
  intro s
  have hs := (sum_add_sum_compl s (repair v)).trans total
  have hp' := (sum_add_sum_compl s p).trans mass
  rcases le_total z 1 with small | large
  · have lower (t : Finset Ω) : -ε ≤ (∑ y ∈ t, repair v y) - ∑ y ∈ t, p y := by
      refine (abs_le.mp (h t)).1.trans (sub_le_sub ?_ le_rfl)
      exact sum_le_sum fun y _ => (le_max_left _ _).trans (le_div_self (le_max_right _ _) hz small)
    exact abs_le.mpr ⟨lower s, by linarith only [hs, hp', lower sᶜ]⟩
  · have upper (t : Finset Ω) : (∑ y ∈ t, repair v y) - ∑ y ∈ t, p y ≤ ε := by
      let u := t.filter fun y => 0 ≤ v y
      have hclip : ∑ y ∈ t, max (v y) 0 = ∑ y ∈ u, v y := by
        unfold u
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        split
        · exact max_eq_left ‹_›
        · exact max_eq_right (le_of_not_ge ‹_›)
      have hle : ∑ y ∈ t, repair v y ≤ ∑ y ∈ u, v y := by
        rw [← hclip]
        exact sum_le_sum fun y _ => div_le_self (le_max_right _ _) large
      have hsub : ∑ y ∈ u, p y ≤ ∑ y ∈ t, p y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => hp y
      exact (sub_le_sub hle hsub).trans (abs_le.mp (h u)).2
    exact abs_le.mpr ⟨by linarith only [hs, hp', upper sᶜ], upper s⟩

section Conditional
variable {T : Type} [Fintype T] {A : T → Type} [∀ t, Fintype (A t)]

/-- `t` indexes a signed term, `a` its conditioning assignment. Even the sign
may depend on the assignment. -/
def mixture (w : ∀ t, A t → R) (neg : ∀ t, A t → Bool)
    (v : ∀ t, A t → Ω → R) (y : Ω) : R :=
  ∑ t, ∑ a, (if neg t a then -w t a else w t a) * v t a y

omit [Fintype Ω] [LinearOrder R] [IsStrictOrderedRing R] in
private lemma mixture_mass (w : ∀ t, A t → R) (neg : ∀ t, A t → Bool)
    (v : ∀ t, A t → Ω → R) (s : Finset Ω) :
    ∑ y ∈ s, mixture w neg v y =
      ∑ t, ∑ a, (if neg t a then -w t a else w t a) * ∑ y ∈ s, v t a y := by
  unfold mixture
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

omit [Fintype Ω] in
/-- Before normalization the error is `Aδ`, where `A` counts signed terms,
not assignments or outputs. No estimate is needed on a null assignment. -/
theorem mixture_error (w : ∀ t, A t → R) (neg : ∀ t, A t → Bool)
    {v q : ∀ t, A t → Ω → R} {δ : R} (hw : ∀ t a, 0 ≤ w t a)
    (total : ∀ t, ∑ a, w t a = 1) (h : ∀ t a, 0 < w t a → Close (v t a) (q t a) δ) :
    Close (mixture w neg v) (mixture w neg q) (Fintype.card T * δ) := by
  intro s
  rw [mixture_mass, mixture_mass, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : T, δ := by
      refine sum_le_sum fun t _ => ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a, w t a * δ := by
          refine sum_le_sum fun a _ => ?_
          rcases (hw t a).eq_or_lt with e | pos
          · simp [← e]
          rw [← mul_sub, abs_mul]
          have hs : |if neg t a then -w t a else w t a| = w t a := by
            split <;> simp [abs_of_nonneg (hw t a)]
          rw [hs]
          exact mul_le_mul_of_nonneg_left (h t a pos s) (hw t a)
        _ = δ := by rw [← sum_mul, total, one_mul]
    _ = _ := by simp

/-- Executable in particular for rational conditional vectors and weights. -/
def estimate (w : ∀ t, A t → R) (neg : ∀ t, A t → Bool)
    (v : ∀ t, A t → Ω → R) : Ω → R := repair (mixture w neg v)

/-- Given the exact signed decomposition of the target law, conditional event
estimates produce one probability vector good for every output event. -/
theorem estimate_spec (w : ∀ t, A t → R) (neg : ∀ t, A t → Bool)
    {v q : ∀ t, A t → Ω → R} {p : Ω → R} {δ : R}
    (hw : ∀ t a, 0 ≤ w t a) (total : ∀ t, ∑ a, w t a = 1)
    (h : ∀ t a, 0 < w t a → Close (v t a) (q t a) δ)
    (decomp : mixture w neg q = p) (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (small : Fintype.card T * δ < 1) :
    (∀ y, 0 ≤ estimate w neg v y) ∧ (∑ y, estimate w neg v y = 1) ∧
    Close (estimate w neg v) p (Fintype.card T * δ) := by
  have bound := mixture_error w neg hw total h
  rw [decomp] at bound
  exact (repair_spec hp mass bound small).2.2

end Conditional

/-- One term for each independent subset and Boolean pattern on it. -/
theorem term_count {I : Type} [Fintype I] (J : I → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] :
    Fintype.card (Σ i, J i → Bool) = ∑ i, 2 ^ Fintype.card (J i) := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool]

end ThresholdCounting.SignedLaw
