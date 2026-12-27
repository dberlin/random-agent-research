module

public import Thm6S_Anti

/-!
# Theorem 12: anticoncentration for a family of coordinates

`Thm12.anti_fam` is the variant of `Thm6S.anti_main` in which the event is
that finitely many *linear functionals* `X sel` of the derivative form vanish,
and the Fourier sum ranges only over the characters of that family.  This is
what makes the polar-kernel bound of Theorem 12 usable when the number of
coordinates of the full form is far larger than the number of samples.

`Thm12.abs_sum_ev_le'` is `Thm6S.abs_sum_ev_le` for an arbitrary form in place
of the character form `Ac c`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

variable {d : ℕ}

section Fam

variable {k w' : ℕ} {Λ : Type} [Fintype Λ] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Factorization over entries** of the signed count of an exact good set,
for an arbitrary form. -/
theorem abs_sum_ev_le' (lt : Λ → Vec d) (G : Finset Λ) (Act Γ : Finset (Fin w')) (hΓ : Γ ⊆ Act)
    (A : Form d k) :
    |∑ sel : Fin w' → Fin k → Λ, (if evG G Act Γ sel then (1 : ℝ) else 0) *
        sgn (∑ i ∈ Act, A (fun j => lt (sel i j)))| ≤
      ((G.card : ℝ) ^ k * |bias (nu lt G) A|) ^ Γ.card *
        ((Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k) ^ (Act.card - Γ.card) *
        ((Fintype.card Λ : ℝ) ^ k) ^ (w' - Act.card) := by
  set H : Fin w' → (Fin k → Λ) → ℝ := fun i μ =>
    if i ∈ Act then (if (goodR G μ ↔ i ∈ Γ) then sgn (A (fun j => lt (μ j))) else 0) else 1
    with hH
  have hpt : ∀ sel : Fin w' → Fin k → Λ, (if evG G Act Γ sel then (1 : ℝ) else 0) *
      sgn (∑ i ∈ Act, A (fun j => lt (sel i j))) = ∏ i, H i (sel i) := by
    intro sel
    have e1 : (if evG G Act Γ sel then (1 : ℝ) else 0) =
        ∏ i ∈ Act, (if (goodR G (sel i) ↔ i ∈ Γ) then (1 : ℝ) else 0) := by
      by_cases h : evG G Act Γ sel
      · simp only [h, ↓reduceIte]
        exact (prod_eq_one fun i hi => by simp only [h i hi, ↓reduceIte]).symm
      · simp only [h, ↓reduceIte]
        obtain ⟨i, hi, hn⟩ : ∃ i ∈ Act, ¬ (goodR G (sel i) ↔ i ∈ Γ) := by
          by_contra hc
          exact h fun i hi => by_contra fun hn => hc ⟨i, hi, hn⟩
        exact (prod_eq_zero hi (by simp only [hn, ↓reduceIte])).symm
    have e2 : sgn (∑ i ∈ Act, A (fun j => lt (sel i j))) =
        ∏ i ∈ Act, sgn (A (fun j => lt (sel i j))) := sgn_sum _ _
    rw [e1, e2, ← prod_mul_distrib, ← prod_subset (subset_univ Act)
      (fun i _ hi => by simp only [hH, hi, ↓reduceIte])]
    refine prod_congr rfl fun i hi => ?_
    simp only [hH, hi, ↓reduceIte]
    split_ifs <;> simp
  simp only [hpt]
  rw [← Fintype.prod_sum H]
  rw [abs_prod]
  have hb : ∀ i, |∑ μ, H i μ| ≤ (if i ∈ Γ then (G.card : ℝ) ^ k * |bias (nu lt G) A| else
      if i ∈ Act then (Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k
      else (Fintype.card Λ : ℝ) ^ k) := by
    intro i
    by_cases hiΓ : i ∈ Γ
    · have hiA : i ∈ Act := hΓ hiΓ
      simp only [hiΓ, ↓reduceIte, hH, hiA, iff_true]
      rw [sum_goodR lt G (fun μ => sgn (A μ))]
      unfold bias avg
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have hGk : (0 : ℝ) ≤ (G.card : ℝ) ^ k := by positivity
      rcases eq_or_lt_of_le hGk with h0 | hpos
      · rw [← h0]
        have : (Fintype.card (Fin k → G)) = 0 := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; exact_mod_cast h0.symm
        rw [Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp this)]
        simp
      · push_cast
        rw [abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    · by_cases hiA : i ∈ Act
      · simp only [hiΓ, ↓reduceIte, hH, hiA, iff_false]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ μ : Fin k → Λ, |if ¬goodR G μ then sgn (A fun j => lt (μ j)) else 0| =
            1 - (if goodR G μ then (1 : ℝ) else 0) := by
          intro μ
          by_cases hg : goodR G μ <;> simp [hg, abs_sgn]
        simp only [this, sum_sub_distrib, card_goodR, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      · simp only [hiΓ, ↓reduceIte, hH, hiA, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rw [abs_of_nonneg (by positivity)]
  calc ∏ i, |∑ μ, H i μ|
      ≤ ∏ i, (if i ∈ Γ then (G.card : ℝ) ^ k * |bias (nu lt G) A| else
          if i ∈ Act then (Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k
          else (Fintype.card Λ : ℝ) ^ k) :=
        prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hb i)
    _ = _ := prod_three Γ Act hΓ _ _ _

/-- **Anticoncentration for a family of coordinates.**  `X sel` is a tuple of
`ZMod 2`-valued coordinates of the choice `sel` whose characters are given by
the forms `cb c`. -/
theorem anti_fam (lt : Λ → Vec d) (G : Finset Λ) (hG : G.Nonempty) (Act : Finset (Fin w'))
    (X : (Fin w' → Fin k → Λ) → κ → ZMod 2) (cb : (κ → ZMod 2) → Form d k) (z : κ → ZMod 2)
    (hcomb : ∀ (c : κ → ZMod 2) (sel : Fin w' → Fin k → Λ),
      c ⬝ᵥ X sel = ∑ i ∈ Act, cb c (fun j => lt (sel i j)))
    (Sb : ℝ)
    (hS : ∀ g : ℕ, Act.card ≤ 2 * g → (∑ c : κ → ZMod 2, |bias (nu lt G) (cb c)| ^ g) ≤ Sb) :
    ((univ.filter fun sel : Fin w' → Fin k → Λ => X sel = z).card : ℝ) ≤
      (Fintype.card Λ : ℝ) ^ (k * w') *
        (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ k) ^ (Act.card / 2) +
          Sb / 2 ^ Fintype.card κ) := by
  set L : ℝ := (Fintype.card Λ : ℝ) ^ k with hL
  set a : ℝ := (G.card : ℝ) ^ k with ha
  have hΛpos : (0 : ℝ) < Fintype.card Λ := by
    obtain ⟨g, -⟩ := hG
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨g⟩
  have hGle : (G.card : ℝ) ≤ Fintype.card Λ := by exact_mod_cast card_le_univ G
  have haL : a ≤ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hGle k
  have ha0 : 0 ≤ a := by positivity
  have hLpos : 0 < L := by positivity
  set q : ℝ := 1 - ((G.card : ℝ) / Fintype.card Λ) ^ k with hq
  have hqL : L - a = L * q := by
    rw [hq, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ hLpos.ne']
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hGle hΛpos.le)
  have hq1 : q ≤ 1 := by
    rw [hq]; have : (0 : ℝ) ≤ ((G.card : ℝ) / Fintype.card Λ) ^ k := by positivity
    linarith
  set NΓ : Finset (Fin w') → ℝ := fun Γ =>
    a ^ Γ.card * (L - a) ^ (Act.card - Γ.card) * L ^ (w' - Act.card) with hNΓ
  have hcountΓ : ∀ Γ ⊆ Act, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
      evG G Act Γ sel).card : ℝ) ≤ NΓ Γ := by
    intro Γ hΓ
    have := abs_sum_ev_le' lt G Act Γ hΓ (fun _ : Fin k → Vec d => (0 : ZMod 2))
    have hb1 : |bias (nu lt G) (fun _ : Fin k → Vec d => (0 : ZMod 2))| ≤ 1 :=
      abs_bias_le_one _ _
    simp only [sum_const_zero, sgn_zero, mul_one] at this
    rw [card_filter]
    push_cast
    refine (le_abs_self _).trans (this.trans ?_)
    simp only [hNΓ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ?_
    · exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · exact pow_nonneg (by linarith) _
    · positivity
  have hfourΓ : ∀ Γ ⊆ Act, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
      evG G Act Γ sel ∧ X sel = z).card : ℝ) ≤
        (∑ c : κ → ZMod 2, |bias (nu lt G) (cb c)| ^ Γ.card) / 2 ^ Fintype.card κ * NΓ Γ := by
    intro Γ hΓ
    refine (count_le_fourier (Ω := Fin w' → Fin k → Λ) (fun sel => evG G Act Γ sel) X z).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    have h2 := abs_sum_ev_le' lt G Act Γ hΓ (cb c)
    simp only [hcomb c]
    refine h2.trans (le_of_eq ?_)
    simp only [hNΓ]
    rw [mul_pow]
    ring
  have hpart : ((univ.filter fun sel : Fin w' → Fin k → Λ => X sel = z).card : ℝ) =
      ∑ Γ ∈ Act.powerset, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ X sel = z).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun sel => Act.filter fun i => goodR G (sel i))
      (t := Act.powerset) (fun sel _ => mem_powerset.mpr (filter_subset _ _))]
    push_cast
    refine sum_congr rfl fun Γ hΓ => ?_
    congr 2
    ext sel
    simp only [mem_filter, mem_univ, true_and]
    rw [evG_iff G Act Γ (mem_powerset.mp hΓ)]
    tauto
  have hsumN : ∑ Γ ∈ Act.powerset, NΓ Γ = L ^ w' := by
    simp only [hNΓ]
    rw [← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, ← pow_add,
      Nat.add_sub_cancel' (by simpa using card_le_univ Act)]
  have hsmall : ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card), NΓ Γ ≤
      L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
    have hterm : ∀ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
        NΓ Γ ≤ L ^ w' * q ^ (Act.card / 2) := by
      intro Γ hΓ
      have hc := (mem_filter.mp hΓ).2
      have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
      have hle : Γ.card ≤ Act.card := card_le_card hsub
      simp only [hNΓ]
      rw [hqL]
      have hw : Γ.card + (Act.card - Γ.card) + (w' - Act.card) = w' := by
        have := card_le_univ Act
        rw [Fintype.card_fin] at this
        omega
      calc a ^ Γ.card * (L * q) ^ (Act.card - Γ.card) * L ^ (w' - Act.card)
          ≤ L ^ Γ.card * (L * q) ^ (Act.card - Γ.card) * L ^ (w' - Act.card) := by
            gcongr
        _ = L ^ (Γ.card + (Act.card - Γ.card) + (w' - Act.card)) * q ^ (Act.card - Γ.card) := by
            rw [mul_pow, pow_add, pow_add]; ring
        _ = L ^ w' * q ^ (Act.card - Γ.card) := by rw [hw]
        _ ≤ L ^ w' * q ^ (Act.card / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by positivity)
    calc ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card), NΓ Γ
        ≤ ∑ _Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
            L ^ w' * q ^ (Act.card / 2) := sum_le_sum hterm
      _ ≤ ∑ _Γ ∈ Act.powerset, L ^ w' * q ^ (Act.card / 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
          rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  have hNnn : ∀ Γ ∈ Act.powerset, 0 ≤ NΓ Γ := by
    intro Γ _
    simp only [hNΓ, hqL]
    have : 0 ≤ L * q := mul_nonneg hLpos.le hq0
    positivity
  have hSnn : 0 ≤ Sb := by
    have := hS Act.card (by omega)
    exact le_trans (sum_nonneg fun c _ => by positivity) this
  rw [hpart, ← sum_filter_add_sum_filter_not Act.powerset (fun Γ => 2 * Γ.card < Act.card)]
  have hbig : ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
      ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ X sel = z).card : ℝ) ≤
      Sb / 2 ^ Fintype.card κ * L ^ w' := by
    calc ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
          ((univ.filter fun sel : Fin w' → Fin k → Λ =>
            evG G Act Γ sel ∧ X sel = z).card : ℝ)
        ≤ ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
            Sb / 2 ^ Fintype.card κ * NΓ Γ := by
          refine sum_le_sum fun Γ hΓ => ?_
          have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
          have hc : Act.card ≤ 2 * Γ.card := by have := (mem_filter.mp hΓ).2; omega
          refine (hfourΓ Γ hsub).trans ?_
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hS _ hc) (by positivity))
            (hNnn Γ (mem_powerset.mpr hsub))
      _ ≤ ∑ Γ ∈ Act.powerset, Sb / 2 ^ Fintype.card κ * NΓ Γ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ hΓ _ =>
            mul_nonneg (by positivity) (hNnn Γ hΓ)
      _ = Sb / 2 ^ Fintype.card κ * L ^ w' := by
          rw [← mul_sum, hsumN]
  have hsmall' : ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
      ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ X sel = z).card : ℝ) ≤
      L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
    refine le_trans (sum_le_sum fun Γ hΓ => ?_) hsmall
    have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
    refine le_trans ?_ (hcountΓ Γ hsub)
    exact_mod_cast card_le_card (fun sel hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1)
  have hLw : (Fintype.card Λ : ℝ) ^ (k * w') = L ^ w' := by rw [hL, pow_mul]
  rw [hLw]
  linarith

end Fam

end Thm12

end

end SelectiveLookup
