module

public import Thm6B_Expand
public import Thm6B_Scale
public import Thm6_Tail

/-!
# Theorem 12: the two-layer random maps

`Thm12.gen_map12` produces, for a window of input weights `[W, T]`, a pair of
parity layers — an expansion `f` sending every input to `16` positions among
`v`, and `v` gates each reading `K` positions — whose output sign has mean at
most `δ` in absolute value, for *every* input of weight in the window.

Layer one is `Thm6B.stage1` (so the image has more than `12 w` positions and
the intermediate weight lies in `(8w, 16w]`), layer two is sampling with
replacement (`Thm6B.odd2`), whose mean sign is `(1 - 2 w'/v)^K`
(`Thm6B.expect_sign_odd2`); Hoeffding over the `v` independent gates
(`Thm6.hoeffding_count`) plus a union bound over the inputs of weight at
most `T` gives one map that works for all of them.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B

/-- The second layer applied to the first. -/
def mapVal {n v K : ℕ} (f : Fin n → Fin 16 → Fin v) (h : Fin v → Fin K → Fin v)
    (X : Fin n → Bool) (p : Fin v) : Bool := odd2 (h p) (z1 f X)

theorem abs_tableSign (a : Bool) : |tableSign a| = 1 := by
  cases a <;> simp [tableSign]

/-- The mean sign of one gate, for an intermediate vector of small weight. -/
theorem mean_small {v K : ℕ} (hv : 1 ≤ v) (z : Fin v → Bool) (hz : 4 * wt z ≤ v) :
    0 ≤ Finset.expect (univ : Finset (Fin K → Fin v)) (fun h => tableSign (odd2 h z)) ∧
      Finset.expect (univ : Finset (Fin K → Fin v)) (fun h => tableSign (odd2 h z)) ≤
        Real.exp (-(2 * K * wt z / v)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hx : 2 * (wt z : ℝ) / v ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hv0 (by norm_num)]
    have : (4 : ℝ) * wt z ≤ v := by exact_mod_cast hz
    linarith
  rw [expect_sign_odd2 hv]
  have hx0 : (0 : ℝ) ≤ 2 * (wt z : ℝ) / v := by positivity
  refine ⟨pow_nonneg (by linarith) _, ?_⟩
  calc (1 - 2 * (wt z : ℝ) / v) ^ K ≤ (Real.exp (-(2 * (wt z : ℝ) / v))) ^ K := by
        refine pow_le_pow_left₀ (by linarith) ?_ K
        have := Real.add_one_le_exp (-(2 * (wt z : ℝ) / v))
        linarith
    _ = Real.exp (-(2 * K * wt z / v)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- **A two-layer map with small bias on a window of weights.** -/
theorem gen_map12 (n v K T W : ℕ) (δ : ℝ) (hδ : 0 < δ) (hv1 : 1 ≤ v) (h64 : 64 * T ≤ v)
    (hW : 1 ≤ W) (hWT : W ≤ T)
    (hcond : 2 ^ 47 * ((n : ℝ) + T) * (T : ℝ) ^ 3 ≤ (v : ℝ) ^ 4)
    (hmean : Real.exp (-(16 * K * W / v)) ≤ δ / 2)
    (hunion : Real.exp T * (((n : ℝ) + T) / T) ^ T * (2 * Real.exp (-(v * δ ^ 2 / 8))) < 1) :
    ∃ (f : Fin n → Fin 16 → Fin v) (h : Fin v → Fin K → Fin v),
      ∀ X : Fin n → Bool, W ≤ wt X → wt X ≤ T →
        |(∑ p : Fin v, tableSign (mapVal f h X p)) / v| ≤ δ := by
  have hT1 : 1 ≤ T := le_trans hW hWT
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
  obtain ⟨f, hf⟩ := stage1 n v T hv1 (by omega) hcond
  have hΩne : Nonempty (Fin K → Fin v) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hCpos : (0 : ℝ) < (Fintype.card (Fin v → Fin K → Fin v) : ℝ) := by
    have : 0 < Fintype.card (Fin v → Fin K → Fin v) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => fun _ => ⟨0, by omega⟩⟩
    exact_mod_cast this
  set bad : (Fin n → Bool) → Finset (Fin v → Fin K → Fin v) := fun X =>
    univ.filter fun h => δ < |(∑ p : Fin v, tableSign (mapVal f h X p)) / v| with hbad
  have hbadcard : ∀ X : Fin n → Bool, W ≤ wt X → wt X ≤ T →
      ((bad X).card : ℝ) ≤ (Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
        (2 * Real.exp (-(v * δ ^ 2 / 8))) := by
    intro X hXW hXT
    set z := z1 f X with hz
    have himg : 12 * wt X < (img f X).card := hf X (by omega) hXT
    have hw := wt_z1_of_img f X himg
    have hzsmall : 4 * wt z ≤ v := by
      have h1 : wt z ≤ 16 * wt X := hw.2
      omega
    set g : Fin v → (Fin K → Fin v) → ℝ := fun _p h' => tableSign (odd2 h' z) with hg
    have hgb : ∀ (p : Fin v) (h' : Fin K → Fin v), |g p h'| ≤ 1 :=
      fun _p _h' => le_of_eq (abs_tableSign _)
    set m : ℝ := Finset.expect (univ : Finset (Fin K → Fin v))
      (fun h' => tableSign (odd2 h' z)) with hm
    obtain ⟨hm0, hmle⟩ := mean_small (K := K) hv1 z hzsmall
    have hmδ : m ≤ δ / 2 := by
      refine le_trans hmle (le_trans (Real.exp_le_exp.mpr ?_) hmean)
      have h8 : (8 : ℝ) * W ≤ (wt z : ℝ) := by
        have h1 : 8 * wt X < wt z := hw.1
        have : (8 : ℕ) * W ≤ wt z := by omega
        exact_mod_cast this
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      have hle : (16 : ℝ) * K * W / v ≤ 2 * K * wt z / v := by
        rw [div_le_div_iff₀ hv0 hv0]
        nlinarith [mul_nonneg (mul_nonneg hK0 hv0.le) (sub_nonneg.mpr h8)]
      linarith
    have hs : (0 : ℝ) ≤ (v : ℝ) * (δ / 2) := by positivity
    have hup := Thm6.hoeffding_count (ι := Fin v) (Ω := Fin K → Fin v) g hgb hs
    have hlo := Thm6.hoeffding_count_lower (ι := Fin v) (Ω := Fin K → Fin v) g hgb hs
    have hsumE : (∑ _p : Fin v, Finset.expect (univ : Finset (Fin K → Fin v)) (g _p)) =
        (v : ℝ) * m := by
      have he : ∀ p : Fin v, Finset.expect (univ : Finset (Fin K → Fin v)) (g p) = m :=
        fun _ => rfl
      rw [sum_congr rfl fun p _ => he p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : Real.exp (-(((v : ℝ) * (δ / 2)) ^ 2) / (2 * (Fintype.card (Fin v) : ℝ))) =
        Real.exp (-((v : ℝ) * δ ^ 2 / 8)) := by
      congr 1
      rw [Fintype.card_fin]
      field_simp
      ring
    set A : Finset (Fin v → Fin K → Fin v) := univ.filter fun h' =>
      (∑ p, Finset.expect (univ : Finset (Fin K → Fin v)) (g p)) + (v : ℝ) * (δ / 2) ≤
        ∑ p, g p (h' p) with hA
    set B : Finset (Fin v → Fin K → Fin v) := univ.filter fun h' =>
      ∑ p, g p (h' p) ≤
        (∑ p, Finset.expect (univ : Finset (Fin K → Fin v)) (g p)) - (v : ℝ) * (δ / 2) with hB
    have hsub : bad X ⊆ A ∪ B := by
      intro h' hh'
      have hlt : δ < |∑ p : Fin v, g p (h' p)| / v := by
        have h2 := (mem_filter.mp hh').2
        rwa [abs_div, abs_of_pos hv0] at h2
      have habs : (v : ℝ) * δ < |∑ p : Fin v, g p (h' p)| := by
        rw [lt_div_iff₀ hv0] at hlt
        linarith
      rw [mem_union]
      rcases le_or_gt 0 (∑ p : Fin v, g p (h' p)) with hpos | hneg
      · left
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hsumE]
        have h3 : (v : ℝ) * δ < ∑ p : Fin v, g p (h' p) := by
          rwa [abs_of_nonneg hpos] at habs
        nlinarith
      · right
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hsumE]
        have h3 : ∑ p : Fin v, g p (h' p) < -((v : ℝ) * δ) := by
          rw [abs_of_neg hneg] at habs
          linarith
        nlinarith
    have hAc : (A.card : ℝ) ≤ (Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
        Real.exp (-((v : ℝ) * δ ^ 2 / 8)) := by
      rw [← hexp]
      exact hup
    have hBc : (B.card : ℝ) ≤ (Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
        Real.exp (-((v : ℝ) * δ ^ 2 / 8)) := by
      rw [← hexp]
      exact hlo
    calc ((bad X).card : ℝ) ≤ ((A ∪ B).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast card_union_le A B
      _ ≤ (Fintype.card (Fin v → Fin K → Fin v) : ℝ) * Real.exp (-((v : ℝ) * δ ^ 2 / 8)) +
            (Fintype.card (Fin v → Fin K → Fin v) : ℝ) * Real.exp (-((v : ℝ) * δ ^ 2 / 8)) :=
          add_le_add hAc hBc
      _ = (Fintype.card (Fin v → Fin K → Fin v) : ℝ) * (2 * Real.exp (-((v : ℝ) * δ ^ 2 / 8))) := by
          ring
  -- the union bound
  set Xs : Finset (Fin n → Bool) := univ.filter fun X => W ≤ wt X ∧ wt X ≤ T with hXs
  have hXscard : (Xs.card : ℝ) ≤ Real.exp T * (((n : ℝ) + T) / T) ^ T := by
    have h1 : Xs ⊆ univ.filter fun X : Fin n → Bool => wt X ≤ T := by
      intro X hX
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hX).2.2⟩
    have h2 : ((Xs.card : ℕ) : ℝ) ≤ (((univ.filter fun X : Fin n → Bool => wt X ≤ T).card : ℕ) : ℝ) := by
      exact_mod_cast card_le_card h1
    refine h2.trans ?_
    have h3 := card_wt_le (α := Fin n) T hT1
    rwa [Fintype.card_fin] at h3
  have hlt : ((Xs.biUnion bad).card : ℝ) < (Fintype.card (Fin v → Fin K → Fin v) : ℝ) := by
    calc ((Xs.biUnion bad).card : ℝ) ≤ ∑ X ∈ Xs, ((bad X).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _X ∈ Xs, (Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
            (2 * Real.exp (-((v : ℝ) * δ ^ 2 / 8))) := by
          refine sum_le_sum fun X hX => ?_
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hX
          exact hbadcard X h1 h2
      _ = (Xs.card : ℝ) * ((Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
            (2 * Real.exp (-((v : ℝ) * δ ^ 2 / 8)))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Real.exp T * (((n : ℝ) + T) / T) ^ T) *
            ((Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
              (2 * Real.exp (-((v : ℝ) * δ ^ 2 / 8)))) := by
          refine mul_le_mul_of_nonneg_right hXscard ?_
          positivity
      _ = (Fintype.card (Fin v → Fin K → Fin v) : ℝ) *
            (Real.exp T * (((n : ℝ) + T) / T) ^ T * (2 * Real.exp (-((v : ℝ) * δ ^ 2 / 8)))) := by
          ring
      _ < (Fintype.card (Fin v → Fin K → Fin v) : ℝ) * 1 := by
          exact mul_lt_mul_of_pos_left hunion hCpos
      _ = (Fintype.card (Fin v → Fin K → Fin v) : ℝ) := by ring
  have hex : ∃ h : Fin v → Fin K → Fin v, h ∉ Xs.biUnion bad := by
    by_contra hcon
    push Not at hcon
    have : (univ : Finset (Fin v → Fin K → Fin v)) ⊆ Xs.biUnion bad := fun h _ => hcon h
    have h2 : (Fintype.card (Fin v → Fin K → Fin v) : ℝ) ≤ ((Xs.biUnion bad).card : ℝ) := by
      have := card_le_card this
      rw [card_univ] at this
      exact_mod_cast this
    linarith
  obtain ⟨h, hh⟩ := hex
  refine ⟨f, h, fun X hXW hXT => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hh (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, hXW, hXT⟩,
    mem_filter.mpr ⟨mem_univ _, hcon⟩⟩)

end Thm12

end

end SelectiveLookup
