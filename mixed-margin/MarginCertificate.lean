module

public import MarginBudget
public import MarginEnvelope
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace MixedMargin.Certificate

open Budget Envelope Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A cap on the retained correction and its cost including discarded indices. -/
structure Side (E : Finset ι) (u z : ι → ℝ) (x : ℝ) : Prop where
  pos : ∀ i, 0 < u i
  norm : mean univ (fun i => (u i)⁻¹ ^ 2) = 1
  nonneg : ∀ i, 0 ≤ z i
  cap : ∀ i ∈ Eᶜ, z i ≤ u i
  cost : mean E (fun i => u i ^ 2) + mean Eᶜ (fun i => z i ^ 2) ≤ x

variable {x : ℝ} {E : Finset ι} {J : Finset κ} {u z : ι → ℝ} {v t : κ → ℝ}

/-- Delete exactly the columns whose projection length exceeds the cap. -/
theorem discard (hv : ∀ j, 0 < v j) (hn : mean univ (fun j => (v j)⁻¹ ^ 2) = 1)
    (ht : ∀ j, 0 ≤ t j) (hcost : mean univ (fun j => t j ^ 2) ≤ x) :
    Side (univ.filter fun j => v j < t j) v t x := by
  let B := univ.filter fun j => v j < t j
  refine ⟨hv, hn, ht, ?_, ?_⟩
  · intro j hj
    exact le_of_not_gt fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, h⟩)
  · have h : mean B (fun j => v j ^ 2) ≤ mean B (fun j => t j ^ 2) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun j hj => pow_le_pow_left₀ (hv j).le (mem_filter.mp hj).2.le _
    refine (add_le_add h (le_refl _)).trans ?_
    unfold mean at *
    rw [← add_div, sum_add_sum_compl]
    exact hcost

variable [Nonempty ι] [Nonempty κ]

theorem retained (a : Side E u z x) (hx : x < 1) :
    Bounds x (fraction E) (mean E (fun i => u i ^ 2)) (mean Eᶜ u) (mean Eᶜ z) := by
  have h : 0 ≤ mean Eᶜ (fun i => z i ^ 2) :=
    div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact oneSide E u z a.pos (fun i _ => a.nonneg i) a.norm hx
    (le_trans (le_add_of_nonneg_right h) a.cost) (le_sub_iff_add_le'.mpr a.cost)

/-- In the uniform case there is no loss from the inverse-square moment. -/
theorem uniform (a : Side E (fun _ => 1) z x) (hx : x < 1) :
    (1 - x) ^ 2 ≤ mean Eᶜ (fun _ => 1) ^ 2 - mean Eᶜ z ^ 2 := by
  have h := retained a hx
  have he : mean E (fun _ => (1 : ℝ) ^ 2) = fraction E := by simp [mean, fraction]
  have hg : mean Eᶜ (fun _ => 1) = 1 - fraction E := by
    apply eq_sub_of_add_eq
    simp only [mean, fraction, sum_const, nsmul_eq_mul, mul_one, ← add_div]
    rw [add_comm, ← Nat.cast_add, card_add_card_compl]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hb := h.c_le
  have hk := h.correction
  rw [he] at hb hk
  rw [hg]
  nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx.le)]

/-- Area-normalized pairing of an arbitrary sign-compatible matrix, with the
restriction to the retained rectangle performed inside the proof. -/
theorem area (a : Side E u z x) (b : Side J v t x) (hx : x < 1)
    (P : ι → κ → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hl : ∀ i ∈ Eᶜ, ∀ j ∈ Jᶜ, u i * v j - z i * t j ≤ P i j) :
    R2 x ≤ (∑ i, ∑ j, P i j) / ((Fintype.card ι : ℝ) * Fintype.card κ) := by
  have A := retained a hx
  have B := retained b hx
  refine (two_sides hx A.c_nonneg A.c_le A.b_lt A.spent A.h_nonneg A.leverage A.correction
    B.c_nonneg B.c_le B.b_lt B.spent B.h_nonneg B.leverage B.correction).trans ?_
  refine (pairing Eᶜ Jᶜ u z v t P hl).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (sum_le_sum (s := Eᶜ) (fun i _ => sum_le_sum_of_subset_of_nonneg
    (subset_univ Jᶜ) (fun j _ _ => hp i j))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ Eᶜ)
    (fun i _ _ => sum_nonneg fun j _ => hp i j)

/-- `C` is the projected part of the scaled witness, in units of √(mn). -/
def entry (J : Finset κ) (w u : ι → ℝ) (v : κ → ℝ) (M C : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  if j ∈ J then 0 else w i * (u i * v j * M i j - C i j)

/-- The same witness works simultaneously against all unit-margin matrices.
Nonnegativity is needed on rescaled rows too, not only on the retained block. -/
theorem witness (a : Side E u z x) (b : Side J v t x) (hx : x < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (he : ∀ i ∈ Eᶜ, w i = 1)
    (hz : ∀ i, z i ≤ u i) (S M C X : ι → κ → ℝ) (hs : ∀ i j, |S i j| = 1)
    (hM : ∀ i j, 1 ≤ S i j * M i j)
    (hc : ∀ i j, |C i j| ≤ z i * t j) (hm : ∀ i j, 1 ≤ S i j * X i j) :
    R2 x ≤ (∑ i, ∑ j, X i j * entry J w u v M C i j) /
      ((Fintype.card ι : ℝ) * Fintype.card κ) := by
  have step (i : ι) (j : κ) (hj : j ∈ Jᶜ) :
      w i * (u i * v j - z i * t j) ≤ X i j * entry J w u v M C i j := by
    have hs2 : S i j * S i j = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
    have hd : S i j * C i j ≤ z i * t j := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]
      exact hc i j
    have hn := mul_le_mul (hz i) (b.cap j hj) (b.nonneg j) (a.pos i).le
    have hp := mul_le_mul_of_nonneg_left (hM i j) (mul_nonneg (a.pos i).le (b.pos j).le)
    rw [mul_one] at hp
    rw [entry, ite_eq_right (mem_compl.mp hj)]
    calc
      _ ≤ w i * (u i * v j * (S i j * M i j) - S i j * C i j) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hp hd) (hw i)
      _ ≤ S i j * X i j * (w i * (u i * v j * (S i j * M i j) - S i j * C i j)) :=
        le_mul_of_one_le_left (mul_nonneg (hw i) (sub_nonneg.mpr (hd.trans (hn.trans hp)))) (hm i j)
      _ = _ := by linear_combination X i j * w i * (u i * v j * M i j - C i j) * hs2
  refine area a b hx (fun i j => X i j * entry J w u v M C i j) ?_ ?_
  · intro i j
    by_cases hj : j ∈ J
    · simp [entry, hj]
    have h := mem_compl.mpr hj
    exact (mul_nonneg (hw i) (sub_nonneg.mpr
      (mul_le_mul (hz i) (b.cap j h) (b.nonneg j) (a.pos i).le))).trans (step i j h)
  · intro i hi j hj
    simpa only [he i hi, one_mul] using step i j hj

end

end MixedMargin.Certificate
