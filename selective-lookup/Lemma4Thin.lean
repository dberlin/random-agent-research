module

public import ExposureTails

/-! Exact-size thinning for Lemma 4. After exposure, select distinct rows by
an exponential potential. No probability of failure is charged for this step. -/

@[expose] public section
namespace SelectiveLookup.Thin
open Finset Real
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] {B : ℕ}

private def potential (z : Fin B → A → ℝ) (H : ℝ) (R : Finset (Fin B)) : ℝ :=
  ∑ a, exp ((∑ i ∈ R, z i a) / (4 * H))

private theorem cheap (T : Finset (Fin B)) (z : Fin B → A → ℝ)
    (h0 : ∀ i a, 0 ≤ z i a) (hs : ∀ a, ∑ i, z i a ≤ 2 * B)
    (hT : B ≤ 4 * T.card) (ht : 0 < T.card) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ i ∈ T, ∑ a, w a * z i a ≤ 8 * ∑ a, w a := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (card_pos.mp ht) h
  rw [sum_const, nsmul_eq_mul, sum_comm] at hlt
  refine (not_le.mpr hlt) ?_
  rw [← mul_assoc, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum, mul_comm _ (w a)]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => h0 i a)
  refine hsub.trans ((hs a).trans ?_)
  have hc : (B : ℝ) ≤ 4 * T.card := by exact_mod_cast hT
  linarith

private theorem step (z : Fin B → A → ℝ) {H : ℝ} (hH : 0 < H)
    (h0 : ∀ i a, 0 ≤ z i a) (h1 : ∀ i a, z i a ≤ H)
    (hs : ∀ a, ∑ i, z i a ≤ 2 * B) (T R : Finset (Fin B))
    (hT : B ≤ 4 * (T \ R).card) (ht : 0 < (T \ R).card) :
    ∃ i ∈ T \ R, potential z H (insert i R) ≤ potential z H R * exp (4 / H) := by
  let w := fun a => exp ((∑ i ∈ R, z i a) / (4 * H))
  obtain ⟨i,hi,hcheap⟩ := cheap (T \ R) z h0 hs hT ht w (fun _ => (exp_pos _).le)
  refine ⟨i,hi,?_⟩
  have hn := (mem_sdiff.mp hi).2
  have hy : exp (1 / 4) ≤ 1 + 1 / 2 :=
    (exp_le_exp.mpr (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2 - 1 ^ 2 / 8)).trans
      (exp_le_one_add_half (by norm_num))
  calc potential z H (insert i R)
      ≤ ∑ a, (w a + (1 / 2 / H) * (w a * z i a)) := by
        apply sum_le_sum
        intro a _
        rw [sum_insert hn, add_comm (z i a), add_div, exp_add]
        have he := exp_chord hy hH (h0 i a) (h1 i a)
        rw [show 1 / 4 * z i a / H = z i a / (4 * H) by ring] at he
        exact (mul_le_mul_of_nonneg_left he (show 0 ≤ w a from (exp_pos _).le)).trans_eq (by ring)
    _ ≤ (∑ a, w a) + (1 / 2 / H) * (8 * ∑ a, w a) := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcheap (by positivity))
    _ = (∑ a, w a) * (4 / H + 1) := by ring
    _ ≤ potential z H R * exp (4 / H) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (sum_nonneg fun _ _ => (exp_pos _).le)

/-- If half the rows are available and each column has total likelihood at
most twice the number of rows, we can keep exactly `k` with maximum column
load at most `64 k`. This includes an empty target and a singleton alphabet. -/
theorem exact_rows (T : Finset (Fin B)) (z : Fin B → A → ℝ) {H : ℝ} (hH : 0 < H)
    (h0 : ∀ i a, 0 ≤ z i a) (h1 : ∀ i a, z i a ≤ H)
    (hs : ∀ a, ∑ i, z i a ≤ 2 * B) (hT : B ≤ 2 * T.card)
    (k : ℕ) (hk : 4 * k ≤ B) (hsize : H * log (Fintype.card A) ≤ 12 * k) :
    ∃ R ⊆ T, R.card = k ∧ ∀ a, ∑ i ∈ R, z i a ≤ 64 * k := by
  have aux (n : ℕ) (hn : n ≤ k) : ∃ R ⊆ T, R.card = n ∧
      potential z H R ≤ Fintype.card A * exp (n * (4 / H)) := by
    induction n with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp [potential]⟩
    | succ n ih =>
      obtain ⟨R,hR,hr,hp⟩ := ih (by omega)
      have ha := card_sdiff_add_card_eq_card hR
      obtain ⟨i,hi,he⟩ := step z hH h0 h1 hs T R (by omega) (by omega)
      refine ⟨insert i R, insert_subset (mem_sdiff.mp hi).1 hR, by rw [card_insert_of_notMem
        (mem_sdiff.mp hi).2,hr],he.trans ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
  obtain ⟨R,hR,hr,hp⟩ := aux k le_rfl
  refine ⟨R,hR,hr,?_⟩
  intro a
  have hc : (0 : ℝ) < Fintype.card A := by
    let _ : Nonempty A := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := A)
  have he : exp ((∑ i ∈ R, z i a) / (4 * H)) ≤ potential z H R :=
    single_le_sum (f := fun u => exp ((∑ i ∈ R, z i u) / (4 * H)))
      (fun _ _ => (exp_pos _).le) (mem_univ a)
  have hl := log_le_log (exp_pos _) (he.trans hp)
  rw [log_exp, log_mul hc.ne' (exp_pos _).ne', log_exp, div_le_iff₀ (by positivity)] at hl
  rw [add_mul, mul_assoc (k : ℝ), show 4 / H * (4 * H) = 16 by field_simp; ring] at hl
  linarith

end
end SelectiveLookup.Thin
