module

public import Mathlib

/-! Uniform fixed-size sets cover their ground set within a logarithmic
factor of the counting lower bound. No independence of point coverage is
needed: the next set is chosen against the current uncovered remainder. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Real
noncomputable section

variable {α β : Type} [DecidableEq α] [Fintype β] [Nonempty β]

omit [Nonempty β] in
private theorem mass (f : β → Finset α) (r : Finset α) :
    (∑ i, ((r ∩ f i).card : ℝ)) = ∑ x ∈ r, ∑ i, if x ∈ f i then (1 : ℝ) else 0 := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

private theorem greedy_step (s : Finset α) (f : β → Finset α) {k : ℕ} (hs : 0 < s.card)
    (hsub : ∀ i, f i ⊆ s) (hk : ∀ i, (f i).card = k)
    (ht : ∀ x ∈ s, ∀ y ∈ s, ∃ e : Equiv.Perm β, ∀ i, x ∈ f i ↔ y ∈ f (e i))
    (r : Finset α) (hr : r ⊆ s) :
    ∃ i, ((r \ f i).card : ℝ) ≤ r.card * exp (-(k : ℝ) / s.card) := by
  obtain ⟨z,hz⟩ := card_pos.mp hs
  let A := ∑ i, if z ∈ f i then (1 : ℝ) else 0
  have eq (t : Finset α) (h : t ⊆ s) :
      (∑ i, ((t ∩ f i).card : ℝ)) = t.card * A := by
    rw [mass f]
    have ha (x : α) (hx : x ∈ t) : (∑ i, if x ∈ f i then (1 : ℝ) else 0) = A := by
      obtain ⟨e,he⟩ := ht x (h hx) z hz
      unfold A
      rw [← Equiv.sum_comp e (fun i => if z ∈ f i then (1 : ℝ) else 0)]
      exact sum_congr rfl fun i _ => by simp only [he i]
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul]
  have he := eq s (Subset.refl _)
  have full (i : β) : s ∩ f i = f i := inter_eq_right.mpr (hsub i)
  simp only [full, hk, sum_const, card_univ, nsmul_eq_mul] at he
  have hs' : 0 < (s.card : ℝ) := by positivity
  have ha : A = Fintype.card β * ((k : ℝ) / s.card) := by
    rw [← mul_div_assoc, eq_div_iff hs'.ne', he, mul_comm]
  have hh : (∑ _i : β, (r.card : ℝ) * ((k : ℝ) / s.card)) ≤ ∑ i, ((r ∩ f i).card : ℝ) := by
    rw [eq r hr, ha, sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le univ_nonempty hh
  refine ⟨i, ?_⟩
  have hcard : ((r \ f i).card : ℝ) + (r ∩ f i).card = r.card := by
    exact_mod_cast card_sdiff_add_card_inter r (f i)
  have hbase : 1 - (k : ℝ) / s.card ≤ exp (-(k : ℝ) / s.card) := by
    simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(k : ℝ) / s.card)
  linarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) r.card)]

def budget (v k : ℕ) : ℕ := ⌈(v : ℝ) / k * (1 + log v)⌉₊

theorem greedy_cover (s : Finset α) (f : β → Finset α) {k : ℕ} (hk0 : 0 < k)
    (hsub : ∀ i, f i ⊆ s) (hk : ∀ i, (f i).card = k)
    (ht : ∀ x ∈ s, ∀ y ∈ s, ∃ e : Equiv.Perm β, ∀ i, x ∈ f i ↔ y ∈ f (e i)) :
    ∃ g : Fin (budget s.card k) → β, ∀ x ∈ s, ∃ j, x ∈ f (g j) := by
  have hs : 0 < s.card := by
    let i := Classical.arbitrary β
    exact lt_of_lt_of_le (by rwa [hk i]) (card_le_card (hsub i))
  let p := -(k : ℝ) / s.card
  have go (t : ℕ) : ∃ (g : Fin t → β) (r : Finset α), r ⊆ s ∧
      (∀ x ∈ s, x ∉ r → ∃ j, x ∈ f (g j)) ∧ (r.card : ℝ) ≤ s.card * exp (t * p) := by
    induction t with
    | zero => exact ⟨Fin.elim0, s, Subset.refl _, fun _ hx hn => (hn hx).elim, by simp⟩
    | succ t ih =>
      obtain ⟨g,r,hr,hcov,hb⟩ := ih
      obtain ⟨i,hi⟩ := greedy_step s f hs hsub hk ht r hr
      refine ⟨Fin.cons i g, r \ f i, sdiff_subset.trans hr, ?_, ?_⟩
      · intro x hx hn
        by_cases hm : x ∈ f i
        · exact ⟨0, by simpa using hm⟩
        · obtain ⟨j,hj⟩ := hcov x hx fun hh => hn (mem_sdiff.mpr ⟨hh,hm⟩)
          exact ⟨j.succ, by simpa using hj⟩
      · rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
        exact hi.trans (mul_le_mul_of_nonneg_right hb (exp_pos p).le)
  obtain ⟨g,r,_,hcov,hb⟩ := go (budget s.card k)
  have hv : 0 < (s.card : ℝ) := by positivity
  have he : (budget s.card k : ℝ) * p ≤ -(1 + log s.card) := by
    apply le_trans (mul_le_mul_of_nonpos_right (Nat.le_ceil ((s.card : ℝ) / k * (1 + log s.card)))
      (show p ≤ 0 by unfold p; exact div_nonpos_of_nonpos_of_nonneg (by simp) hv.le))
    unfold p
    exact le_of_eq (by field_simp)
  have hem : (r.card : ℝ) < 1 := by
    apply lt_of_le_of_lt hb
    rw [← Real.exp_log hv, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hh : r.card < 1 := by exact_mod_cast hem
  have hr : r = ∅ := card_eq_zero.mp (by omega)
  exact ⟨g, fun x hx => hcov x hx (by simp [hr])⟩

end
end SelectiveLookup.Feedback
