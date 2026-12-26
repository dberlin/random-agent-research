module

public import AffineEntropy

/-! The finite Rényi variational formula below order one, in bits. -/

@[expose] public section

namespace AffineMemory

open Finset

variable {X : Type*} [Fintype X] {F Q R : X → ℝ} {a : ℝ}

noncomputable def renyiAffinity (a : ℝ) (F Q : X → ℝ) : ℝ :=
  ∑ x, F x ^ a * Q x ^ (1 - a)

/-- Exactly the comparison laws for which both KL terms in (2) are finite. -/
structure RenyiFeasible (F Q R : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ R x
  sum_eq_one : ∑ x, R x = 1
  support : ∀ x, 0 < R x → 0 < F x ∧ 0 < Q x

private theorem renyiWeight_pos_iff (ha : 0 < a) (hb : a < 1) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 < u ^ a * v ^ (1 - a) ↔ 0 < u ∧ 0 < v := by
  rcases hu.eq_or_lt with hz | hu
  · simp [← hz, Real.zero_rpow ha.ne']
  rcases hv.eq_or_lt with hz | hv
  · simp [← hz, Real.zero_rpow (sub_pos.mpr hb).ne']
  exact iff_of_true (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)) ⟨hu, hv⟩

theorem renyiAffinity_pos_iff (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) :
    0 < renyiAffinity a F Q ↔ ∃ x, 0 < F x ∧ 0 < Q x := by
  unfold renyiAffinity
  rw [sum_pos_iff_of_nonneg (fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hf x) _) (Real.rpow_nonneg (hq x) _))]
  simp only [mem_univ, true_and, renyiWeight_pos_iff ha hb (hf _) (hq _)]

/-- The infinite case of (2): zero affinity and an empty feasible set.
No real value is assigned to the divergence here. -/
theorem renyi_disjoint (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) (hd : ¬ ∃ x, 0 < F x ∧ 0 < Q x) :
    renyiAffinity a F Q = 0 ∧ ¬ ∃ R, RenyiFeasible F Q R := by
  constructor
  · exact le_antisymm (not_lt.mp (mt (renyiAffinity_pos_iff ha hb hf hq).mp hd))
      (sum_nonneg fun x _ =>
        mul_nonneg (Real.rpow_nonneg (hf x) _) (Real.rpow_nonneg (hq x) _))
  · rintro ⟨R, hr⟩
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (hr.sum_eq_one.trans_ne one_ne_zero)
    exact hd ⟨x, hr.support x ((hr.nonneg x).lt_of_ne hx.symm)⟩

/-- Normalized geometric mixture, used only for positive affinity. -/
noncomputable def renyiTilt (a : ℝ) (F Q : X → ℝ) (x : X) : ℝ :=
  F x ^ a * Q x ^ (1 - a) / renyiAffinity a F Q

theorem renyiTilt_pos_iff (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) (hz : 0 < renyiAffinity a F Q) (x : X) :
    0 < renyiTilt a F Q x ↔ 0 < F x ∧ 0 < Q x := by
  rw [renyiTilt, div_pos_iff_of_pos_right hz, renyiWeight_pos_iff ha hb (hf x) (hq x)]

theorem renyiTilt_feasible (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) (hz : 0 < renyiAffinity a F Q) :
    RenyiFeasible F Q (renyiTilt a F Q) where
  nonneg x := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (hf x) _) (Real.rpow_nonneg (hq x) _)) hz.le
  sum_eq_one := by
    unfold renyiTilt
    rw [← sum_div]
    exact div_self hz.ne'
  support x := (renyiTilt_pos_iff ha hb hf hq hz x).mp

/-- Exact excess over the Rényi divergence for every feasible comparison law. -/
theorem renyi_variational_gap (hb : a < 1) (hz : 0 < renyiAffinity a F Q)
    (hr : RenyiFeasible F Q R) :
    a / (1 - a) * finiteKL R F + finiteKL R Q =
      (Real.log (renyiAffinity a F Q) / Real.log 2) / (a - 1) +
        (1 + a / (1 - a)) * finiteKL R (renyiTilt a F Q) := by
  have hkl : finiteKL R (renyiTilt a F Q) =
      a * finiteKL R F + (1 - a) * finiteKL R Q + Real.log (renyiAffinity a F Q) / Real.log 2 := by
    unfold finiteKL
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
    congr 1
    calc
      _ = ∑ x, (a * (R x * Real.log (R x / F x)) +
          (1 - a) * (R x * Real.log (R x / Q x)) + R x * Real.log (renyiAffinity a F Q)) := by
        refine sum_congr rfl fun x _ => ?_
        rcases (hr.nonneg x).eq_or_lt with hx | hx
        · simp [← hx]
        obtain ⟨hf, hq⟩ := hr.support x hx
        have hf' := Real.rpow_pos_of_pos hf a
        have hq' := Real.rpow_pos_of_pos hq (1 - a)
        have hw := mul_pos hf' hq'
        rw [renyiTilt, Real.log_div hx.ne' (div_pos hw hz).ne', Real.log_div hw.ne' hz.ne',
          Real.log_mul hf'.ne' hq'.ne', Real.log_rpow hf, Real.log_rpow hq,
          Real.log_div hx.ne' hf.ne', Real.log_div hx.ne' hq.ne']
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul,
          hr.sum_eq_one, one_mul]
  rw [hkl, show a - 1 = -(1 - a) by ring, div_neg]
  have h := (sub_pos.mpr hb).ne'
  field_simp
  ring

/-- The explicit minimizer attains the log-affinity value in bits. -/
theorem renyiTilt_attains (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) (hz : 0 < renyiAffinity a F Q) :
    a / (1 - a) * finiteKL (renyiTilt a F Q) F + finiteKL (renyiTilt a F Q) Q =
      (Real.log (renyiAffinity a F Q) / Real.log 2) / (a - 1) := by
  have ht := renyiTilt_feasible ha hb hf hq hz
  have hself : finiteKL (renyiTilt a F Q) (renyiTilt a F Q) = 0 := by
    unfold finiteKL
    rw [sum_eq_zero, zero_div]
    intro x _
    rcases (ht.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [div_self hx.ne', Real.log_one, mul_zero]
  rw [renyi_variational_gap hb hz ht, hself, mul_zero, add_zero]

/-- Equation (2) for `0 < a < 1` and positive affinity. The minimum is taken
only over laws supported on the intersection of the two supports. -/
theorem renyi_variational (ha : 0 < a) (hb : a < 1)
    (hf : ∀ x, 0 ≤ F x) (hq : ∀ x, 0 ≤ Q x) (hz : 0 < renyiAffinity a F Q) :
    IsLeast ((fun R => a / (1 - a) * finiteKL R F + finiteKL R Q) ''
      {R | RenyiFeasible F Q R}) ((Real.log (renyiAffinity a F Q) / Real.log 2) / (a - 1)) := by
  have ht := renyiTilt_feasible ha hb hf hq hz
  refine ⟨⟨renyiTilt a F Q, ht, renyiTilt_attains ha hb hf hq hz⟩, ?_⟩
  rintro _ ⟨R, hr, rfl⟩
  change RenyiFeasible F Q R at hr
  change _ ≤ a / (1 - a) * finiteKL R F + finiteKL R Q
  rw [renyi_variational_gap hb hz hr]
  refine le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one
    (div_nonneg ha.le (sub_pos.mpr hb).le)) ?_)
  exact finiteKL_nonneg hr.nonneg hr.sum_eq_one ht.nonneg ht.sum_eq_one
    (fun x hx => (renyiTilt_pos_iff ha hb hf hq hz x).mpr (hr.support x hx))

end AffineMemory

end
