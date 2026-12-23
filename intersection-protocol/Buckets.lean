import Mathlib

/-! A deterministic alternative to the sign sketch of Lemma 13. Each coordinate
is assigned one bucket per row, with few common buckets for every pair. The
exact exponential moment of agreement gives the code by greedy extension. -/
namespace IntersectionProtocol.Buckets
open Finset
variable {m w : ℕ}

def common (u v : Fin m → Fin w) := (univ.filter fun r => u r = v r).card

theorem moment (v : Fin m → Fin w) : ∑ u, 2^common u v = (w+1)^m := by
  let f := fun (r : Fin m) (j : Fin w) => 1 + if j = v r then 1 else 0
  have hf (r) : (∑ j, f r j) = w+1 := by simp [f, sum_add_distrib]
  have hp (u : Fin m → Fin w) : (∏ r, f r (u r)) = 2 ^ common u v := by
    calc _ = ∏ r, (2 : ℕ)^(if u r = v r then (1 : ℕ) else 0) := by
            apply prod_congr rfl
            intro r _
            by_cases h : u r = v r <;> simp [f, h]
      _ = _ := by rw [prod_pow_eq_pow_sum]; simp [common]
  simp_rw [← hp]
  rw [← Fintype.prod_sum (κ := fun _ => Fin w) f]
  simp [hf]

theorem power (hw : 0 < w) : (w+1)^w ≤ 4*w^w := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have h : (((w : ℝ)+1)/w)^w ≤ 4 := by
    calc _ = (1/(w : ℝ) + 1)^w := by congr 1; field_simp; ring
      _ ≤ Real.exp (1/(w : ℝ))^w := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

variable {ι : Type*}

theorem extend (I : Finset ι) (L w : ℕ) (size : I.card ≤ 2^L) (hw : 0 < w)
    (a : ι → Fin (w*(L+1)) → Fin w) :
    ∃ u, ∀ i ∈ I, common u (a i) ≤ 4*(L+1) := by
  let m := w*(L+1)
  have budget : I.card * (w+1)^m < w^m * 2^(4*(L+1)) := by
    have h1 : (w+1)^m ≤ 4^(L+1)*w^m := by
      unfold m
      rw [pow_mul, pow_mul w, ← mul_pow]
      exact Nat.pow_le_pow_left (power hw) _
    calc _ ≤ 2^(L+1) * (4^(L+1)*w^m) := Nat.mul_le_mul
              (size.trans (Nat.pow_le_pow_right (by decide) (by omega))) h1
      _ = w^m * (2*4)^(L+1) := by rw [mul_pow]; ring
      _ < w^m * (2^4)^(L+1) := Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [pow_mul 2]
  by_contra! bad
  have h : ∑ _u : Fin m → Fin w, (2 : ℕ)^(4*(L+1)) ≤
      ∑ u : Fin m → Fin w, ∑ i ∈ I, 2^common u (a i) := by
    apply sum_le_sum
    intro u _
    obtain ⟨i, hi, h⟩ := bad u
    exact (Nat.pow_le_pow_right (by decide) h.le).trans (single_le_sum (f := fun i => 2^common u (a i))
      (fun _ _ => Nat.zero_le _) hi)
  rw [sum_comm (s := univ) (t := I)] at h
  simp only [moment, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at h
  exact not_le.mpr budget h

theorem code (I : Finset ι) (L w : ℕ) (size : I.card ≤ 2^L) (hw : 0 < w) :
    ∃ a : ι → Fin (w*(L+1)) → Fin w,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → common (a i) (a j) ≤ 4*(L+1) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ _ => ⟨0, hw⟩, by simp⟩
  | @insert i I hi ih =>
    have hsize := (card_le_card (subset_insert i I)).trans size
    obtain ⟨a, ha⟩ := ih hsize
    obtain ⟨u, hu⟩ := extend I L w hsize hw a
    refine ⟨Function.update a i u, ?_⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl | hjI <;> rcases mem_insert.mp hk with rfl | hkI
    · exact (ne rfl).elim
    · simpa [ne.symm] using hu k hkI
    · have h : common (a j) u = common u (a j) := by simp only [common, eq_comm]
      simpa [ne, h] using hu j hjI
    · have hji : j ≠ i := fun h => hi (h ▸ hjI)
      have hki : k ≠ i := fun h => hi (h ▸ hkI)
      simpa [hji, hki] using ha j hjI k hkI ne
end IntersectionProtocol.Buckets
