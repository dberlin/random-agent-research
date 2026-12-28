module

public import LookupGeneralWidth
public import MonotoneLookup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The shortest-address table estimate with the manuscript's actual denominator.
The dyadic scale is internal; neither the length nor the row count is rounded up. -/
@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

private theorem rounding_loss {m r k C R n t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hk : 0 < k) (mc : m ≤ C*n) (rc : r ≤ R*t) (lo : k ≤ t) (hi : t ≤ k+1) :
    m*r ≤ k*(m*r/t) + C*R*n := by
  have ht := hk.trans_le lo
  have rate : m*r/t ≤ C*R*n := by
    rw [div_le_iff₀ ht]
    exact (mul_le_mul mc rc hr (hm.trans mc)).trans_eq (by ring)
  calc
    _ = t * (m*r/t) := by field_simp
    _ ≤ (k+1) * (m*r/t) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add le_rfl rate

private theorem dyadic_log {n : ℕ} (hn : 0 < n) :
    let k := Nat.log 2 n
    (k : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n ≤ (k : ℝ) + 1 := by
  intro k
  have lo : (2 : ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hi : (n : ℝ) ≤ 2^(k+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have a := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) lo
  have b := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hi
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at a b
  exact ⟨a, by simpa only [Nat.cast_add, Nat.cast_one] using b⟩

/-- One cutoff for every number of rows up to `C*n` and every output width
up to `R*log₂ n`. In particular no lower bound on either quantity is needed. -/
theorem binaryLookup_at_length (C R : ℕ) (hR : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {m : ℕ} {D : Type} {I : Type*} [Fintype I],
      m ≤ C*n → (Fintype.card I : ℝ) ≤ R * Real.logb 2 n →
      ∀ (pos : Fin (Nat.clog 2 m) → D) (word : Fin m → I → Bool),
        let B := binaryLookupBudget (Nat.log 2 n) m (Fintype.card I)
        Fits (univ.image (binaryTable pos word)) B ∧
        (B : ℝ) ≤ m * (Fintype.card I : ℝ) / Real.logb 2 n + ε*n := by
  let A := (2*R)*(48*(2*C)+60)
  obtain ⟨z,hz⟩ := exists_nat_gt (((C:ℝ)*R + A)/ε)
  let K := 2*C + 2^(2*(z+12)+4) + 2
  refine ⟨2^K, ?_⟩
  intro n hn m D I inst hm hr pos word
  let k := Nat.log 2 n
  have big : K ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have kn : 1 < k := (Nat.le_add_left 2 _).trans big
  have ck : 2*C ≤ k := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 2).trans big)
  have lg := clog_small (z+12) (k := k) (by unfold K at big; omega)
  rw [Nat.add_mul] at lg
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have low : 2^k ≤ n := Nat.pow_log_le_self 2 np.ne'
  have high : n ≤ 2^k*2 := by rw [← pow_succ]; exact (Nat.lt_pow_succ_log_self (by decide) n).le
  have m' : m ≤ 2*C*2^k := hm.trans ((Nat.mul_le_mul_left C high).trans_eq (by ring))
  obtain ⟨lo,hi⟩ := dyadic_log np
  have r' : Fintype.card I ≤ 2*R*k := by
    have k1 : (1:ℝ) < k := by exact_mod_cast kn
    have a : Real.logb 2 n ≤ 2*(k:ℝ) := hi.trans (by change (k:ℝ)+1 ≤ _; linarith)
    have b := hr.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg R))
    have c : (Fintype.card I : ℝ) ≤ 2*R*(k:ℝ) := b.trans_eq (by ring)
    exact_mod_cast c
  obtain ⟨fit,bound⟩ := binaryLookup_general_width kn ck (by omega : 1 ≤ 2*R) (by omega) m' r' pos word
  refine ⟨fit, ?_⟩
  have prod := rounding_loss (Nat.cast_nonneg m) (Nat.cast_nonneg (Fintype.card I))
    (by positivity : 0 < (k:ℝ)) (by exact_mod_cast hm : (m:ℝ) ≤ C*(n:ℝ)) hr lo hi
  have j1 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) kn
  have scaled : (C:ℝ)*R + A*(Nat.clog 2 k:ℝ) ≤ k*ε := by
    calc
      _ ≤ ((C:ℝ)*R + A)*(Nat.clog 2 k:ℝ) := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) (by exact_mod_cast j1)) le_rfl
      _ ≤ ((z:ℝ)*ε)*(Nat.clog 2 k:ℝ) := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hz).le (by positivity)
      _ = ((z * Nat.clog 2 k : ℕ):ℝ)*ε := by rw [Nat.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hε.le
  have bp : k * binaryLookupBudget k m (Fintype.card I) ≤ m * Fintype.card I + A * Nat.clog 2 k * n :=
    bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ low) _)
  have br := (Nat.cast_le (α := ℝ)).mpr bp
  push_cast at br
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
  refine br.trans ((add_le_add prod le_rfl).trans ?_)
  rw [mul_add (k:ℝ), ← mul_assoc (k:ℝ) ε, add_assoc, ← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right scaled (by positivity))

/-- The monotone companion also holds uniformly at every sufficiently large length. -/
theorem monotone_at_length (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {m N : ℕ} {D : Type}, m ≤ C*n → N ≤ C*n →
      ∀ (pos : Fin (Nat.clog 2 m) → D) (f : Fin m → Fin N), Monotone f →
        let B := monotoneBudget (Nat.log 2 n) m N
        Fits (univ.image (binaryTable pos (fun i (j : Fin (Nat.clog 2 N)) => (f i).val.testBit j.val))) B ∧
          (B : ℝ) ≤ ε*n := by
  obtain ⟨K,hK⟩ := monotone_eventually (2*C) hε
  refine ⟨2^K, ?_⟩
  intro n hn m N D hm hN pos f hf
  let k := Nat.log 2 n
  have high : n ≤ 2^k*2 := by rw [← pow_succ]; exact (Nat.lt_pow_succ_log_self (by decide) n).le
  have scale : C*n ≤ 2*C*2^k := (Nat.mul_le_mul_left C high).trans_eq (by ring)
  obtain ⟨fit,cost⟩ := hK k (Nat.le_log_of_pow_le (by decide) hn) (hm.trans scale) (hN.trans scale) pos f hf
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have low : 2^k ≤ n := Nat.pow_log_le_self 2 np.ne'
  exact ⟨fit, cost.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast low) hε.le)⟩

#print axioms monotone_at_length
#print axioms binaryLookup_at_length
end Multi.Lookup
end
