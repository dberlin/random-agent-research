module

public import Source
import Density
import Decision
public import Upper
import Budget

@[expose] public section
namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

/-- Every nonempty fiber of `r` equations on at most `r^C` bits contains a
    truth table computed with at most `K * ⌊r / ⌊log₂ r⌋⌋` gates. -/
theorem interpolation (C d : ℕ) :
    ∃ K N : ℕ, 0 < K ∧ 4 ≤ N ∧ ∀ r n : ℕ, N ≤ r → 2^n ≤ r^C →
      ∀ P : Fin r → Table (Addr n) → Bool, (∀ i, Degree d (P i)) →
      ∀ x : Table (Addr n), ∃ y : Table (Addr n),
        Small (K * (r / Nat.log 2 r)) y ∧ ∀ i, P i y = P i x := by
  obtain ⟨K, N, hK, hN, hs⟩ := source (2*C) d
  refine ⟨K*((d+1)*2), N, by positivity, hN, ?_⟩
  intro r n hr hn P hp x
  let b := Nat.log 2 r
  have hb : 2 ≤ b := Nat.le_log_of_pow_le (by decide) (hN.trans hr)
  have hn' : n ≤ 2*C*b := by
    have h := hn.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le C)
    rw [← pow_mul] at h
    have h' : n ≤ (b+1)*C := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    exact h'.trans ((Nat.mul_le_mul_right C (show b+1 ≤ 2*b by omega)).trans_eq (by ring))
  have hrb : b ≤ r := Nat.log_le_self 2 r
  have hq : 1 ≤ r / b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by simpa)
  let a := (d+1)*(r/b+1)
  have hbig : d*r + r ≤ a*b := by
    have hlt : r < (r/b+1)*b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp (by omega)
    unfold a
    rw [mul_assoc, ← add_one_mul]
    exact Nat.mul_le_mul_left _ hlt.le
  obtain ⟨R, _, _, A, hw, hf⟩ := hs r n hr hn' a (show r ≤ a*b by omega)
  have he : 1 / (2:ℝ)^(a*b) < 1 / (2:ℝ)^(d*r) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega : d*r < a*b))
  obtain ⟨z, hz⟩ := hit hf he P hp x
  refine ⟨A z, Run.mono (hw z) ?_, hz⟩
  rw [mul_assoc K, mul_assoc (d+1)]
  exact Nat.mul_le_mul_left K (Nat.mul_le_mul_left (d+1) (show r/b+1 ≤ 2*(r/b) by omega))

private theorem log_window {C s : ℕ} (hs : 0 < s) (hl : 6*C+4 ≤ Nat.log 2 s) :
    C * Nat.log 2 s ≤ s := by
  let k := Nat.log 2 s / 2
  have h₁ : 3*C ≤ k := by unfold k; omega
  have h₂ : Nat.log 2 s ≤ 3*k := by unfold k; omega
  calc
    _ ≤ C * (3*k) := Nat.mul_le_mul_left _ h₂
    _ = 3*C*k := by ring
    _ ≤ 2^k * 2^k := Nat.mul_le_mul (h₁.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    _ ≤ 2^Nat.log 2 s := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ ≤ s := Nat.pow_log_le_self _ hs.ne'

/-- Worst-case depth for finite randomized mixtures of adaptive, bounded-degree
    GF(2) queries, with error at most one third on each individual truth table. -/
theorem adaptive_mcsp (C d : ℕ) (hd : 1 ≤ d) :
    ∃ K N : ℕ, 0 < K ∧ 4 ≤ N ∧ ∀ s n : ℕ, N ≤ s → n ≤ C * Nat.log 2 s →
      16*s*Nat.log 2 s + 3 ≤ 2^n →
      ParityDecides (n := n) s (16*s*Nat.log 2 s + 2) ∧
      Decides (n := n) s d (16*s*Nat.log 2 s + 2) ∧
      ∀ q, Decides (n := n) s d q → s * Nat.log 2 s ≤ K*q := by
  obtain ⟨K, N, hK, hN, h⟩ := source C d
  refine ⟨4*K, N+2^(6*C+2*K+8), by positivity, hN.trans (Nat.le_add_right _ _), ?_⟩
  intro s n hs hn hm
  have hsN : N ≤ s := (Nat.le_add_right _ _).trans hs
  have hl : 6*C+2*K+8 ≤ Nat.log 2 s :=
    Nat.le_log_of_pow_le (by decide) ((Nat.le_add_left _ _).trans hs)
  have hls := Nat.log_le_self 2 s
  have hn' := hn.trans (log_window (by omega) (by omega))
  have hcount := count_small (hN.trans hsN) hn'
  have upper := decision_upper hcount
  refine ⟨upper, upper.decides hd, ?_⟩
  intro q hq
  let a := s / K
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hs' : s ≤ 2*K*a := by
    have hlt : s < (a+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
    exact hlt.le.trans ((Nat.mul_le_mul_right K (show a+1 ≤ 2*a by omega)).trans_eq (by ring))
  have hsa : s ≤ a * Nat.log 2 s := by
    rw [mul_comm]
    exact hs'.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨R, _, _, A, hw, hf⟩ := h s n hsN hn a hsa
  have hw' (z : R) : Small s (A z) := Run.mono (hw z) (Nat.mul_div_le s K)
  have hrare : (univ.filter (fun x : Table (Addr n) => Small s x)).card * 8 ≤ 2^(2^n) := by
    refine (Nat.mul_le_mul_right 8 hcount).trans ?_
    exact (pow_add 2 (16*s*Nat.log 2 s) 3).symm.le.trans (Nat.pow_le_pow_right (by decide) hm)
  have hdepth : a * Nat.log 2 s ≤ q+3 := by
    by_contra! hbad
    refine decision_lower hf hw' hrare (q := q) ?_ hq
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    have he := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hbad
    rw [pow_add] at he
    norm_num at he
    exact he
  calc
    _ ≤ 2*K*a * Nat.log 2 s := Nat.mul_le_mul_right _ hs'
    _ = 2*K*(a * Nat.log 2 s) := by ring
    _ ≤ 2*K*(2*q) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

#print axioms interpolation
#print axioms adaptive_mcsp

end
end Probes
