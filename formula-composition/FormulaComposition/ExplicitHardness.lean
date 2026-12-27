module

public import FormulaComposition.ExplicitLift
public import FormulaComposition.LiftEstimates
public import FormulaComposition.TraceChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Explicit

open Real Finset

variable {n q t m p : ℕ} {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- Per-input-size strong average-case result. The chart, numbering and
Boolean function are independent of ε. -/
theorem explicit_average [NeZero m] [NeZero t] (e : BinaryChart q F)
    (idx : Fin n ≃ Slots q t m p) (cu : CarlitzUchiyama) {C T ε : ℝ}
    (hC : 1 ≤ C) (ha : ApproxAt (1 / 4) C) (hT : 1 ≤ T) (tal : TalAt T)
    (hn : 0 < (n : ℝ)) (hl : largeLog C T ≤ log n)
    (hq : q = width n) (ht : t = keyLength n) (hm : m = blockLength n)
    (he : (n : ℝ) ^ (-accuracyExponent C) ≤ ε) (hu : ε < 1 / 2)
    (f : RawFormula (Fin n)) (hf : (f.leaves : ℝ) ≤ sizeConstant C T * target n ε) :
    expUnif (fun x => boolInd (f.eval x == e.explicit idx x)) < 1 / 2 + ε := by
  classical
  obtain ⟨hlarge, hc⟩ := largeLog_bounds hC hT hl
  have hl' : 256 ≤ log n := by linarith
  have hl0 : 0 < log n := by linarith
  have hv : 0 < log (log n) := log_pos (by linarith)
  have hε := (rpow_pos_of_pos hn _).trans_le he
  have hc0 : 0 < C := by linarith
  have ht0 : 0 < T := by linarith
  have hq' := width_bounds (n := n) (by linarith)
  rw [← hq] at hq'
  obtain ⟨hql, hqu⟩ := hq'
  have hq1 : 1 ≤ q := by
    have hq0 := mul_le_of_le_one_right (Nat.cast_nonneg q) log_two_bounds.2
    exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  obtain ⟨hbits, hwide⟩ := enough_bits hn hlarge
  have h64 : 64 * q ≤ n := by exact_mod_cast (show 64 * (q : ℝ) ≤ n by linarith)
  have hspl := split_bounds (n := n) (hq ▸ hq1) (hq ▸ h64)
  rw [← ht, ← hm, ← hq] at hspl
  obtain ⟨_, hm16, hkey, hdata, htn⟩ := hspl
  have hkey' : (n : ℝ) ≤ 3 * ((q : ℝ) * t) := by exact_mod_cast hkey
  have hdata' : (n : ℝ) ≤ 3 * ((q : ℝ) * m) := by exact_mod_cast hdata
  have htn' : 2 * (t : ℝ) ≤ n := by exact_mod_cast htn
  let s := clusterWidth n
  let d := ⌊log n / 8⌋₊
  let r := votes ε
  let D := portDegree n ε
  let L := cutoff n ε C
  let h := q / 10
  let δ := 1 / (n : ℝ)
  let τ := sqrt (2 / (n : ℝ))
  have hs : 1 ≤ s := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity), one_mul]; exact hwide
  have hs' : (s : ℝ) ≤ n / (128 * log n * log (log n)) := Nat.floor_le (by positivity)
  have hd' : (d : ℝ) ≤ log n / 8 := Nat.floor_le (by positivity)
  obtain ⟨hD, hrD⟩ := degree_bounds hn hc hC he hu
  have hd : (r : ℝ) * D ≤ (d : ℝ) := by
    have hh : log n / 8 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    change (votes ε : ℝ) * portDegree n ε ≤ _
    linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hτ : 0 ≤ τ := sqrt_nonneg _
  have hgap : τ ^ 2 - δ = 1 / (n : ℝ) := by
    unfold τ δ; rw [sq_sqrt (by positivity)]; ring
  have hgap' : δ < τ ^ 2 := sub_pos.mp (by rw [hgap]; positivity)
  have hcod : 10 * h ≤ q := Nat.mul_div_le _ _
  have hb := bch_bias_cost hn hql htn' hcod
  rw [show (2 : ℝ) ^ q = Fintype.card F by rw [← Fintype.card_congr e.encode]; simp] at hb
  obtain ⟨bad, hbad, good⟩ := e.simultaneous_keys cu ha hc0.le hD hq1 hs hd hδ.le hτ hgap' hb
  rw [hgap] at hbad
  have hk : (bad.card : ℝ) / (2 ^ (q * t) : ℝ) ≤ ε / 8 := by
    refine (div_le_div_of_nonneg_right hbad (by positivity : 0 ≤ (2 : ℝ) ^ (q * t))).trans ?_
    exact (key_cost hn hl' hbits hq1 hqu hkey' (show h ≤ q by omega) hs' hd').trans
      (exponential_slack hn hl' hC he)
  have hB : 2 * (4 / 5 : ℝ) ^ r + (1 + exp D) ^ r * τ ≤ ε / 4 := by
    have h₁ := amplification_error hε hu
    have h₂ := (mass_error hn hl' (hC.trans hD) hrD).trans (exponential_slack hn hl' hC he)
    exact (add_le_add h₁ h₂).trans (by linarith)
  have hL : 0 < L := lt_of_lt_of_le (by
    have hw : 0 < log (2 / ε) := log_pos (by rw [lt_div_iff₀ hε]; linarith)
    positivity) (cutoff_lower hn hl' hC hε hu)
  have hP : 16 / (m : ℝ) ≤ 600 * log n / n := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hm0 hn]
    linarith [mul_le_mul_of_nonneg_right hqu hm0.le]
  have herr := shrinkage_error hn hC hT hl he hu (by positivity) hP
  have hkill : exp (-(q : ℝ) / 25) ≤ ε / 8 := by
    apply le_trans _ (exponential_slack hn hl' hC he)
    rw [exp_le_exp]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg q) log_two_bounds.2]
  refine lt_of_le_of_lt (e.explicit_lift idx hm16 ht0.le tal
    (show 0 ≤ ε / 4 by positivity) hL bad ?_ f hf) ?_
  · intro a hgood A hA c ψ hψ
    have hc' : 6 * (ψ.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ) := by
      change (ψ.leaves : ℝ) ≤ D ^ 2 * (s + 1 : ℝ) / (6 * C ^ 2) at hψ
      rw [le_div_iff₀ (by positivity)] at hψ
      linarith
    exact (good a hgood A ((Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
      (by rwa [Nat.mul_comm])) c ψ hc').trans hB
  · dsimp only at herr
    change 1 / 2 + (ε / 4 + exp (-(q : ℝ) / 25) +
      T * ((16 / (m : ℝ)) ^ 2 * (sizeConstant C T * target n ε) +
        (16 / (m : ℝ)) * sqrt (sizeConstant C T * target n ε)) / cutoff n ε C +
      (bad.card : ℝ) / (2 ^ (q * t) : ℝ)) / 2 < 1 / 2 + ε
    linarith

end FormulaComposition.Explicit
