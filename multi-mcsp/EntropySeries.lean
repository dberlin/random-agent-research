module

public import UnorderedGap
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter

/-- A member of the sequence includes the arity: it is fixed before the
    desired accuracy or the parameters of an encoding are specified. -/
structure Family where
  d : ℕ
  sets : Finset (Finset (Table (Fin (d+1))))

def scale (s : ℕ) := Real.logb 2 (Real.logb 2 s)
def entropy (s : ℕ) := (s:ℝ)*Real.log s + s*Real.log 2

def Attains (s : ℕ) (ε : ℝ) (A : Family) : Prop :=
  A.sets.Nonempty ∧ (∀ T ∈ A.sets, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
    ((A.d+2:ℕ):ℝ) ≤ (1+ε)*scale s ∧ entropy s - ε*s ≤ Real.log (A.sets.card:ℝ)

def Optimal (F : ℕ → Family) := ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, Attains s ε (F s)

private theorem possible {ε : ℝ} (he : 0 < ε) : ∀ᶠ s in atTop, ∃ A, Attains s ε A := by
  obtain ⟨_,N,_,fromN⟩ := theorem10_unordered_tail (c := 0) (ρ := 0) he
  filter_upwards [eventually_ge_atTop N] with s hs
  obtain ⟨d,F,ne,ok,cap,low,_⟩ := fromN s hs
  refine ⟨⟨d,F⟩,ne,ok,cap,?_⟩
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (show ε/4 ≤ ε by linarith) (Nat.cast_nonneg s)) (entropy s)) low

private theorem weaken {s : ℕ} {A : Family} {ε δ : ℝ} (ok : Attains s δ A)
    (pos : 0 < δ) (le : δ ≤ ε) : Attains s ε A := by
  obtain ⟨ne,all,cap,low⟩ := ok
  have nn : 0 ≤ scale s := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (show 0 < 1+δ by positivity) h).not_ge
      ((Nat.cast_nonneg _).trans cap)
  exact ⟨ne,all,cap.trans (mul_le_mul_of_nonneg_right (by linarith) nn),
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg s)) _).trans low⟩

/-- At size s take the best feasible reciprocal accuracy with denominator
    at most s. No monotonicity of the cutoffs in the finite estimates is needed. -/
theorem one_family : ∃ F : ℕ → Family, Optimal F := by
  let error := fun k : ℕ => 1/((k:ℝ)+1)
  have best (s : ℕ) : ∃ A : Family, ∀ k ≤ s, (∃ B, Attains s (error k) B) → Attains s (error k) A := by
    let V := (range (s+1)).filter fun k => ∃ B, Attains s (error k) B
    by_cases h : V.Nonempty
    · obtain ⟨A,ha⟩ := (mem_filter.mp (V.max'_mem h)).2
      refine ⟨A,fun k hk existsB => weaken ha (by unfold error; positivity) ?_⟩
      have le := V.le_max' k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),existsB⟩)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · exact ⟨⟨0,∅⟩,fun k hk ex => (h ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),ex⟩⟩).elim⟩
  choose F spec using best
  refine ⟨F,fun ε he => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have le : error k ≤ ε := by
    unfold error
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ he).mp hk]
  have pos : 0 < error k := by unfold error; positivity
  filter_upwards [eventually_ge_atTop k,possible pos] with s hs ex
  exact weaken (spec s k hs ex) pos le

/-- The lower input-count bound needs only s distinct functions on the
    indicated cube; neither monotonicity nor the DAG construction is used. -/
theorem arity_lower {A : Family} {s : ℕ} {ε : ℝ} (hs : 2 ≤ s) (ok : Attains s ε A) :
    scale s ≤ ((A.d+2:ℕ):ℝ) := by
  obtain ⟨T,hT⟩ := ok.1
  have bound : s ≤ 2^(2^(A.d+2)) := by
    have h := (ok.2.1 T hT).1.1.symm.le.trans (card_le_univ T)
    simp only [Table,Fintype.card_fun,Fintype.card_prop,Fintype.card_finset,
      Fintype.card_fin,Fintype.card_bool,← pow_mul,← pow_succ] at h
    exact h
  have one : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have cap : Real.logb 2 s ≤ ((2^(A.d+2):ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith),Real.rpow_natCast]
    exact_mod_cast bound
  rw [scale,Real.logb_le_iff_le_rpow (by norm_num) (Real.logb_pos (by norm_num) one),Real.rpow_natCast]
  exact_mod_cast cap

end Multi.UnorderedGap.Series
