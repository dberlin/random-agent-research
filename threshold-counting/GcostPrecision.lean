module

public import GcostBudget
public import FamiliesCost

@[expose] public section

/-! Scalar work for the two list constructions. The tolerance and its encoding
are bounded independently of the number of families. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

structure Precision {ι D : Type} [DecidableEq ι] [Fintype ι] (L : ι → D → ℚ) (ξ : ℚ) (T : ℕ) : Prop where
  fits : Fits ξ (T^12)
  bits : scalarBits (perCall (realRows L) ξ) ≤ T^20
  inv : ⌈1 / perCall (realRows L) ξ⌉₊ ≤ T^20

variable {ι D K : Type} [Fintype ι] [Fintype D]
    [Fintype K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

omit [Fintype D] in
lemma card_terms [DecidableEq ι] : Fintype.card (Term (realRows L)) = termsA L := by
  unfold termsA
  exact congrArg (@Fintype.card (Term (realRows L))) (Subsingleton.elim _ _)

lemma precision_of_div_aux [DecidableEq ι] (h : Budget L E θ β τ μ ε T) (f : ℕ) (hf : f ≤ T^10) :
    Precision L (ε / (f : ℚ)) T := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_pow hf
  have ha := (card_terms (L := L)).le.trans h.a
  have := pw_of_le ha
  have := pw_of_le h.prec
  have he := (Fits.ofBits h.bits).div (Fits.natLe hf)
  refine ⟨he.mono (Pw.bound1 T _ h.two (by decide)), ?_, ?_⟩
  · exact (he.div (Fits.natLe ha)).bits.trans (Pw.bound1 T _ h.two (by decide))
  · have eq : 1 / perCall (realRows L) (ε / (f : ℚ)) =
        ((↑(f*Fintype.card (Term (realRows L))) : ℚ) / ε) := by
      unfold perCall
      rw [Nat.cast_mul, div_div_eq_mul_div, div_div_eq_mul_div]
      ring
    rw [eq]
    exact (ceil_div_mul _).trans (Pw.bound1 T _ h.two (by decide))

lemma single_precision [DecidableEq ι] [DecidableEq K] (h : Budget L E θ β τ μ ε T) :
    Precision L (GuardList.accuracy D (K → Bool) ε) T := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.cols
  have := pw_of_le h.labels
  simpa only [GuardList.accuracy, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    precision_of_div_aux h (2 * Fintype.card (K → Bool) * (2 * Fintype.card D + 1))
      (Pw.bound1 T _ h.two (by decide))

lemma family_precision [DecidableEq ι] (h : Budget L E θ β τ μ ε T) :
    Precision L (Families.tolerance D ε) T := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.cols
  simpa only [Families.tolerance, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    precision_of_div_aux h (16 * (Fintype.card D + 1)) (Pw.bound1 T _ h.two (by decide))

lemma length_bound [DecidableEq K] (h : Budget L E θ β τ μ ε T) : GuardList.length (K → Bool) ε ≤ T^4 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.labels
  have := pw_of_le h.prec
  have hc := ceil_div_mul (x := ε) (2 * Fintype.card (K → Bool))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  exact hc.trans (Pw.bound1 T _ h.two (by decide))

/-- Computing the draw count and tolerance (the two projections are used as
indices in `csample` and `guardedRun`, respectively). -/
def singleParams (v k : ℕ) (ε : ℚ) : Counted (ℕ × ℚ) := do
  let a ← cmul 2 k
  let b ← cmul 2 v
  let d ← cadd b 1
  let e ← cmul a d
  let q ← cdiv ε e
  let t ← cdiv a ε
  let m ← cceil t
  pure (m,q)

lemma singleParams_val [DecidableEq K] :
    (singleParams (Fintype.card D) (Fintype.card (K → Bool)) ε).val =
      (GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε) := by
  simp only [singleParams, bind_val, pure_val, cceil_val, cdiv_val, cmul_val, cadd_val,
    GuardList.length, GuardList.accuracy]

lemma singleParams_cost {v k : ℕ} (ht : 2 ≤ T) (hv : v ≤ T) (hk : k ≤ T)
    (he : Fits ε T) : (singleParams v k ε).cost ≤ T^40 := by
  have h2 : Fits (2 : ℚ) T := by simpa using Fits.natLe ht
  have ha := h2.mul (Fits.natLe hk)
  have hb := h2.mul (Fits.natLe hv)
  have h1 := hb.add (Fits.one.mono (Nat.zero_le T))
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  simp only [singleParams, bind_cost, cadd_cost, cdiv_cost, cmul_cost,
    cdiv_val, cmul_val, cadd_val, pure_cost, Nat.add_zero]
  refine (Nat.add_le_add (opCost_le h2 (Fits.natLe hk)) (Nat.add_le_add
    (opCost_le h2 (Fits.natLe hv)) (Nat.add_le_add (opCost_le hb (Fits.one.mono (Nat.zero_le T)))
      (Nat.add_le_add (opCost_le ha h1) (Nat.add_le_add (opCost_le he (ha.mul h1))
        (Nat.add_le_add (opCost_le ha he) (cceil_cost_le (ha.div he)))))))).trans ?_
  exact Pw.bound1 T _ ht (by decide)

end
end ThresholdCounting.Gcost
