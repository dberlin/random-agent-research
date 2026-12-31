module
public import MixedMaskCensus
public import MixedCertifiedEstimate

@[expose] public section
namespace ThresholdCounting.Mixed
open Finset ParityScope ProductPanel
open scoped Classical

namespace MixedInput
variable {I K : Type} [DecidableEq I] {J : K → Type} [∀ i, Fintype (J i)]
  {d : ℕ} (P : MixedInput I K J d) (ko : Order K) (D U : K → ℕ)

/-- Only the *final* sum on a word must fit, with the correction for a
strict comparison outside the scale factor. -/
def RawRange : Prop := ∀ (x : Bits I) (i : K),
  |(D i : ℚ) * (P.total x i - P.thr i) - (if P.strict i then 1 else 0)| ≤ U i

theorem range_iff (hd : P.ClearsAt D) : P.RangeAt ko D U ↔ P.RawRange D U := by
  unfold RangeAt RawRange
  refine forall_congr' fun x => forall_congr' fun i => ?_
  rw [← P.totalAt_cast ko D hd x i, ← Int.cast_abs, ← Int.natCast_natAbs]
  norm_cast

variable [Fintype I] [Fintype K]

/-- Raw input predicate of Theorem 6. In particular it does not require
exposing the algorithm's ordering of the merged masks. -/
structure RawPromise (q R : ℕ) : Prop where
  clears : P.ClearsAt D
  range : P.RawRange D U
  incidence : ∀ y : I, #{m : Finset I | P.OffGrid D U q m ∧ y ∈ m} ≤ R

theorem promise_iff (q R : ℕ) : P.RawPromise D U q R ↔
    P.ClearsAt D ∧ P.RangeAt ko D U ∧ P.ReadAt ko D U q R := by
  constructor
  · intro valid
    exact ⟨valid.clears,(P.range_iff ko D U valid.clears).mpr valid.range,
      (P.read_distinct ko D U valid.clears q R).mpr valid.incidence⟩
  · rintro ⟨hd,hu,hr⟩
    exact ⟨hd,(P.range_iff ko D U hd).mp hu,(P.read_distinct ko D U hd q R).mp hr⟩
end MixedInput

namespace CertifiedFamilies
variable {I F : Type} [Fintype I] [DecidableEq I]
  {K : F → Type} [∀ f, Fintype (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d : ℕ}

/-- No union over different families in the read bound. -/
theorem valid_iff (P : ∀ f, MixedInput I (K f) (J f) d) (ko : ∀ f, Order (K f))
    (D U : ∀ f, K f → ℕ) (q R : ℕ) :
    ValidAt P ko D U q R ↔ ∀ f, (P f).RawPromise (D f) (U f) q R := by
  constructor
  · intro h f
    exact ((P f).promise_iff (ko f) (D f) (U f) q R).mpr ⟨h.clears f,h.range f,h.read f⟩
  · intro h
    have spec (f) := ((P f).promise_iff (ko f) (D f) (U f) q R).mp (h f)
    exact ⟨fun f => (spec f).1,fun f => (spec f).2.1,fun f => (spec f).2.2⟩
end CertifiedFamilies
end ThresholdCounting.Mixed
