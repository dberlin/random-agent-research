module
public import MixedClockRoot
public import CertifiedTables

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Finset ParityScope ProductPanel
variable {I K : Type} [DecidableEq I] {J : K → Type} {d : ℕ}
  (P : MixedInput I K J d) (ko : Order K) (D U : K → ℕ)

/-- Divisibility is entrywise, not divisibility by the product of all
    denominators in a table. No restriction on repeated denominators. -/
structure ClearsAt : Prop where
  pos : ∀ i, 0 < D i
  table : ∀ i j r, ((P.tab i j).entry r).den ∣ D i
  threshold : ∀ i, (P.thr i).den ∣ D i
  parity : ∀ i t, t ∈ P.par i → t.2.den ∣ D i

/-- One coefficient per mask, also used for the empty-mask constant. -/
def mergedAt (i : K) (a : Finset I) :=
  (((P.par i).filter fun t => t.1 = a).map fun t => scale t.2 (D i)).sum

def constantAt (i : K) :=
  -scale (P.thr i) (D i) + P.mergedAt D i ∅ - (if P.strict i then 1 else 0)

def coefAt (i : K) (a : P.Mk ko) := P.mergedAt D i (P.mask ko a)

def scoreAt (i : K) : Option (J i) → LocalScore (fun _ : I => Bool) d
  | none => ⟨∅, by simp, fun _ => P.constantAt D i, fun _ _ _ => rfl⟩
  | some j =>
    let t := P.tab i j
    ⟨t.scope, t.size, fun x => scale (t.value x) (D i), fun x y h => by
      have he : (fun k : t.scope => x k.val) = (fun k : t.scope => y k.val) :=
        funext fun k => h k.val k.property
      unfold RationalTable.value
      rw [he]⟩

private theorem merge_cast (hd : P.ClearsAt D) (x : Bits I) (i : K) (a : Finset I) :
    ((((P.par i).filter fun t => t.1 = a).map fun t =>
      (D i : ℚ) * (t.2 * (chi t.1 x : ℚ))).sum) = (P.mergedAt D i a : ℚ) * chi a x := by
  rw [mergedAt, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_filter.mp ht
  have eq : t.1 = a := of_decide_eq_true ht'.2
  simp only [Function.comp_apply, scale_cast (hd.parity i t ht'.1), eq, mul_assoc]

variable [∀ i, Fintype (J i)]

def totalAt (x : Bits I) := mixedScore (P.scoreAt D) (P.mask ko) (P.coefAt ko D) x

/-- The strict correction is a single integer unit *after* scaling. -/
theorem totalAt_cast (hd : P.ClearsAt D) (x : Bits I) (i : K) :
    (P.totalAt ko D x i : ℚ) = D i * (P.total x i - P.thr i) - (if P.strict i then 1 else 0) := by
  have masks := P.regroup ko (P.par i) (fun t => (D i : ℚ) * (t.2 * (chi t.1 x : ℚ)))
    (fun t ht hne => P.mem_maskList ko i ht hne)
  have hp : (D i : ℚ) * parSum (P.par i) x = P.mergedAt D i ∅ +
      ∑ a : P.Mk ko, (P.coefAt ko D i a : ℚ) * chi (P.mask ko a) x := by
    rw [parSum, ← List.sum_map_mul_left, masks]
    simp only [P.merge_cast D hd x i, coefAt]
    simp [chi]
  have tab (j : J i) : (scale ((P.tab i j).value x) (D i) : ℚ) = D i * (P.tab i j).value x :=
    scale_cast (hd.table i j (fun k => x k.val))
  simp only [totalAt, mixedScore, scores, Fintype.sum_option, scoreAt, constantAt, Int.cast_add,
    Int.cast_sub, Int.cast_neg, Int.cast_sum, Int.cast_mul, scale_cast (hd.threshold i), tab,
    total, mul_sub, mul_add, hp, ← mul_sum]
  split <;> simp <;> ring

theorem answersAt (hd : P.ClearsAt D) (x : Bits I) :
    answers (P.totalAt ko D x) = P.answer x := by
  funext i
  have h := P.totalAt_cast ko D hd x i
  have hp : (0 : ℚ) < D i := by exact_mod_cast hd.pos i
  unfold answers answer
  split
  · rename_i hs
    rw [ite_eq_left hs] at h
    apply decide_eq_decide.mpr
    rw [← sub_pos, ← mul_pos_iff_of_pos_left hp]
    have e : (-1 : ℤ) < P.totalAt ko D x i ↔ (-1 : ℚ) < P.totalAt ko D x i := by norm_cast
    rw [show 0 ≤ P.totalAt ko D x i ↔ (-1 : ℤ) < P.totalAt ko D x i by omega, e, h]
    constructor <;> intro <;> linarith
  · rename_i hs
    rw [ite_eq_right hs, sub_zero] at h
    apply decide_eq_decide.mpr
    rw [show 0 ≤ P.totalAt ko D x i ↔ (0 : ℚ) ≤ P.totalAt ko D x i by norm_cast,
      h, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-- A promise about the final sum only. In particular the operands need
    not fit in the width of the panel. -/
def RangeAt : Prop := ∀ x i, (P.totalAt ko D x i).natAbs ≤ U i

def bitsAt (i : K) := extraBits (U i)

theorem halfAt (hu : P.RangeAt ko D U) (x : Bits I) (i : K) :
    |P.totalAt ko D x i| < half (bitsAt U i) := by
  rw [← Int.natCast_natAbs, Nat.cast_lt]
  exact (hu x i).trans_lt (extraBits_half _)

variable [Fintype K]

def exemptAt (q : ℕ) : Finset (P.Mk ko) :=
  univ.filter fun a => ∀ i, ((2 : ℚ)^q * (2 * (P.coefAt ko D i a : ℚ) / (2 * half (bitsAt U i)))).den = 1

def ReadAt (q R : ℕ) : Prop := ∀ y : I, #{a | a ∉ P.exemptAt ko D U q ∧ y ∈ P.mask ko a} ≤ R

variable [DecidableEq K]
noncomputable def testsAt (ε : ℚ) (u : Tests (bitsAt U) ε) :=
  opanelTest (P.scoreAt D) (P.mask ko) (P.coefAt ko D) ko.items u.1 u.2.val

omit [∀ i, Fintype (J i)] in
theorem shapeAt {q R : ℕ} (hr : P.ReadAt ko D U q R) (ε : ℚ) (u : Tests (bitsAt U) ε) :
    Shape (P.exemptAt ko D U q) R d q (P.testsAt ko D U ε u) := by
  refine ⟨fun j => (P.scoreAt D j.1 j.2).size, fun a ha => ?_, hr⟩
  exact opanel_grid _ _ _ ko.items u.1 u.2.val a q
    (fun i => grid_of_den ((mem_filter.mp ha).2 i))

end ThresholdCounting.Mixed.MixedInput
