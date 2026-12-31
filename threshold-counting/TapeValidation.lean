module
public import TapeInspection

@[expose] public section
namespace ThresholdCounting.TapeConsumer.Validation
open AnsweringTape Counted

/-- The printer returns the parsed fields. In the solver's length convention
there are L charged cells (including bit cells of all rational entries).
Charge a full G-bit address and a counter operation for each cell, and
one address/counter visit even for the empty header. Scope cardinalities
can be counted during this pass; each scope label is at most v ≤ L. -/
def walk (L : ℕ) := (L+1) * (4*L+1 + opB (4*L))

private theorem validation_poly {L : ℕ} (h : 2 ≤ L) :
    walk L + (L * (L * capPrice (4*L)) +
      (L^60 + L * (opB (4*L) + opB (4*L)) + (capPrice (4*L) + capPrice (4*L)))) ≤ L^80 := by
  have : Fact (2 ≤ L) := ⟨h⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have op : opB (4*L) ≤ L^18 := Pw.bound1 L _ h (by decide)
  have : Pw L 1 (opB (4*L)) 18 0 := ⟨by simpa using op⟩
  have cp : capPrice (4*L) ≤ L^22 := by unfold capPrice; exact Pw.bound1 L _ h (by decide)
  have : Pw L 1 (capPrice (4*L)) 22 0 := ⟨by simpa using cp⟩
  unfold walk
  exact Pw.bound1 L _ h (by decide)

variable {v p : ℕ} (c : Caps v p) (d : ℕ) (r : AnsweringTape.Record v v)

def inspect : Counted (Option (AnsweringTape.Record v d)) :=
  let L := r.length p
  let s := scopes r p d
  let w := compute r
  let ltest := compareCap (4*L) L c.L
  let wtest := compareCap (4*L) w.val c.B
  ⟨if hs : s.val = true then
    if ltest.val = true ∧ wtest.val = true then some (r.lower ((scopes_val r p d).mp hs)) else none
   else none,
   walk L + (s.cost + (w.cost + (ltest.cost + wtest.cost)))⟩

private theorem length_fits (a : AnsweringTape.Record v v) (j : ℕ) :
    a.length j ≤ 2^(4*a.length j) :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (le_two_pow_self _)

private lemma row_width {q : ℕ} (a : AnsweringTape.Record v q) (i : Fin a.count) :
    a.widths i = extraBits
      ((a.threshold i).num.natAbs *
        (((a.threshold i).den * ∏ j, (a.table i j).den) / (a.threshold i).den) +
        ∑ j, (a.table i j).fraction.cap *
          (((a.threshold i).den * ∏ k, (a.table i k).den) / (a.table i j).den)) := by
  change extraBits (scoreBound (ProductPanel.frac a.table a.threshold) i) = _
  rw [ProductPanel.scoreBound_frac, ProductPanel.commonDen_frac]

theorem inspect_val : (inspect c d r).val = check c d (some r) := by
  have hL := (compare_spec c.L (length_fits r p)).1
  have hW : (compareCap (4*r.length p) (compute r).val c.B).val = true ↔ r.width ≤ c.B := by
    rw [compute_val]; exact (compare_spec c.B (product_bound r p)).1
  have raw : check c d (some r) = if hs : ∀ i j, (r.table i j).scope.card ≤ d then
      if (r.lower hs).length p ≤ c.L ∧ (r.lower hs).width ≤ c.B then some (r.lower hs) else none
    else none := rfl
  rw [raw]
  by_cases hs : ∀ i j, (r.table i j).scope.card ≤ d
  · have hs' := (scopes_val r p d).mpr hs
    have len : (r.lower hs).length p = r.length p := rfl
    have width : (r.lower hs).width = r.width := by
      unfold AnsweringTape.Record.width
      refine Finset.prod_congr rfl fun i _ => ?_
      exact congrArg (fun x => x + 2) ((row_width (r.lower hs) i).trans (row_width r i).symm)
    simp only [inspect,dite_eq_left hs',hL,hW,dite_eq_left hs,len,width]
  · have hs' := mt (scopes_val r p d).mp hs
    simp only [inspect,dite_eq_right hs',dite_eq_right hs]

theorem inspect_cost : (inspect c d r).cost ≤ r.length p ^ 80 := by
  have hw := (compute_val r).le.trans (product_bound r p)
  exact (Nat.add_le_add le_rfl (Nat.add_le_add (scopes_cost r p d)
    (Nat.add_le_add (compute_cost r p) (Nat.add_le_add
      (compare_spec c.L (length_fits r p)).2 (compare_spec c.B hw).2)))).trans
    (validation_poly (large r p))

/-- A malformed output is represented by `none` *after* the paid printer
and parser. A well-formed but skipped record pays the same scan as a live one. -/
def validate : Option (AnsweringTape.Record v v) → Counted (Option (AnsweringTape.Record v d))
  | none => ⟨none,1⟩
  | some a => inspect c d a

theorem validate_spec (o : Option (AnsweringTape.Record v v)) :
    (validate c d o).val = check c d o ∧
    (validate c d o).cost ≤ (AnsweringTape.Record.common v p +
      (o.map AnsweringTape.Record.payload).getD 0)^80 := by
  cases o with
  | none =>
    refine ⟨rfl,one_le_pow₀ ?_⟩
    unfold AnsweringTape.Record.common
    omega
  | some a =>
    refine ⟨inspect_val c d a,?_⟩
    have h := inspect_cost c d a
    rw [AnsweringTape.Record.length_eq] at h
    exact h

end ThresholdCounting.TapeConsumer.Validation
