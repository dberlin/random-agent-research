import Headline

/-! # The original integer representation, with arbitrary affine ports -/
namespace WiredThresholds
open Finset Filter Real
noncomputable section

/-- The index of a wired table is shared between all its incidences. A
parallel edge has its own incidence index and arbitrary integer multiplier. -/
structure Representation (X : Type) (d : ℕ) where
  tables : ℕ
  arity : Fin tables → ℕ
  bounded : ∀ j, arity j ≤ d
  mask : ∀ j, Fin (arity j) → X → ZMod 2
  offset : ∀ j, Fin (arity j) → ZMod 2
  table : ∀ j, Bits (Fin (arity j)) → ℤ
  tests : ℕ
  fan : Fin tests → ℕ
  source : ∀ i, Fin (fan i) → Fin tables
  multiplier : ∀ i, Fin (fan i) → ℤ
  shift : Fin tests → ℤ
  residues : Fin tests → Finset (ZMod 6)
  coefficient : Fin tests → ℝ
  bias : ℝ
  weak : Bool

namespace Representation
variable {X : Type} [Fintype X] {d : ℕ} (R : Representation X d)

def cost : ℕ :=
  (∑ j, ∑ p, (univ.filter (fun x => R.mask j p x ≠ 0)).card) + (∑ i, R.fan i) + R.tests

def entry (x : Bits X) (j : Fin R.tables) : ℤ :=
  R.table j fun p => R.offset j p + ∑ v, R.mask j p v * x v

def total (x : Bits X) (i : Fin R.tests) : ℤ :=
  R.shift i + ∑ e, R.multiplier i e * R.entry x (R.source i e)

def score (x : Bits X) : ℝ := R.bias + ∑ i,
  if (R.total x i : ZMod 6) ∈ R.residues i then R.coefficient i else 0

def accepts (x : Bits X) : Prop := if R.weak then 0 ≤ R.score x else 0 < R.score x

private def pad (j : Fin R.tables) (p : Fin d) (v : X) :=
  if h : p.val < R.arity j then R.mask j ⟨p.val,h⟩ v else 0

private def normal (β : ℝ) : Wiring X d where
  tables := R.tables
  port := R.pad
  value j a := (R.table j (fun p => R.offset j p + a (p.castLE (R.bounded j))) : ZMod 6)
  tests := R.tests
  fan := R.fan
  source := R.source
  coeff i e := R.multiplier i e
  score i z := if (R.shift i : ZMod 6) + z ∈ R.residues i then R.coefficient i else 0
  bias := R.bias + β

private lemma pad_cost (β : ℝ) : (R.normal β).cost = R.cost := by
  have he (j : Fin R.tables) (v : X) :
      (∑ p, if R.mask j p v = 0 then 0 else 1) = ∑ p, if R.pad j p v = 0 then 0 else 1 := by
    apply Fintype.sum_of_injective (Fin.castLE (R.bounded j))
    · intro a b h; exact Fin.ext (congrArg (@Fin.val d) h)
    · intro p hp
      have h : ¬ p.val < R.arity j := fun h => hp ⟨⟨p.val,h⟩, rfl⟩
      simp [pad, h]
    · intro p; simp [pad]
  have hh (j : Fin R.tables) (p : Fin (R.arity j)) :
      (∑ v, if R.mask j p v = 0 then 0 else 1) = (univ.filter (fun v => R.mask j p v ≠ 0)).card := by
    simpa [ite_not] using (sum_boole (R := ℕ) (fun v => R.mask j p v ≠ 0) univ)
  change (∑ v, ∑ j, ∑ p, if R.pad j p v = 0 then 0 else 1) + (∑ i, R.fan i) + R.tests = R.cost
  simp_rw [← he]
  rw [sum_comm]
  unfold cost
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => hh j p

private lemma pad_score (β : ℝ) (x : Bits X) :
    (R.normal β).bias + (∑ i, (R.normal β).score i ((R.normal β).test i ((R.normal β).args x))) =
      R.score x + β := by
  rw [score, add_right_comm R.bias _ β]
  simp [normal, Wiring.test, Wiring.args, total, entry, pad]
  rfl

/-- Bias correction works for weak thresholds even when one side is empty. -/
theorem normalize : ∃ W : Wiring X d, W.cost = R.cost ∧ ∀ x,
    (0 < W.bias + (∑ i, W.score i (W.test i (W.args x)))) ↔ R.accepts x := by
  classical
  suffices ∃ β : ℝ, ∀ x, 0 < R.score x + β ↔ R.accepts x by
    obtain ⟨β, h⟩ := this
    exact ⟨R.normal β, R.pad_cost β, fun x => by rw [pad_score, h]⟩
  by_cases hw : R.weak = true
  · let S := univ.filter fun x => R.score x < 0
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha, hm⟩ := exists_max_image S R.score hs
      have ha' := (mem_filter.mp ha).2
      refine ⟨-R.score a, fun x => ?_⟩
      rw [accepts, ite_eq_left hw]
      constructor
      · intro hx
        by_contra! hn
        linarith [hm x (mem_filter.mpr ⟨mem_univ _,hn⟩)]
      · intro hx; linarith
    · refine ⟨1, fun x => ?_⟩
      have hx : 0 ≤ R.score x := le_of_not_gt fun hn => hs ⟨x, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
      rw [accepts, ite_eq_left hw]
      exact iff_of_true (by linarith) hx
  · exact ⟨0, fun x => by simp [accepts, hw]⟩

end Representation

/-- The original integer model of Theorem 1, including equality at the
threshold in either convention and table arities up to `d`. -/
theorem mod5_lower_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ R : Representation (Fin n) d,
      (∀ x, R.accepts x ↔ 5 ∣ ∑ i, (x i).val) →
      (n : ℝ) ^ ((4 : ℝ) / 3) * exp (-B * √(log (n + 2))) ≤ R.cost := by
  obtain ⟨B, hb, h⟩ := wired_four_thirds d hd
  refine ⟨B, hb, ?_⟩
  filter_upwards [h] with n hn R hr
  obtain ⟨W, hc, he⟩ := R.normalize
  rw [← hc]
  apply hn W
  intro x
  rw [he, hr, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  rfl

end
end WiredThresholds
