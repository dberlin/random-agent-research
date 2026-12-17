module

public import PackGame
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Separate
open Finset
open scoped Classical
noncomputable section
variable {V X : Type} [Fintype V] [DecidableEq X]

def Apart (D : V → Finset X) (s : Finset V) :=
  ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (D v) (D w)

omit [Fintype V] in
theorem build (D : V → Finset X) (R : V → Prop) (t : ℕ)
    (width : ∀ v, (D v).card ≤ t) (used : ∀ v, (D v).Nonempty)
    (next : ∀ h : Finset X, h.card ≤ 100*(t+1)*t → ∃ v, R v ∧ Disjoint (D v) h)
    (n : ℕ) (hn : n ≤ 100*(t+1)) : ∃ s : Finset V, s.card = n ∧ Apart D s ∧ ∀ v ∈ s, R v := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp [Apart], by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, ha, hr⟩ := ih (by omega)
    have size : (s.biUnion D).card ≤ 100*(t+1)*t := calc
      _ ≤ ∑ v ∈ s, (D v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ s, t := sum_le_sum fun v _ => width v
      _ = n*t := by simp [hs]
      _ ≤ _ := Nat.mul_le_mul_right t (by omega)
    obtain ⟨v, hv, hd⟩ := next _ size
    have sep (w) (hw : w ∈ s) : Disjoint (D v) (D w) :=
      hd.mono_right fun x hx => mem_biUnion.mpr ⟨w, hw, hx⟩
    have fresh : v ∉ s := by
      intro h
      obtain ⟨x, hx⟩ := used v
      exact disjoint_left.mp (sep v h) hx hx
    refine ⟨insert v s, by rw [card_insert_of_notMem fresh, hs], ?_, ?_⟩
    · intro a aa b bb ne
      rcases mem_insert.mp aa with rfl | as <;> rcases mem_insert.mp bb with rfl | bs
      · exact (ne rfl).elim
      · exact sep _ bs
      · exact (sep _ as).symm
      · exact ha _ as _ bs ne
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hv
      · exact hr _ hw

private def uniform (s : Finset V) (hs : 0 < s.card) : Law V where
  wt v := if v ∈ s then (s.card : ℝ)⁻¹ else 0
  pos v := by split <;> positivity
  total := by
    have h : (s.card : ℝ) ≠ 0 := by positivity
    simp [h]

private theorem uniform_avg (s : Finset V) (hs : 0 < s.card) (f : V → ℝ) :
    (uniform s hs).avg f = (s.card : ℝ)⁻¹ * ∑ v ∈ s, f v := by
  simp [Law.avg, uniform, ite_mul, mul_sum]

def miss (D Q : V → Finset X) (x y : V) := Disjoint (Q x) (D y)

def fee (D Q : V → Finset X) (x y : V) : ℝ := if miss D Q x y then 0 else 1

def Clean (D Q : V → Finset X) (x y : V) := miss D Q x y ∧ miss D Q y x

omit [Fintype V] [DecidableEq X] in
theorem Clean.rev {D Q : V → Finset X} {x y : V} (h : Clean D Q x y) : Clean D Q y x := h.symm

omit [Fintype V] in
private theorem count (D Q : V → Finset X) (s : Finset V) (ha : Apart D s) (x : V) :
    ∑ y ∈ s, fee D Q x y ≤ ((Q x).card : ℝ) := by
  calc
    _ ≤ ∑ y ∈ s, ∑ i ∈ Q x, (if i ∈ D y then (1:ℝ) else 0) := by
      apply sum_le_sum; intro y _
      unfold fee; split
      · exact sum_nonneg fun _ _ => by split <;> norm_num
      · rename_i h
        obtain ⟨i, hi, hd⟩ := not_disjoint_iff.mp h
        exact le_trans (by simp [hd] : (1:ℝ) ≤ if i ∈ D y then 1 else 0)
          (single_le_sum (f := fun j => if j ∈ D y then (1:ℝ) else 0)
            (fun _ _ => by split <;> norm_num) hi)
    _ = ∑ i ∈ Q x, ∑ y ∈ s, (if i ∈ D y then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ _i ∈ Q x, (1:ℝ) := by
      apply sum_le_sum; intro i _
      rw [sum_boole]
      suffices (s.filter fun y => i ∈ D y).card ≤ 1 by exact_mod_cast this
      apply card_le_one.mpr; intro v hv w hw
      obtain ⟨a,b⟩ := mem_filter.mp hv
      obtain ⟨c,d⟩ := mem_filter.mp hw
      exact by_contra fun ne => disjoint_left.mp (ha _ a _ c ne) b d
    _ = _ := by simp

/-- On every clean triple the orientations come from a strict order.
There cannot be a large disjoint family of clean improvements for every record. -/
theorem packing [Nonempty V] (D Q : V → Finset X) (t : ℕ) (lt : V → V → Prop)
    (width : ∀ v, (Q v).card ≤ t) (sub : ∀ v, D v ⊆ Q v) (used : ∀ v, (D v).Nonempty)
    (orient : ∀ x y, Clean D Q x y → (lt x y ↔ ¬ lt y x))
    (chain : ∀ x y z, Clean D Q x y → Clean D Q y z → Clean D Q x z → lt x y → lt y z → lt x z)
    (next : ∀ v (h : Finset X), h.card ≤ 100*(t+1)*t →
      ∃ w, (Clean D Q w v ∧ lt w v) ∧ Disjoint (D w) h) : False := by
  let S := {s : Finset V // s.card = 100*(t+1) ∧ Apart D s}
  have many (v : V) : ∃ s : S, ∀ w ∈ s.val, Clean D Q w v ∧ lt w v := by
    obtain ⟨s, hs, ha, hr⟩ := build D _ t (fun w => (card_le_card (sub w)).trans (width w))
      used (next v) _ le_rfl
    exact ⟨⟨s, hs, ha⟩, hr⟩
  let _ : Nonempty S := ⟨(many (Classical.arbitrary V)).choose⟩
  have pos (s : S) : 0 < s.val.card := by rw [s.property.1]; omega
  let pack (s : S) := uniform s.val (pos s)
  let win (x y : V) : ℝ := if Clean D Q x y ∧ lt x y then 1 else 0
  have nn (x y : V) : 0 ≤ win x y := by unfold win; split <;> norm_num
  have cost (x y : V) : 0 ≤ fee D Q x y := by unfold fee; split <;> norm_num
  have bad (x y : V) (h : ¬ Clean D Q x y) : 1 ≤ fee D Q x y + fee D Q y x := by
    unfold Clean at h; unfold fee; split_ifs <;> norm_num
    tauto
  have one (x y : V) (h : Clean D Q x y) (l : lt x y) : win x y = 1 := ite_eq_left ⟨h,l⟩
  apply obstruction pack win (fee D Q) nn
  · intro x y
    unfold win; split_ifs with a b
    · exact ((orient x y a.1).mp a.2 b.2).elim
    all_goals norm_num
  · intro s x
    unfold pack; rw [uniform_avg, inv_mul_le_iff₀ (by exact_mod_cast pos s)]
    apply (count D Q _ s.property.2 x).trans
    rw [s.property.1]; push_cast
    linarith [show ((Q x).card : ℝ) ≤ t by exact_mod_cast width x]
  · intro x y z
    have xy := mul_nonneg (nn x y) (nn x z)
    have yz := mul_nonneg (nn y z) (nn y x)
    have zx := mul_nonneg (nn z x) (nn z y)
    have c₁ := cost x y; have c₂ := cost y x; have c₃ := cost y z
    have c₄ := cost z y; have c₅ := cost z x; have c₆ := cost x z
    by_cases a : Clean D Q x y; swap; · linarith [bad x y a]
    by_cases b : Clean D Q y z; swap; · linarith [bad y z b]
    by_cases c : Clean D Q z x; swap; · linarith [bad z x c]
    have lead : (lt x y ∧ lt x z) ∨ (lt y z ∧ lt y x) ∨ (lt z x ∧ lt z y) := by
      have i := orient x y a; have j := orient y z b; have k := orient z x c
      have m := chain x y z a b c.rev; have n := chain z y x b.rev a.rev c
      tauto
    rcases lead with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
    · rw [one _ _ a i, one _ _ c.rev j]; linarith
    · rw [one _ _ b i, one _ _ a.rev j]; linarith
    · rw [one _ _ c i, one _ _ b.rev j]; linarith
  · intro x
    obtain ⟨s, hs⟩ := many x
    refine ⟨s, fun z => ?_⟩
    rw [← (pack s).const (win x z)]
    unfold pack; rw [uniform_avg, uniform_avg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum; intro y hy
    obtain ⟨a,b⟩ := hs y hy
    by_cases c : Clean D Q y z
    · by_cases d : Clean D Q x z ∧ lt x z
      · rw [one _ _ d.1 d.2, one _ _ c (chain _ _ _ a d.1 c b d.2)]
        linarith [cost y z, cost z y]
      · rw [show win x z = 0 from ite_eq_right d]; linarith [nn y z, cost y z, cost z y]
    · have u : win x z ≤ 1 := by unfold win; split <;> norm_num
      linarith [bad y z c, nn y z]

#print axioms packing
end
end Separate
