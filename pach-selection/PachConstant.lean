module

public import PachRate

/-! # Pach's constant for finite color classes in Euclidean space -/

@[expose] public section

namespace PachSelection

abbrev PachPoint (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Every family of `k + 1` classes of the same positive size has a selection
whose rainbow hulls contain one common point. The classes need not be disjoint. -/
def Guarantees (k : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ X : Fin (k+1) → Finset (PachPoint k), (∀ i, (X i).card = n) →
    ∃ (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k),
      (∀ i, Y i ⊆ X i ∧ c * n ≤ ((Y i).card : ℝ)) ∧
      ∀ x : Fin (k+1) → PachPoint k, (∀ i, x i ∈ Y i) → p ∈ convexHull ℝ (Set.range x)

noncomputable def selectionConstant (k : ℕ) : ℝ := sSup {c : ℝ | Guarantees k c}

variable {k : ℕ} {c b : ℝ}

theorem Guarantees.le_one (hc : Guarantees k c) : c ≤ 1 := by
  obtain ⟨Y, _, hY, _⟩ := hc 1 one_pos (fun _ => {0}) (fun _ => Finset.card_singleton _)
  have h := Finset.card_le_card (hY 0).1
  simpa using (hY 0).2.trans (Nat.cast_le.mpr h)

theorem Guarantees.mono (hc : Guarantees k c) (hbc : b ≤ c) : Guarantees k b := by
  intro n hn X hX
  obtain ⟨Y, p, hY, hp⟩ := hc n hn X hX
  exact ⟨Y, p, fun i => ⟨(hY i).1, (mul_le_mul_of_nonneg_right hbc
    (Nat.cast_nonneg _)).trans (hY i).2⟩, hp⟩

theorem guarantees_zero (k : ℕ) : Guarantees k 0 := by
  intro _ _ _ _
  refine ⟨fun _ => ∅, 0, fun _ => by simp, fun _ h => ?_⟩
  exact (Finset.notMem_empty _ (h 0)).elim

theorem Guarantees.le_selectionConstant (hc : Guarantees k c) : c ≤ selectionConstant k :=
  le_csSup (s := {a : ℝ | Guarantees k a}) ⟨1, fun _ ha => Guarantees.le_one ha⟩ hc

theorem selectionConstant_le (hb : 0 ≤ b)
    (h : ∀ c : ℝ, 0 < c → Guarantees k c → c ≤ b) : selectionConstant k ≤ b := by
  apply Real.sSup_le _ hb
  intro a ha
  exact (le_or_gt a 0).elim (fun hn => hn.trans hb) (fun hp => h a hp ha)

theorem selectionConstant_mem (k : ℕ) : selectionConstant k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(guarantees_zero k).le_selectionConstant, selectionConstant_le zero_le_one
    (fun _ _ h => h.le_one)⟩

end PachSelection
