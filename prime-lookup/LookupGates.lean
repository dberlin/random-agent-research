module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace PrimeLookup

open scoped Classical

noncomputable section

def GateBudget {J : Type} [Fintype J] (q : ℕ) (F : (J → Bool) → Bool) : Prop :=
  ∀ s : Finset J, s.Nonempty →
    (Finset.univ.image (fun c : J → Bool => fun x : J → Bool =>
      F (fun j => if j ∈ s then x j else c j))).card ≤ q ^ s.card

variable {J : Type} [Fintype J] {q : ℕ}

/-- The outside inputs need only specify a code determining the whole restricted gate. -/
private theorem gateCode {K : Type*} [Fintype K] (s : Finset J) (F : (J → Bool) → Bool)
    (code : (J → Bool) → K) (size : Fintype.card K ≤ q ^ s.card)
    (det : ∀ c d, code c = code d → ∀ x : J → Bool,
      F (fun j => if j ∈ s then x j else c j) = F (fun j => if j ∈ s then x j else d j)) :
    (Finset.univ.image (fun c : J → Bool => fun x : J → Bool =>
      F (fun j => if j ∈ s then x j else c j))).card ≤ q ^ s.card := by
  rw [← Finset.card_univ] at size
  refine le_trans (Finset.card_le_card_of_surjOn (fun k : K => fun x : J → Bool =>
    F (fun j => if j ∈ s then x j else Function.invFun code k j)) ?_) size
  intro f hf
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨code c, Finset.mem_univ _, funext (det _ c (Function.invFun_eq ⟨c, rfl⟩))⟩

private theorem splitGateSum {A : Type*} [AddCommMonoid A] (s : Finset J)
    (w : J → A) (x c : J → Bool) :
    (∑ j, if (if j ∈ s then x j else c j) then w j else 0) =
      (∑ j : s, if x j then w j else 0) + ∑ j ∈ sᶜ, if c j then w j else 0 := by
  rw [← Finset.sum_add_sum_compl s]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans ?_ (Finset.sum_attach s (fun j => if x j then w j else 0)).symm
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]

/-- A real weighted threshold, with arbitrary signed weights and ties accepted. -/
def thresholdGate (w : J → ℝ) (t : ℝ) (x : J → Bool) : Bool :=
  decide (t ≤ ∑ j, if x j then w j else 0)

/-- The accepted live sums form nested cuts, so their cardinalities suffice. -/
theorem gateBudget_threshold (w : J → ℝ) (t : ℝ) (hq : 3 ≤ q) :
    GateBudget q (thresholdGate w t) := by
  intro s hs
  let sums := Finset.univ.image (fun y : s → Bool => ∑ j : s, if y j then w j else 0)
  let shift (c : J → Bool) := ∑ j ∈ sᶜ, if c j then w j else 0
  let cut (c : J → Bool) := sums.filter (fun z => t ≤ z + shift c)
  have nested (c d : J → Bool) (h : shift c ≤ shift d) : cut c ⊆ cut d := by
    intro z hz
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm, ht.trans (add_le_add_right h z)⟩
  let code (c : J → Bool) : Fin (sums.card + 1) :=
    ⟨(cut c).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  apply gateCode s _ code
  · rw [Fintype.card_fin]
    have h : sums.card ≤ 2 ^ s.card := by
      exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe])
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h
      (Nat.pow_lt_pow_left (by omega) (Finset.card_pos.mpr hs).ne'))
  intro c d he x
  have hc : (cut c).card = (cut d).card := congrArg Fin.val he
  have eq : cut c = cut d := by
    rcases le_total (shift c) (shift d) with h | h
    · exact Finset.eq_of_subset_of_card_le (nested c d h) hc.ge
    · exact (Finset.eq_of_subset_of_card_le (nested d c h) hc.le).symm
  let z := ∑ j : s, if x j then w j else 0
  have hz : z ∈ sums := Finset.mem_image.mpr ⟨fun j => x j, Finset.mem_univ _, rfl⟩
  have e : z ∈ cut c ↔ z ∈ cut d := by rw [eq]
  unfold thresholdGate
  rw [splitGateSum, splitGateSum]
  apply Bool.eq_iff_iff.mpr
  simpa only [cut, Finset.mem_filter, hz, true_and, decide_eq_true_eq, z, shift] using e

/-- An arbitrary Boolean predicate on the unweighted number of true inputs. -/
def symmetricGate (p : ℕ → Bool) (x : J → Bool) : Bool :=
  p (∑ j, if x j then 1 else 0)

theorem gateBudget_symmetric (p : ℕ → Bool) (hq : 4 ≤ q) :
    GateBudget q (symmetricGate (J := J) p) := by
  intro s hs
  let code (c : J → Bool) (n : Fin (s.card + 1)) :=
    p (n.val + ∑ j ∈ sᶜ, if c j then 1 else 0)
  apply gateCode s _ code
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have h := Finset.card_pos.mpr hs
    calc
      _ ≤ 2 ^ (2 * s.card) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ q ^ s.card := by rw [pow_mul]; exact Nat.pow_le_pow_left hq _
  intro c d he x
  have hn : (∑ j : s, if x j then 1 else 0 : ℕ) ≤ s.card := by
    calc
      _ ≤ ∑ _ : s, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split <;> decide
      _ = s.card := by simp
  unfold symmetricGate
  rw [splitGateSum s (fun _ => (1 : ℕ)), splitGateSum s (fun _ => (1 : ℕ))]
  exact congrFun he ⟨_, Nat.lt_succ_of_le hn⟩

/-- Membership of an affine Boolean sum in any subset of a finite abelian group. -/
def groupGate {G : Type*} [AddCommGroup G] (w : J → G) (b : G) (S : Set G)
    (x : J → Bool) : Bool :=
  decide (b + (∑ j, if x j then w j else 0) ∈ S)

theorem gateBudget_group {G : Type*} [AddCommGroup G] [Fintype G]
    (w : J → G) (b : G) (S : Set G) (hq : Fintype.card G ≤ q) :
    GateBudget q (groupGate w b S) := by
  intro s hs
  apply gateCode s _ (fun c => ∑ j ∈ sᶜ, if c j then w j else 0)
    (hq.trans (Nat.le_self_pow (Finset.card_pos.mpr hs).ne' q))
  intro c d he x
  unfold groupGate
  rw [splitGateSum, splitGateSum, he]

/-- A single live skip needs no information about outside inputs. -/
theorem gateBudget_skip (hq : 1 ≤ q) : GateBudget q (fun x : Unit → Bool => x ()) := by
  intro s hs
  obtain ⟨u, hu⟩ := hs
  cases u
  apply gateCode s (fun x => x ()) (fun _ => ())
  · simpa using Nat.pow_le_pow_left hq s.card
  intro c d _ x
  simp [hu]

end

end PrimeLookup
