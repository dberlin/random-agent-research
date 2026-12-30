module

public import DenseHCDensity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DenseHC

/-- The word type is already large enough at every positive list parameter. -/
theorem volume_scale {n w K : ℕ} {u : Bool} (hw : 1 ≤ w) (area : n^2 < 4*K*bits w)
    (r : SignedReduction (Fin (2^w)) (Fin (2*w)) (Fin n) u) :
    n^2 ≤ 8*K*volume (graphOf (r.p (fun _ => false))) := by
  have hp : 1 < 2^w := by
    have : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
    omega
  have : Nontrivial (Fin (2^w)) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hp)
  have h : Fintype.card (Fin (2^w)) ≤ Fintype.card (Fin (2*w) → Bool) := by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨words⟩ := Function.Embedding.nonempty_of_card_le h
  have h' := r.dense words
  rw [Fintype.card_fin,Fintype.card_fin] at h'
  unfold bits at area
  exact area.le.trans ((Nat.mul_le_mul_left (4*K) h').trans (le_of_eq (by ring)))

theorem dense_at_order {u : Bool} {n w K : ℕ} (family : SquareRootFamily u K)
    (hw : 1 ≤ w) (fit : K*bits w ≤ n^2) (area : n^2 < 4*K*bits w) :
    ∃ G : DGraph (Fin n), Legal u G ∧ n^2 ≤ 8*K*volume G ∧
      ∀ s, OnDegrees u G s → HasCircuit (Distinct (I := Fin (2^w)) (B := Fin (2*w))) (s+1) := by
  obtain ⟨r⟩ := family w n hw fit
  exact ⟨_,r.legal _,volume_scale hw area r, fun _ h => r.lower h⟩

end DenseHC
