module

public import RankWeightCenter
public import RankChartDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical GraphWitness Weight Contract

variable {k p : ℕ} {X E F : Type*} [Field F] [Fintype X]

def diagonalTable (D : (Slot (Fin k) → X) → F) : Table k X F :=
  fun a y => D (put a a y)

theorem diagonalValue (D : (Slot (Fin k) → X) → F) (v : Fin k → X → F) (a : X) :
    value (diagonalTable D) v a = matrix (RingHom.id F) v D a a :=
  Finset.sum_congr Center.univ_eq fun _ _ => rfl

/-- Lemma F3 with explicit integer counts. A single new system and deletion
set serve every remaining admissible box, including boxes with empty sides. -/
theorem hamming [Fintype F] (hq : k < Fintype.card F) (o : X) {l r : E → Axis k}
    {D : (Slot (Fin k) → X) → F} (hd : Cost D p)
    (zero : ∀ A : Axis k → Set X, Admissible l r A →
      ∀ x, Accepts A x → ∀ a ∈ A none, a ≠ x none → D (insertSelector x a) = 0) :
    ∃ (J : Type) (_ : Fintype J) (S : System k J X F) (L : Finset X),
      Fintype.card J ≤ 2^k * p ∧ L.card ≤ (2*k+1)*p ∧
      ∀ B, Admissible l r B → (∀ i x, x ∈ B i → x ∉ L) → ∀ z,
        System.Supported (B ∘ some) z → S.Solves (RingHom.id F) z →
        (active (diagonalTable D) z (B none)).card * (Fintype.card F-k) ≤ k*p := by
  obtain ⟨J,instJ,s,a,card,hs,sol⟩ := equations o hd
  let S : System k J X F := ⟨s,hs,a⟩
  have bound (A v) (hv : Weight.feasible S l r A v) :
      (active (diagonalTable D) v (A none)).card ≤ p := by
    have hm := sol F (RingHom.id F) v (fun j => Eq.trans
      (Finset.sum_congr Center.univ_eq (fun _ _ => rfl)) (hv.2.2 j))
    refine Outer.diagonal _ hm ?_ ?_
    · intro i hi; rw [← diagonalValue]; exact (active_iff.mp hi).2
    · intro i hi j hj ne
      exact diagonal_matrix zero A hv.1 v hv.2.1 i (active_iff.mp hi).1 j (active_iff.mp hj).1 ne
  obtain ⟨L,b,size,he⟩ := Weight.center _ S l r hq.le card bound
  refine ⟨S.Index,inferInstance,S.refineAt b,L,?_,size,he⟩
  rw [Nat.mul_comm]
  exact S.count_index.trans (Nat.mul_le_mul_right _ card)

end PartitionRank.Chart
end
