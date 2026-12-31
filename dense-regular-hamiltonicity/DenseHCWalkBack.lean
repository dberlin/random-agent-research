module

public import DenseHCWalk
public import DenseHCCalibration

@[expose] public section

namespace DenseHC.Factor.Walk
open Approx Finset
open scoped Classical

variable {V I : Type} [Fintype V] {R : DGraph V} {p : Labels V I} {D : ℕ}
  {ε α : ℝ}

/-- Delete all off-block edges once, rather than charging each walk which
crosses the partition. The deleted mass is measured in original arc units. -/
theorem internal_distance (A : DGraph V) (hd : 0 < (D : ℝ))
    (off : Flow.crossing (normalized R D) p ≤ ε * Nat.card V) :
    distance A (internal R p) ≤ distance A R + D * (ε * Nat.card V) := by
  have one (i j : V) : ind (¬ (A i j ↔ internal R p i j)) ≤
      ind (¬ (A i j ↔ R i j)) + D *
        @ite ℝ (p.row i ≠ p.col j) (Classical.propDecidable _) (normalized R D i j) 0 := by
    by_cases eq : p.row i = p.col j
    · simp [internal,eq]
    split
    case isFalse h => exact (h eq).elim
    rw [normalized,mul_div_cancel₀ _ hd.ne']
    by_cases ha : A i j <;> by_cases hr : R i j <;> simp [internal,ind,ha,hr,eq]
  have le := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib,← mul_sum] at le
  rw [distance,distance,entries_sum,entries_sum]
  exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left off hd.le))

def back (R : DGraph V) (p : Labels V I) (a : I) (S : V → Prop) (v : ℝ) :=
  fun i => p.X a i ∧ v * Nat.card V ≤ outTo R i S

/-- The proof only needs near-preservation on the reverse half of an
alternating step. Regularity supplies it directly by counting flow. -/
theorem reverse_mass (reg : Regular R D) (ha : 0 < α) (deg : α * Nat.card V ≤ D)
    (hd : 0 < (D : ℝ)) (off : Flow.crossing (normalized R D) p ≤ ε * Nat.card V)
    (a : I) {S : V → Prop} (sub : ∀ j, S j → p.Y a j) {v : ℝ} (vp : 0 < v) :
    size S ≤ size (back R p a S v) + (ε + v / α) * Nat.card V := by
  let W := normalized R D
  have uniform : Flow.Uniform W (1 / α) := normalized_uniform reg ha deg hd
  let B := back R p a S v
  let F := fun i j => S j ∧ p.X a i ∧ ¬ B i
  have weak : Flow.total W F ≤ v / α * Nat.card V := by
    have each (i : V) : (∑ j, @ite ℝ (F i j) (Classical.propDecidable _) (W i j) 0) ≤ v / α := by
      by_cases h : p.X a i ∧ ¬ B i
      · have hl : outTo R i S < v * Nat.card V :=
          lt_of_not_ge fun le => h.2 ⟨h.1,le⟩
        have eq : (fun j => F i j) = S := funext fun j => propext (and_iff_left h)
        simp only [show ∀ j, F i j = S j from congrFun eq,W,normalized_out]
        rw [div_le_div_iff₀ hd ha]
        linarith only [mul_le_mul_of_nonneg_left deg vp.le,mul_lt_mul_of_pos_right hl ha]
      · have none (j : V) : ¬ F i j := fun e => h e.2
        simp only [none,ite_false,sum_const_zero]
        exact div_nonneg vp.le ha.le
    have le := sum_le_sum (s := univ) fun i _ => each i
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm] at le
    exact le
  let T := fun i j => p.row i ≠ p.col j ∨ F i j
  have cover : Flow.total W (fun _ j => S j) ≤ Flow.total W (fun i _ => B i) + Flow.total W T := by
    apply Flow.total_union uniform.nonneg
    intro i j hj
    by_cases bi : B i
    · exact Or.inl bi
    by_cases e : p.row i = p.col j
    · exact Or.inr (Or.inr ⟨hj,e.trans (sub _ hj),bi⟩)
    · exact Or.inr (Or.inl e)
  have split : Flow.total W T ≤ Flow.crossing W p + Flow.total W F :=
    Flow.total_union uniform.nonneg (fun _ _ e => e)
  rw [uniform.rows,uniform.cols] at cover
  change size S ≤ size B + (ε + v / α) * Nat.card V
  change Flow.crossing W p ≤ ε * Nat.card V at off
  linarith only [cover,split,off,weak]

theorem almost_all {X S : V → Prop} (sub : ∀ i, S i → X i) (Y : V → Prop) :
    size (fun i => X i ∧ Y i) ≤ size (fun i => S i ∧ Y i) + (size X - size S) := by
  have part := size_partition X S
  have eq : size (fun i => X i ∧ S i) = size S := size_eq fun i =>
    ⟨And.right,fun hi => ⟨sub i hi,hi⟩⟩
  have le : size (fun i => X i ∧ Y i) ≤
      size (fun i => S i ∧ Y i) + size (fun i => X i ∧ ¬ S i) := by
    apply size_union_le
    intro i h
    by_cases hi : S i
    · exact Or.inl ⟨hi,h.2⟩
    · exact Or.inr ⟨h.1,hi⟩
  linarith only [eq,part,le]

end DenseHC.Factor.Walk
