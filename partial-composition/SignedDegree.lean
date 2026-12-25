module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Secret
open scoped Classical
noncomputable section

/-- Only heavy blocks, exceptional coordinates `E`, and repairs `S` can
contribute to the outer degree of a signed mean. -/
theorem signed_degree {I B : Type} [Fintype I] [Fintype B] {b D : ℕ} (hb : 0 < b)
    (φ ν : I → Bool → Cube B → ℝ) (E : Finset I)
    (same : ∀ i, i ∉ E → ∀ m, Deg (ordinary B).coord (b-1) m →
      ∑ y,φ i true y*m y = ∑ y,φ i false y*m y)
    (S : Finset I) {P : Blocks (fun _ : I => B) → ℝ}
    (deg : Deg (blocks fun _ : I => B).coord D P) :
    Deg (ordinary I).coord (D/b+E.card+S.card)
      (fun z => mean (chooseRows (fun i => φ i (z i)) (fun i => ν i (z i)) S) P) := by
  refine factor _ (joint_deg deg) (fun F => Deg (ordinary I).coord (D/b+E.card+S.card)
    (fun z => mean (chooseRows (fun i => φ i (z i)) (fun i => ν i (z i)) S) F)) ?_ ?_
  · intro u v hu hv
    simp_rw [mean_add]
    exact hu.add hv
  intro c n f hn hf
  let H := univ.filter fun i => b ≤ n i
  have heavy : H.card ≤ D/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    have k : H.card*b ≤ ∑ i ∈ H,n i := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum H n b fun i h => (mem_filter.mp h).2
    exact k.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hn)
  let T := H ∪ E ∪ S
  have size : T.card ≤ D/b+E.card+S.card :=
    (card_union_le _ S).trans (Nat.add_le_add_right
      ((card_union_le H E).trans (Nat.add_le_add_right heavy _)) _)
  let A := fun i (β : Bool) => ∑ y,(if i ∈ S then ν i β else φ i β) y*f i y
  have fixed (i : I) (h : i ∉ T) (β : Bool) : A i β = A i true := by
    have ⟨he,hs⟩ := not_or.mp (mt mem_union.mpr h)
    have ⟨hi,hE⟩ := not_or.mp (mt mem_union.mpr he)
    simp only [H,mem_filter,mem_univ,true_and,not_le] at hi
    simp only [A,ite_eq_right hs]
    cases β
    · exact (same i hE _ ((hf i).mono (by omega))).symm
    · rfl
  have split (z : Cube I) : ∏ i,A i (z i) = (∏ i ∈ Tᶜ,A i true)*∏ i ∈ T,A i (z i) := by
    rw [← prod_mul_prod_compl T,mul_comm]; congr 1
    exact prod_congr rfl fun i h => fixed i (mem_compl.mp h) _
  simp_rw [disjoint_mean]
  change Deg (ordinary I).coord (D/b+E.card+S.card) (fun z => c*∏ i,A i (z i))
  simp_rw [split]
  exact (((Deg.prod T (fun i (z : Cube I) => A i (z i)) fun i _ => affine_bool _ i).smul _).smul c).mono size

#check signed_degree
#print axioms signed_degree
end
end PartialComposition.Unbounded
