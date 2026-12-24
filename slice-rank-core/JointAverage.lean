module

public import JointEnvelope
public import JointSlope

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

private theorem mass_drop (K : I → Submodule F V) (joint : ∀ v, (∀ y, v ∈ K y) → v = 0)
    (U : Submodule F V) (ne : U ≠ ⊥) : mass K U < Fintype.card I * finrank F U := by
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨y,hy⟩ := not_forall.mp (mt (joint v) nz)
  have lt : K y ⊓ U < U := lt_of_le_not_ge inf_le_right fun sub => hy (sub hv).1
  have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => finrank F (K i ⊓ U : Submodule F V))
    (g := fun _ => finrank F U) (fun _ _ => Submodule.finrank_mono inf_le_right)
    ⟨y,Finset.mem_univ _,Submodule.finrank_lt_finrank_of_lt lt⟩
  simpa only [mass, Finset.sum_const, Finset.card_univ, smul_eq_mul] using h

omit [FiniteDimensional F V] in
private theorem best_pos (K : I → Submodule F V) {N i : ℕ} {U : Submodule F V}
    (best : Best K N i U) : i * finrank F U ≤ N * mass K U := by
  have h := best ⊥
  rw [finrank_bot, Nat.mul_zero, Nat.add_zero] at h
  exact le_trans (Nat.le_add_left _ _) h

private theorem best_zero (K : I → Submodule F V) {N : ℕ} {U : Submodule F V}
    (pos : 0 < N) (best : Best K N 0 U) : mass K U = ∑ y, finrank F (K y) := by
  apply le_antisymm (Finset.sum_le_sum fun _ _ => Submodule.finrank_mono inf_le_left)
  have h := best ⊤
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h
  have full : (∑ y, finrank F (K y)) = mass K ⊤ :=
    Finset.sum_congr rfl fun y _ => congrArg (fun A : Submodule F V => finrank F A)
      (show K y = K y ⊓ ⊤ by rw [inf_top_eq])
  rw [full]
  exact Nat.le_of_mul_le_mul_left h pos

/-- A finite mesh computes the comparison of the two maximum-value functions.
The right endpoint can be moved left one mesh block when the kernel is trivial. -/
theorem average_bound [Nonempty I] (K : I → Submodule F V) (L : I → Submodule F Z)
    (joint : ∀ v, (∀ y, v ∈ K y) → v = 0) (e : ℕ)
    (compare : ∀ (N i : ℕ) (U : Submodule F V) (B : Submodule F Z),
      Best K N i U → (∀ A ≤ U, mass K A = mass K U → A = U) → Best L N i B →
      (∀ C, Best L N i C → finrank F C ≤ finrank F B) → finrank F U ≤ finrank F B + e) :
    (∑ y, finrank F (K y)) + (if e = 0 then 0 else 1) ≤
      (∑ y, finrank F (L y)) + Fintype.card I * e := by
  let m := Fintype.card I
  let p := finrank F Z + 1
  let N := m * finrank F Z + p * finrank F V + p
  have pos : 0 < N := by unfold N p; omega
  choose U hu tu using min_best K N
  choose B hb tb using max_best L N
  let a := fun i => mass K (U i)
  let b := fun i => mass L (B i)
  let u := fun i => finrank F (U i)
  let v := fun i => finrank F (B i)
  have cmp := fun i => compare N i (U i) (B i) (hu i) (tu i) (hb i) (tb i)
  have oa := fun i j => hu i (U j)
  have ob := fun i j => hb i (B j)
  have small : v 0 ≤ finrank F Z := (B 0).finrank_le
  have large : m * v 0 < N := by
    have := Nat.mul_le_mul_left m small
    unfold N p
    omega
  have finish (r : ℕ) (short : r ≤ N*m) (gap : r * finrank F V < N) : a (N*m-r) = 0 := by
    let i := N*m-r
    by_cases zero : U i = ⊥
    · change mass K (U i) = 0
      simp [zero, mass]
    have lost := Nat.mul_le_mul_left N (mass_drop K joint (U i) zero)
    change N * (mass K (U i) + 1) ≤ N * (m * finrank F (U i)) at lost
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at lost
    have scale := (Nat.mul_le_mul_left r (U i).finrank_le).trans_lt gap
    have eq := congrArg (· * finrank F (U i)) (Nat.sub_add_cancel short)
    rw [Nat.add_mul] at eq
    have good : (N*m-r) * finrank F (U i) ≤ N * mass K (U i) := best_pos K (hu i)
    omega
  rw [← best_zero K pos (hu 0), ← best_zero L pos (hb 0)]
  by_cases he : e = 0
  · rw [ite_eq_left he, Nat.add_zero]
    exact slope_sum a b u v N m e pos large (finish 0 (Nat.zero_le _) (by simpa using pos))
      (best_pos L (hb _)) cmp oa ob
  · rw [ite_eq_right he]
    have plen : p ≤ N * m := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right N
      (show 0 < m from Fintype.card_pos))
    have gap : p * finrank F V < N := by unfold N p; omega
    exact slope_strict a b u v N m e pos large p (Nat.lt_succ_of_le small) plen
      (finish p plen gap) (best_pos L (hb _)) (Nat.pos_of_ne_zero he) cmp oa ob

#check average_bound
#print axioms average_bound
end SliceCore.Block.JointKernel
