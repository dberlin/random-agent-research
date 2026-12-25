module
public import ExactLower
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset OrbitRows AuxPencil.Stair

/-- Order six, lists without prescribed factors (end of Theorem 15 and
Theorem 16). The auxiliary staircase has one pair and one odd tail. We
keep the exact product of the resulting sides and the unsquared q⁸ bound. -/
theorem six_list (F : Type) [Field F] (s : ℕ) {q : ℕ} (hq : 41 ≤ q) :
    let k := Nat.sqrt ((q-1)/10)
    2 ≤ k ∧ ∃ (X : Fin 5 → Type) (_ : ∀ i, Fintype (X i)) (l : ℕ)
      (p : Fin l → Pattern (Option (Fin 5))) (T : Fin s → Point (axes (Fin s × Point X) X) → F),
      l ≤ 10*k^2 ∧ 10*k^2 < q ∧ (∀ i, (p i).parts.card = 2) ∧
      k^16 ≤ ∏ i, Fintype.card (X i) ∧
      (∀ j, ¬ Rectangular.Realizes (T j) p) ∧
      (∀ S, (∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) p) →
        (S none).card = s * ∏ i, Fintype.card (X i)) ∧
      Module.finrank F (Submodule.span F {f | Rectangular.Essential T none q f}) =
        s * ∏ i, Fintype.card (X i) ∧
      s*q^8 ≤ 40^8 * (s * ∏ i, Fintype.card (X i)) := by
  intro k
  have hk : 2 ≤ k := by unfold k; rw [Nat.le_sqrt]; omega
  obtain ⟨lo,hi⟩ := scale_bounds (K := 10) (q := q) (by decide) (by omega)
  change 10*k^2 < q at lo
  change q ≤ 40*k^2 at hi
  obtain ⟨X,fx,⟨K,fK,D,g,φ,len,ne,hg,eq,proper⟩,vol⟩ :=
    AuxPencil.Stair.construction (n := 5) (m := 1) (u := 1) F (show 0 < k by omega) le_rfl rfl
  change Fintype.card K ≤ 10*k^2 at len
  change k^16 ≤ ∏ i, Fintype.card (X i) at vol
  obtain ⟨T,bad,full,_,dim⟩ := OrbitRows.obstruction ne (Fin s) (len.trans_lt lo) hg eq proper
  rw [Fintype.card_fin] at full dim
  refine ⟨hk,X,fx,_,patterns (cut ne),T,len,lo,fun _ => Cut.two _,vol,bad,full,dim,?_⟩
  calc
    _ ≤ s*(40*k^2)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = 40^8 * (s * k^16) := by rw [mul_pow,← pow_mul,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vol)

#check six_list
#print axioms six_list
end SliceCore.Block.Joint.TwoList.Linked
