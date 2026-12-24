module

public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {A F : Type} [Field F] {X : A → Type} {R : Set (Pattern A)}

theorem Admits.add {T U : (∀ i, X i) → F} {m n : ℕ}
    (hT : Admits R T m) (hU : Admits R U n) :
    Admits R (fun x => T x + U x) (m + n) := by
  obtain ⟨p, hp, f, hf, et⟩ := hT
  obtain ⟨q, hq, g, hg, eu⟩ := hU
  refine ⟨Fin.append p q, ?_, Fin.append f g, ?_, ?_⟩
  · intro j
    cases j using Fin.addCases <;> simp [hp, hq]
  · intro j
    cases j using Fin.addCases
    · simpa only [Fin.append_left] using hf _
    · simpa only [Fin.append_right] using hg _
  · intro x
    simp only [et x, eu x, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem admits_sum {J : Type} [Fintype J] (T : J → (∀ i, X i) → F)
    (h : ∀ j, Admits R (T j) 1) : Admits R (fun x => ∑ j, T j x) (Fintype.card J) := by
  change Admits R _ (Finset.univ : Finset J).card
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Finset.sum_empty]
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, Fin.elim0, fun j => Fin.elim0 j,
      fun _ => (Finset.sum_of_isEmpty _).symm⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_comm s.card 1]
    exact (h j).add ih

theorem admits_slice [Fintype A] (p : A)
    (cut : ∃ P ∈ R, P.parts = {{p}, Finset.univ.erase p})
    (a : X p → F) (b : (∀ i, X i) → F)
    (dep : ∀ x y, (∀ i, i ≠ p → x i = y i) → b x = b y) :
    Admits R (fun x => a (x p) * b x) 1 := by
  obtain ⟨P, hp, parts⟩ := cut
  have ne : ({p} : Finset A) ≠ Finset.univ.erase p := by
    intro e
    have mem : p ∈ Finset.univ.erase p := e ▸ (Finset.mem_singleton_self p)
    simp at mem
  refine ⟨fun _ => P, fun _ => hp, fun _ B x => if B = {p} then a (x p) else b x, ?_, ?_⟩
  · intro _ B hB x y same
    rw [parts, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · simp [same p (by simp)]
    · simp only [ite_eq_right ne.symm]
      exact dep x y fun i hi => same i (by simp [hi])
  · intro x
    simp [parts, ne, ne.symm]

#check Admits.add
#check admits_sum
#check admits_slice
#print axioms Admits.add
#print axioms admits_sum
#print axioms admits_slice
end SliceCore.Block.Rectangular
