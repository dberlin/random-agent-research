import HilbertDimLoss
import HilbertSeries

namespace SliceCore.Block.Rectangular.HilbertSeries

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {V F : Type} [Fintype V] [Field F] {m : ℕ}

theorem steps_of_homogeneous (f : Fin m → MvPolynomial V F) (k : Fin m → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hf : ∀ i, (f i).IsHomogeneous (k i)) :
    ∃ h j, Steps (Fintype.card V) m h j ∧ h m = dim (Ideal.span (Set.range f)) := by
  let S (i : ℕ) := f '' {r : Fin m | r.val < i}
  let I (i : ℕ) := Ideal.span (S i)
  let j (i : ℕ) := if hi : i < m then k ⟨i, hi⟩ else 1
  have hs (i : Fin m) : I (i.val + 1) = Ideal.span {f i} ⊔ I i.val := by
    have e : S (i.val + 1) = {f i} ∪ S i.val := by
      ext p
      constructor
      · rintro ⟨r, hr, rfl⟩
        change r.val < i.val + 1 at hr
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h | h
        · exact Or.inr ⟨r, h, rfl⟩
        · exact Or.inl (congrArg f (Fin.ext h))
      · rintro (h | ⟨r, hr, rfl⟩)
        · exact ⟨i, Nat.lt_succ_self _, (Set.mem_singleton_iff.mp h).symm⟩
        · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
    unfold I
    rw [e, Ideal.span_union]
  refine ⟨fun i => dim (I i), j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d
    simpa [I, S] using (dim_bot (V := V) (F := F) d)
  · intro i hi
    simpa [j, hi] using hk ⟨i, hi⟩
  · intro i hi d
    apply dim_antitone
    rw [hs ⟨i, hi⟩]
    exact le_sup_right
  · intro i hi d
    have hI : (I i).IsHomogeneous (homogeneousSubmodule V F) := by
      apply Ideal.homogeneous_span
      rintro _ ⟨r, _, rfl⟩
      exact ⟨k r, hf r⟩
    rw [hs ⟨i, hi⟩]
    simpa only [shift, j, hi, ↓reduceDIte] using dim_loss hI (hf ⟨i, hi⟩) d
  · have e : S m = Set.range f := by
      ext p
      exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩
    exact congrArg (fun s => dim (Ideal.span s)) e

#check steps_of_homogeneous
#print axioms steps_of_homogeneous

end SliceCore.Block.Rectangular.HilbertSeries
