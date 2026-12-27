module

public import WRank

@[expose] public section

namespace WeakRank
open MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {m r d : ℕ}

/-- Restriction to the selected rows factors through the Gram substitution:
use distinct basis vectors on those rows of the left factor. -/
private theorem gram_restrict_rows (P : MvPolynomial (Ix m) K)
    (hz : aeval (fun a : Ix m => gram K r a.1 a.2) P = 0)
    (s : Finset (Fin m)) (e : ↥s ↪ Fin r) :
    killCompl (Subtype.val_injective (p := fun a : Ix m => a.1 ∈ s)) P = 0 := by
  classical
  let T := {a : Ix m // a.1 ∈ s}
  let π : MvPolynomial (Ix m) K →ₐ[K] MvPolynomial T K := killCompl Subtype.val_injective
  let v : Var m r → MvPolynomial T K := Sum.elim
    (fun ik => if h : ik.1 ∈ s then if ik.2 = e ⟨ik.1, h⟩ then 1 else 0 else 0)
    (fun kj => Function.extend e (fun i => π (X (i.val, kj.2))) (fun _ => 0) kj.1)
  have hπ : (aeval v).comp (aeval (fun a : Ix m => gram K r a.1 a.2)) = π := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    rw [AlgHom.comp_apply, aeval_X, gram, map_sum]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem (e ⟨i, hi⟩) (mem_univ _)]
      · simp [x, y, v, hi, e.injective.extend_apply]
      · intro k _ hk
        simp [x, v, hi, hk]
    · have hn : (i, j) ∉ Set.range (Subtype.val : T → Ix m) := by
        rintro ⟨⟨a, ha⟩, rfl⟩
        exact hi ha
      simp [x, v, hi]
      unfold π killCompl
      rw [aeval_X, dite_eq_right hn]
  change π P = 0
  rw [← hπ, AlgHom.comp_apply, hz, map_zero]

/-- In degree at most `r`, formal substitution of a product of inner dimension
`r` is injective over any field, including finite fields. -/
theorem gram_injective (P : MvPolynomial (Ix m) K) (r : ℕ) (hd : P.totalDegree ≤ r)
    (hz : aeval (fun a : Ix m => gram K r a.1 a.2) P = 0) : P = 0 := by
  classical
  ext u
  change P.coeff u = 0
  by_contra hu
  let s := u.support.image Prod.fst
  have hs : s.card ≤ r := calc
    s.card ≤ u.support.card := Finset.card_image_le
    _ = ∑ _a ∈ u.support, 1 := by simp
    _ ≤ u.sum (fun _ n => n) := Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
    _ ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hu)
    _ ≤ r := hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin r) by simpa using hs)
  let f := (Subtype.val : {a : Ix m // a.1 ∈ s} → Ix m)
  have hf : Function.Injective f := Subtype.val_injective
  have hsub : ↑u.support ⊆ Set.range f := fun a ha =>
    ⟨⟨a, Finset.mem_image_of_mem Prod.fst ha⟩, rfl⟩
  apply hu
  rw [← u.mapDomain_comapDomain f hf hsub, ← coeff_killCompl hf,
    gram_restrict_rows P hz s e]
  rfl

#print axioms gram_injective

end
end WeakRank
