module

public import JointTensor

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Submodule JointKernel

variable {A F : Type} [Field F] [Fintype A] {X : A → Type} {R : Set (Pattern A)} {p q : A}

private theorem span_allowed {B : Type} (a : B → X p → F) (h : ∀ _ : B, Allowed R p) :
    span F (Set.range a) = ⊥ ∨ Allowed R p := by
  by_cases ok : Allowed R p
  · exact .inr ok
  left
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (ok (h i)).elim

/-- Group pair and singleton terms without changing the remainder. Resetting the
pair gives a common fibre index; each singleton coefficient recovers the other axis. -/
theorem group_terms {I B C : Type} [Fintype I] [Fintype B] [Fintype C]
    (ne : p ≠ q) (x₀ : ∀ i, X i) (T H : (∀ i, X i) → F) (n : ℕ) (rest : Admits R H n)
    (g : I → X p → X q → F) (form : ∀ i, PairForm R p q (g i))
    (a : B → X p → F) (b : C → X q → F)
    (left : ∀ _ : B, Allowed R p) (right : ∀ _ : C, Allowed R q)
    (c : I → (∀ i, X i) → F) (u : B → (∀ i, X i) → F) (v : C → (∀ i, X i) → F)
    (dc : ∀ i x y, (∀ j, j ≠ p → j ≠ q → x j = y j) → c i x = c i y)
    (du : ∀ i x y, (∀ j, j ≠ p → x j = y j) → u i x = u i y)
    (dv : ∀ i x y, (∀ j, j ≠ q → x j = y j) → v i x = v i y)
    (eq : ∀ x, T x = H x + ((∑ i, g i (x p) (x q) * c i x) +
      (∑ i, a i (x p) * u i x) + ∑ i, b i (x q) * v i x)) :
    ∃ P : PairPresentation R p q T g (∀ i, X i), P.n = n ∧
      P.U = span F (Set.range a) ∧ P.V = span F (Set.range b) := by
  let z (x : ∀ i, X i) := Function.update (Function.update x p (x₀ p)) q (x₀ q)
  have keep (x : ∀ i, X i) (j : A) (hp : j ≠ p) (hq : j ≠ q) : z x j = x j := by
    simp [z, Function.update_of_ne, hp, hq]
  let G (t : ∀ i, X i) := ∑ i, c i t • g i
  let L (t : ∀ i, X i) (y : X q) := ∑ i, u i (Function.update t q y) • a i
  let D (t : ∀ i, X i) (x : X p) := ∑ i, v i (Function.update t p x) • b i
  refine ⟨{ ne := ne, form := form, n := n, rest := H, unchanged := rest
            U := span F (Set.range a), V := span F (Set.range b)
            left := span_allowed a left, right := span_allowed b right
            z := z, dep := ?_, row := fun t x y => G t x y + (L t y x + D t x y)
            mem := ?_, eq := ?_ }, rfl, rfl, rfl⟩
  · intro x y h
    funext j
    by_cases hq : j = q
    · subst j; simp [z]
    by_cases hp : j = p
    · subst j; simp [z, Function.update_of_ne ne]
    rw [keep x j hp hq, keep y j hp hq, h j hp hq]
  · intro t
    refine mem_sup.mpr ⟨G t, (mem_span_range_iff_exists_fun F).mpr ⟨fun i => c i t, rfl⟩,
      fun x y => L t y x + D t x y, ?_, rfl⟩
    refine mem_sup.mpr ⟨fun x y => L t y x, (mem_iInf _).mpr (fun y => ?_),
      D t, (mem_iInf _).mpr (fun x => ?_), rfl⟩
    · change L t y ∈ span F (Set.range a)
      exact (mem_span_range_iff_exists_fun F).mpr ⟨fun i => u i (Function.update t q y), rfl⟩
    · change D t x ∈ span F (Set.range b)
      exact (mem_span_range_iff_exists_fun F).mpr ⟨fun i => v i (Function.update t p x), rfl⟩
  · intro x
    have hc (i : I) : c i (z x) = c i x := dc i _ _ (keep x)
    have hu (i : B) : u i (Function.update (z x) q (x q)) = u i x := by
      apply du
      intro j hp
      by_cases hq : j = q
      · subst j; simp
      rw [Function.update_of_ne hq, keep x j hp hq]
    have hv (i : C) : v i (Function.update (z x) p (x p)) = v i x := by
      apply dv
      intro j hq
      by_cases hp : j = p
      · subst j; simp
      rw [Function.update_of_ne hp, keep x j hp hq]
    rw [eq x]
    simp only [G, L, D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, hu, hv,
      mul_comm, add_assoc]

#check group_terms
#print axioms group_terms

end SliceCore.Block.Rectangular
