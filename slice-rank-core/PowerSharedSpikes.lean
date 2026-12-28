module

public import PowerSharedSum
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A shared decomposition of pure coordinate tensors whose labels are
fresh on each axis needs a distinct singleton dimension per member. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Shared
open Classical Finset Module Submodule

variable {I P F : Type} [Field F] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

private theorem detects {n : ℕ} (s : Fin n → I) (f : ∀ j, X (s j) → F)
    (x : ∀ i, X i) (uses : Rect.Uses (fun y => if y = x then 1 else 0) s f) :
    ∃ i, Pi.basisFun F (X i) (x i) ∈ span F (Set.range
      (fun j : {j // s j = i} => (j.property ▸ f j.val : X i → F))) := by
  by_contra! outside
  choose L nz ker using fun i => Submodule.exists_le_ker_of_notMem (outside i)
  let h (i : I) (v : X i) := L i (Pi.basisFun F (X i) v)
  have rep (i : I) (u : X i → F) : L i u = u ⬝ᵥ h i := by
    have eq := congrArg (L i) ((Pi.basisFun F (X i)).sum_repr u)
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,dotProduct,h] using eq.symm
  have kill (j : Fin n) : f j ⬝ᵥ h (s j) = 0 := by
    rw [← rep]
    exact ker (s j) (subset_span ⟨⟨j,rfl⟩,rfl⟩)
  have van := (Rect.uses_iff_vanishes _ s f).mp uses h kill
  have nonzero : (∏ i, h i (x i)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => nz i)
  exact nonzero (by simpa using van)

/-- Member indices may form only a sublist of the whole family, so this
also applies to a completion with arbitrary values on invalid tuples. -/
theorem spikes_le [Fintype P] {R : Type} {T : R → (∀ i, X i) → F} {n : ℕ}
    (shared : Shared T n) (r : P → R) (x : P → ∀ i, X i)
    (fresh : ∀ i, Function.Injective (fun p => x p i))
    (entry : ∀ p y, T (r p) y = if y = x p then 1 else 0) : Fintype.card P ≤ n := by
  obtain ⟨s,f,h⟩ := shared
  choose axis good using fun p => detects s f (x p) (by rw [← funext (entry p)]; exact h _)
  have bound (i : I) : Fintype.card {p // axis p = i} ≤ Fintype.card {j // s j = i} := by
    let g := fun j : {j // s j = i} => (j.property ▸ f j.val : X i → F)
    let u := fun p : {p // axis p = i} => x p.val i
    have li := (Pi.basisFun F (X i)).linearIndependent.comp u ((fresh i).comp Subtype.val_injective)
    have sub : span F (Set.range (fun p => Pi.basisFun F (X i) (u p))) ≤ span F (Set.range g) := by
      apply span_le.mpr
      rintro _ ⟨⟨p,hp⟩,rfl⟩
      subst i
      exact good p
    exact (finrank_span_eq_card li).ge.trans ((finrank_mono sub).trans (finrank_range_le_card g))
  have total := sum_le_sum (s:=univ) fun i _ => bound i
  rwa [← Fintype.card_sigma,← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv axis),Fintype.card_congr (Equiv.sigmaFiberEquiv s),
    Fintype.card_fin] at total

omit [Fintype I] [∀ i, Fintype (X i)] in
/-- An upper bound allowing zero rows or an arbitrary restriction of
any active alphabet. Only one active coordinate needs to distinguish
nonzero entries at a fixed member of the list. -/
theorem spikes_cover [Fintype P] {R : Type} (T : R → (∀ i, X i) → F) (i : I)
    (mark : P → X i → Prop) (unique : ∀ p x y, mark p x → mark p y → x = y)
    (member : ∀ r, (∀ x, T r x = 0) ∨ ∃ p, ∀ x, T r x ≠ 0 → mark p (x i)) :
    Shared T (Fintype.card P) := by
  refine indexed T (fun _ : P => i) (fun p v => if mark p v then 1 else 0) ?_
  intro r
  rcases member r with zero | ⟨p,hp⟩
  · exact ⟨fun _ _ => 0,fun _ _ _ _ => rfl,by simp [zero]⟩
  by_cases nz : ∃ x, T r x ≠ 0
  · obtain ⟨u,hu⟩ := nz
    refine ⟨fun j x => if j = p then T r (Function.update x i (u i)) else 0,?_,?_⟩
    · intro j x y e
      have same : Function.update x i (u i) = Function.update y i (u i) := by
        funext k
        by_cases eq : k = i
        · subst k; simp
        · simp only [Function.update_of_ne eq,e k eq]
      exact congrArg (fun z => if j = p then T r z else 0) same
    · intro x
      by_cases hx : mark p (x i)
      · have eq := unique p _ _ (hp u hu) hx
        simp [mul_ite,hx,eq,Function.update_eq_self]
      · have eq : T r x = 0 := Classical.byContradiction fun ne => hx (hp x ne)
        simp [mul_ite,hx,eq]
  · push Not at nz
    exact ⟨fun _ _ => 0,fun _ _ _ _ => rfl,by simp [nz]⟩

#print axioms spikes_le
#print axioms spikes_cover
end SliceCore.TensorTransport.Power.Shared
