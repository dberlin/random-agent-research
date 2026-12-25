module

public import TraceLift
public import UniformFactors
public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I J F : Type} [Field F] [Fintype I] {X : I → Type} {l : ℕ}

/-- In the partition model restriction to the product of subtypes is equivalent
    to masking, including the case of a box with an empty side. -/
theorem physical_realizes (S : ∀ i, Finset (X i)) (T : (∀ i, X i) → F) (p : Fin l → Pattern I) :
    Realizes (Rect.keep S T) p ↔
    Realizes (X := fun i => ↥(S i)) (fun x => T (fun i => (x i).val)) p := by
  constructor
  · intro h
    have pull := h.pull (Y := fun i => ↥(S i)) (fun _ v => v.val)
    have eq (x : ∀ i, ↥(S i)) : Rect.keep S T (fun i => (x i).val) = T (fun i => (x i).val) :=
      ite_eq_left (fun i => (x i).property)
    rwa [funext eq] at pull
  · intro h
    by_cases inside : ∀ i, (S i).Nonempty
    · choose a ha using inside
      let f (i : I) (v : X i) : ↥(S i) := if hv : v ∈ S i then ⟨v,hv⟩ else ⟨a i,ha i⟩
      have lift := (h.pull f).masked S
      have eq : Rect.keep S (fun x => T (fun i => (f i (x i)).val)) = Rect.keep S T := by
        funext x
        by_cases hx : ∀ i, x i ∈ S i
        · simp [Rect.keep,hx,f]
        · simp [Rect.keep,hx]
      rwa [eq] at lift
    · obtain ⟨i,hi⟩ := not_forall.mp inside
      refine ⟨fun _ _ _ => 0,fun _ _ _ _ _ _ => rfl,?_⟩
      intro x
      have outside : ¬∀ j, x j ∈ S j := fun hx => hi ⟨_,hx i⟩
      rw [Rect.keep,ite_eq_right outside]
      symm
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨B,⟨hb,_⟩,_⟩ := (p j).unique i
      exact Finset.prod_eq_zero hb rfl

variable [Nonempty I] [Fintype J] [∀ i, Fintype (X i)]

/-- A singleton of an optimal list is essential: delete precisely its term,
    retaining all the other factors and not just their partition types. -/
theorem minimum_essential (T : J → (∀ i, X i) → F) (c : J → F) (s : I)
    {R : Set (Pattern I)} (hr : R.Nonempty) (p : Fin (l+1) → Pattern I) (ok : ∀ j, p j ∈ R)
    (a : Fin (l+1) → Finset I → (∀ i, X i) → F) (dep : LocalFactors p a)
    (rep : ∀ x, (∑ j, c j * T j x) = ∑ j, ∏ B ∈ (p j).parts, a j B x)
    (minim : rank hr (fun x => ∑ j, c j * T j x) = l+1)
    (j : Fin (l+1)) (single : {s} ∈ (p j).parts) (f : X s → F)
    (hf : ∀ x, a j {s} x = f (x s)) {q : ℕ} (limit : l+1 ≤ q) : Essential T s q f := by
  let H (x : ∀ i, X i) := ∏ B ∈ (p j).parts.erase {s}, a j B x
  refine ⟨c,l,limit,fun i => p (j.succAbove i),H,?_,?_,?_⟩
  · intro x y same
    apply Finset.prod_congr rfl
    intro B hb
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hb
    apply dep j B mem
    intro i hi
    apply same
    rintro rfl
    exact ne ((p j).unique i |>.unique ⟨mem,hi⟩ ⟨single,Finset.mem_singleton_self _⟩)
  · refine ⟨fun i => a (j.succAbove i),fun i => dep (j.succAbove i),?_⟩
    intro x
    dsimp only
    rw [rep,Fin.sum_univ_succAbove _ j,← Finset.mul_prod_erase _ _ single,hf]
    exact add_sub_cancel_left _ _
  · intro h
    have le := rank_le hr ⟨_,fun i => ok (j.succAbove i),h⟩
    omega

/-- One ground space, before choosing the extension, allowed family,
    combination, optimal list, its factors or the distinguished term. -/
theorem minimum_singletons [∀ i, Nonempty (X i)] (T : J → (∀ i, X i) → F) (s : I) (q : ℕ) (hq : 0 < q) :
    ∃ W : Submodule F (X s → F), Module.finrank F W ≤ Fintype.card J * cost q (Fintype.card I - 1) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (R : Set (Pattern I)) (hr : R.Nonempty)
        (n : ℕ) (p : Fin (n+1) → Pattern I), (∀ j, p j ∈ R) →
        ∀ a, LocalFactors (X := X) (E := E) p a →
        (∀ x, (∑ j, c j * g (T j x)) = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
        rank hr (fun x => ∑ j, c j * g (T j x)) = n+1 → n+1 ≤ q →
        ∀ j, {s} ∈ (p j).parts → ∀ f : X s → E, (∀ x, a j {s} x = f (x s)) → f ∈ extendSpace g W := by
  obtain ⟨W,dim,keep⟩ := uniform_factors T s q hq
  refine ⟨W,dim,?_⟩
  intro E _ g c R hr n p ok a dep rep minim limit j single f hf
  exact keep E g f (minimum_essential _ c s hr p ok a dep rep minim j single f hf limit)

#check physical_realizes
#print axioms physical_realizes
#check minimum_essential
#print axioms minimum_essential
#check minimum_singletons
#print axioms minimum_singletons
end SliceCore.Block.Rectangular
