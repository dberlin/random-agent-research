module

public import BandMap

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band
open Classical Module
variable {F X I J : Type} [Field F] [PartialOrder I]

/-- Restrict a physical table to one portion. -/
def readPart (D : Finset X) : (X → F) →ₗ[F] (↥D → F) :=
  LinearMap.funLeft F F Subtype.val

/-- Earlier portions need not be a chain: different arms and bands may share
one initial cube but have independent continuations. -/
def unseen (D : I → Finset X) (W : Submodule F (X → F)) (i : I) :
    Submodule F (X → F) where
  carrier := {v | v ∈ W ∧ ∀ k < i, ∀ x ∈ D k, v x = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨h,u⟩ ⟨g,v⟩ => ⟨W.add_mem h g, fun k hk x hx => by
    rw [Pi.add_apply,u k hk x hx,v k hk x hx,zero_add]⟩
  smul_mem' := fun a _ ⟨h,u⟩ => ⟨W.smul_mem a h, fun k hk x hx => by
    rw [Pi.smul_apply,u k hk x hx,smul_zero]⟩

variable [Fintype I] [Fintype J]

/-- A single map for a finite collection of differently truncated observations.
The cost is the sum of the conditional ranks, maximized separately at each
portion over just those spaces that require it. -/
theorem conditional_probe (B : Subfield F) [Infinite B] (W : J → Submodule F (X → F))
    (D : I → Finset X) (need : J → Set I) (lower : ∀ j, IsLowerSet (need j))
    (n : I → ℕ) (small : ∀ i j, i ∈ need j →
      finrank F ((unseen D (W j) i).map (readPart (D i))) ≤ n i) :
    ∃ P : (X → F) →ₗ[F] ((Σ i, Fin (n i)) → F),
      (∀ j v, v ∈ W j → P v = 0 → ∀ i ∈ need j, ∀ x ∈ D i, v x = 0) ∧
      (∀ v : X → F, (∀ x, v x ∈ B) → ∀ a, P v a ∈ B) ∧
      Fintype.card (Σ i, Fin (n i)) = ∑ i, n i := by
  choose L test base using fun i => band_map B
    (fun j : {j // i ∈ need j} => (unseen D (W j.val) i).map (readPart (D i)))
    (n i) (fun j => small i j.val j.property)
  let P : (X → F) →ₗ[F] ((Σ i, Fin (n i)) → F) := LinearMap.pi fun a =>
    (LinearMap.proj a.2).comp ((L a.1).comp (readPart (D a.1)))
  refine ⟨P, ?_, fun v hv a => base a.1 _ (fun x => hv x.val) a.2, by simp [Fintype.card_sigma]⟩
  intro j v hv hz i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi x hx
    have mem : v ∈ unseen D (W j) i := ⟨hv,fun k hk => ih k hk (lower j hk.le hi)⟩
    have z : L i (readPart (D i) v) = 0 := funext fun r => congrFun hz ⟨i,r⟩
    exact congrFun (test i ⟨j,hi⟩ _ (Submodule.mem_map_of_mem mem) z) ⟨x,hx⟩

#check conditional_probe
#print axioms conditional_probe
end SliceCore.Block.Band
