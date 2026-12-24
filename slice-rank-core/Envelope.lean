module

public import Descent

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F J : Type} [Field F] [Fintype V]

/-- Scalar extension in the ambient space of functions, without requiring an Algebra instance. -/
def extendSpace {E : Type} [Field E] (g : F →+* E) (W : Submodule F (V → F)) :=
  Submodule.span E (Set.range fun y : W => fun v => g (y.val v))

theorem coefficient_mem {E : Type} [Field E] (g : F →+* E) (W : Submodule F (V → F))
    (f : V → E) (all : ∀ p : E →+ F, (∀ a x, p (g a * x) = a * p x) → (fun v => p (f v)) ∈ W) :
    f ∈ extendSpace g W := by
  let := g.toAlgebra
  let U := Submodule.span F (Set.range f)
  have : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range f)
  let b := Module.finBasis F U
  choose d hd using fun j => (b.coord j).exists_extend
  have linear (j : Fin (Module.finrank F U)) (a : F) (x : E) : d j (g a * x) = a * d j x :=
    (d j).map_smul a x
  let y (j : Fin (Module.finrank F U)) : W := ⟨fun v => d j (f v), all (d j).toAddMonoidHom (linear j)⟩
  have eq : f = ∑ j, (b j).val • (fun v => g ((y j).val v)) := by
    funext v
    let x : U := ⟨f v, Submodule.subset_span (Set.mem_range_self v)⟩
    have e := congrArg U.subtype (b.sum_repr x)
    have he (j : Fin (Module.finrank F U)) : (y j).val v = b.repr x j :=
      DFunLike.congr_fun (hd j) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, mul_comm (b _).val]
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e.symm
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y j, rfl⟩)

variable [Fintype I] [Nonempty V] [Fintype J]

/-- One ground-field space contains all one-dimensional quotient profiles, after
arbitrary scalar extension, even with varying generators and varying mixtures. -/
theorem envelope (T : J → Table I V F) (s : I) (t : ℕ) :
    ∃ W : Submodule F (V → F), Module.finrank F W ≤ Fintype.card J * cost (t+1) (Fintype.card I - 1) ∧
    ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) {n : ℕ}, n ≤ t →
      ∀ G : System (Finset.univ.erase s) V E n, ∀ H : Table I V E,
        On (Finset.univ.erase s) H → H ∉ G.space → ∀ f : V → E,
        (∀ v, rows s (fun x => ∑ j, c j * g (T j x)) v - f v • H ∈ G.space) →
        f ∈ extendSpace g W := by
  let A := Finset.univ.erase s
  let R (j : J) := rows s (T j)
  have dep (j : J) (v : V) : On A (R j v) := by
    have full : On Finset.univ (T j) := fun x y e => congrArg (T j)
      (funext fun i => e i (Finset.mem_univ _))
    exact full.row s v
  have cap := coefficient_bound A t R dep
  rw [show A.card = Fintype.card I - 1 by simp [A, Finset.card_erase_of_mem]] at cap
  refine ⟨_, cap, ?_⟩
  intro E _ g c n len G H active out f mem
  apply coefficient_mem
  intro p lin
  apply Submodule.subset_span
  refine ⟨E, inferInstance, g, c, n, len, G, H, f, p, active, out, ?_, lin, fun _ => rfl⟩
  intro v
  have eq : (∑ j, c j • (fun x => g (R j v x))) = rows s (fun x => ∑ j, c j * g (T j x)) v := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [eq]
  exact mem v

#check envelope
#print axioms coefficient_mem
#print axioms envelope
end SliceCore.Block
