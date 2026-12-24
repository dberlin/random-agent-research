module

public import Tests
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
namespace SliceCore
open Classical

variable {I V R S : Type} [Fintype I] [Fintype V] [CommRing R] [CommRing S] {k : ℕ}

/-- Forget the order of the column indices chosen at the slots other than `s`. -/
def choiceSym (s : I) (f : ↥(Finset.univ.erase s) → Fin k) :
    Sym (Fin k) (Fintype.card I - 1) :=
  Sym.mk (Finset.univ.val.map f) (by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ])

variable (T : (I → V) → R) (s : I) (A : Fin k → I → V → R)

/-- The coefficient of the probe monomial indexed by `c`. Each ordered choice
contributes once, without dividing by any multiplicity. -/
def cols (c : Sym (Fin k) (Fintype.card I - 1)) (v : V) : R :=
  ∑ f : ↥(Finset.univ.erase s) → Fin k with choiceSym s f = c,
    ∑ x : I → V, if x s = v then T x * ∏ i, A (f i) i (x i) else 0

theorem cols_map (g : R →+* S) (c : Sym (Fin k) (Fintype.card I - 1)) (v : V) :
    cols (fun x => g (T x)) s (fun j i w => g (A j i w)) c v = g (cols T s A c v) := by
  simp only [cols, map_sum, apply_ite g, map_mul, map_prod, map_zero]

theorem output_probe_eq_sum_cols (t : Fin k → R) :
    output T s (probe A t) =
      ∑ c : Sym (Fin k) (Fintype.card I - 1), (c.toMultiset.map t).prod • cols T s A c := by
  have expand (x : I → V) :
      ∏ i ∈ Finset.univ.erase s, probe A t i (x i) =
        ∑ f : ↥(Finset.univ.erase s) → Fin k, ∏ i, t (f i) * A (f i) i (x i) := by
    rw [Finset.prod_subtype _ (p := fun i => i ∈ Finset.univ.erase s) (fun _ => Iff.rfl)]
    exact Fintype.prod_sum (κ := fun _ => Fin k)
      (fun (i : ↥(Finset.univ.erase s)) j => t j * A j i (x i))
  funext v
  simp only [output, expand, Finset.mul_sum, Finset.ite_sum_zero,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise Finset.univ (choiceSym (k := k) s)]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro f hf
  have weight : (c.toMultiset.map t).prod = ∏ i, t (f i) := by
    rw [← (Finset.mem_filter.mp hf).2, Finset.prod_eq_multiset_prod]
    exact congrArg Multiset.prod (Multiset.map_map t f Finset.univ.val)
  apply Finset.sum_congr rfl
  intro x _
  rw [weight, Finset.prod_mul_distrib, mul_ite, mul_zero, mul_left_comm]

theorem output_probe_mem_span_cols (t : Fin k → R) :
    output T s (probe A t) ∈ Submodule.span R (Set.range (cols T s A)) := by
  rw [output_probe_eq_sum_cols]
  exact Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self c))

#print axioms output_probe_eq_sum_cols
#print axioms output_probe_mem_span_cols
#print axioms cols_map

end SliceCore
