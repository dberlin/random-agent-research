module

public import Residual
public import FreeProbes
public import SymColumns

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial

variable {I V J F : Type} [Fintype I] [Fintype V] [Field F] {k : ℕ}

abbrev Vars (k : ℕ) (I V : Type) := Fin k × I × V
abbrev Poly (k : ℕ) (I V F : Type) [Field F] := MvPolynomial (Vars k I V) F
abbrev Words (k : ℕ) (I : Type) [Fintype I] := Sym (Fin k) (Fintype.card I - 1)

def generic (k : ℕ) (T : (I → V) → F) (s : I) : Words k I → V → Poly k I V F :=
  cols (fun x => C (T x)) s (fun j i v => X (j,i,v))

theorem kill_span {R B : Type} [CommRing R] [Fintype B] {A : B → V → R} {p y : V → R}
    (hp : ∀ j, p ⬝ᵥ A j = 0) (hy : y ∈ Submodule.span R (Set.range A)) : p ⬝ᵥ y = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  rw [dotProduct_sum]
  simp only [dotProduct_smul, hp, smul_zero, Finset.sum_const_zero]

/-- One polynomial row relation annihilates every residual whose input cost
plus output dimension fits the budget. Each residual uses its own specialization. -/
theorem relation [Fintype J] {T : (I → V) → F} {s : I} {p : V → Poly k I V F}
    (hp : ∀ c, p ⬝ᵥ generic k T s c = 0) (slot : J → I) (f : J → V → F)
    (budget : Fintype.card J + Module.finrank F (residual T s slot f) ≤ k)
    {y : V → F} (hy : y ∈ residual T s slot f) : p ⬝ᵥ constVec (Vars k I V) y = 0 := by
  let m := Module.finrank F (residual T s slot f)
  obtain ⟨b, hb, span, li⟩ := Submodule.exists_fun_fin_finrank_span_eq F
    {u | ∃ h, Meets slot f h ∧ output T s h = u}
  change Submodule.span F (Set.range b) = residual T s slot f at span
  choose h hh he using hb
  obtain ⟨t, z, meets, spec⟩ := freeProbes slot f budget h hh
  let A (j : Fin k) (i : I) (v : V) : Poly k I V F := X (j,i,v)
  let Y (a : Fin m) := output (fun x => C (T x)) s (probe A (t a))
  have ev (a : Fin m) (v : V) : eval z (Y a v) = b a v := by
    rw [← he a]
    simp only [Y, A, output, map_sum, apply_ite (eval z), map_mul, map_prod, eval_C,
      map_zero, spec]
  have kill (a : Fin m) : p ⬝ᵥ Y a = 0 :=
    kill_span hp (output_probe_mem_span_cols _ _ A (t a))
  have all := specialize_basis li Y (fun a => output_lift (meets a) span) z ev p kill
  rw [← span] at hy
  exact kill_span (A := fun a => constVec (Vars k I V) (b a)) all (lift_span hy)

#print axioms relation
end SliceCore
