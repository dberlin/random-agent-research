module

public import TriMeanLaw
public import RankValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace SliceCore.TriMean
open Classical Module

variable {F X Y Z : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Lift a quotient basis and keep the residual in the specified subspace. -/
private theorem split_axis [FiniteDimensional F X] (U : Submodule F X) :
    ∃ (p : X → U) (e : Fin (codim U) → X) (c : Fin (codim U) → X → F),
      ∀ x, x = (p x : X) + ∑ j, c j x • e j := by
  let b := finBasis F (X ⧸ U)
  choose e he using fun j => U.mkQ_surjective (b j)
  let c := fun j x => b.repr (U.mkQ x) j
  have mem (x : X) : x - (∑ j, c j x • e j) ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change U.mkQ (x - (∑ j, c j x • e j)) = 0
    rw [map_sub, map_sum]
    simp only [map_smul, he, c, b.sum_repr, sub_self]
  exact ⟨fun x => ⟨_,mem x⟩,e,c,fun x => (sub_add_cancel x _).symm⟩

variable {A : Fin 3 → Type} [∀ i, Fintype (A i)]
    (T : X →ₗ[F] Y →ₗ[F] Dual F Z)

/-- Decompose the actual rectangular table. The coordinate lists need not
be bases; evaluating on any finite lists gives the same upper bound. -/
theorem slice_of_vanish [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
    (P : A 0 → X) (Q : A 1 → Y) (R : A 2 → Z)
    (U : Submodule F X) (V : Submodule F Y) (W : Submodule F Z) (h : Vanishes T U V W) :
    Rect.rank (A := A) (fun t => T (P (t 0)) (Q (t 1)) (R (t 2))) ≤
      codim U + codim V + codim W := by
  obtain ⟨p,e,a,hx⟩ := split_axis U
  obtain ⟨q,f,b,hy⟩ := split_axis V
  obtain ⟨k,g,c,hz⟩ := split_axis W
  let J := (Fin (codim U) ⊕ Fin (codim V)) ⊕ Fin (codim W)
  let slot : J → Fin 3 := Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
  let factor : ∀ j, A (slot j) → F := fun j => match j with
    | .inl (.inl i) => fun v => a i (P v)
    | .inl (.inr i) => fun v => b i (Q v)
    | .inr i => fun v => c i (R v)
  let rest : J → (∀ i, A i) → F := fun j t => match j with
    | .inl (.inl i) => T (e i) (Q (t 1)) (R (t 2))
    | .inl (.inr i) => T (p (P (t 0))) (f i) (R (t 2))
    | .inr i => T (p (P (t 0))) (q (Q (t 1))) (g i)
  have away (j : J) (t u : ∀ i, A i) (same : ∀ i, i ≠ slot j → t i = u i) :
      rest j t = rest j u := by
    rcases j with ((i|i)|i) <;> dsimp [slot] at same
    · simp only [rest, same 1 (by decide), same 2 (by decide)]
    · simp only [rest, same 0 (by decide), same 2 (by decide)]
    · simp only [rest, same 0 (by decide), same 1 (by decide)]
  have total (x : X) (y : Y) (z : Z) : T x y z =
      (∑ i, a i x * T (e i) y z) + (∑ i, b i y * T (p x) (f i) z) +
      (∑ i, c i z * T (p x) (q y) (g i)) := by
    have tx := congrArg (fun v => T v y z) (hx x)
    have ty := congrArg (fun v => T (p x) v z) (hy y)
    have tz := congrArg (fun v => T (p x) (q y) v) (hz z)
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at tx ty tz
    rw [tx, ty, tz, h _ (p x).property _ (q y).property _ (k z).property]
    ring
  let E := (Fintype.equivFin J).symm
  have size : codim U + codim V + codim W = Fintype.card J := by
    simp only [J, Fintype.card_sum, Fintype.card_fin]
  rw [size]
  refine (Rect.has_rank _).2 _ ⟨⟨fun j => slot (E j),fun j => factor (E j),
    fun j => rest (E j),fun j => away (E j),?_⟩⟩
  intro t
  rw [Equiv.sum_comp E (fun j => factor j (t (slot j)) * rest j t),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact total _ _ _

/-- Theorem 29, strict slice bound. In particular P, Q and R may be the
three bases in which the coefficient tensor is given. -/
theorem strict_slice [Fintype F] [Fintype X] [Fintype Y] [FiniteDimensional F Z]
    (ht : T ≠ 0) (P : A 0 → X) (Q : A 1 → Y) (R : A 2 → Z) :
    (Rect.rank (A := A) (fun t => T (P (t 0)) (Q (t 1)) (R (t 2))) : ℝ) <
      3 * analyticRank T := by
  obtain ⟨U,V,W,h,_,strict⟩ := weighted T 1 1 1 zero_le_one zero_le_one zero_le_one
  have bound := strict (by norm_num) ht
  norm_num at bound
  exact lt_of_le_of_lt (by exact_mod_cast slice_of_vanish T P Q R U V W h) bound

#check slice_of_vanish
#print axioms slice_of_vanish
#check strict_slice
#print axioms strict_slice
end SliceCore.TriMean
end
