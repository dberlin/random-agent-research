module

public import RankKaram
public import RankDescent
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness

universe u
variable {E I X : Type*} {F : Type u} [Field F] [Fintype I] [Nontrivial I] [Fintype X]

abbrev Line (F : Type u) [Field F] := RatFamily Unit F

def toLine (F : Type u) [Field F] : F →+* Line F :=
  (algebraMap (MvPolynomial Unit F) (Line F)).comp MvPolynomial.C

theorem infiniteLine (F : Type u) [Field F] : Infinite (Line F) :=
  Infinite.of_injective (algebraMap (MvPolynomial Unit F) (Line F))
    (IsFractionRing.injective _ _)

/-- The finite-field extension inequality of Chen–Ye v2, Corollary 7.4,
restricted to one indeterminate. `A d` is an integer upper bound on their
Theorem 1.1 constant. The tensor here is fully specified. -/
def Stability (A : ℕ → ℕ) (I X : Type*) [Fintype I] : Prop :=
  ∀ (F : Type u) [Field F] [Finite F], 2 ≤ Fintype.card I →
    ∀ (T : (I → X) → F) (n : ℕ), Cost (toLine F ∘ T) n →
      Cost T ((Fintype.card I - 1) * A (Fintype.card I) * n)

omit [Fintype X] in
theorem Fits.stable [Finite F] {A : ℕ → ℕ} (cy : Stability.{u} A I X)
    {T : (I → X) → F} {B : I → Set X} {n : ℕ} (h : Fits (toLine F ∘ T) B n) :
    Fits T B ((Fintype.card I - 1) * A (Fintype.card I) * n) := by
  obtain ⟨U,hu,eq⟩ := h
  have e : PartitionRank.pad B U = toLine F ∘ PartitionRank.pad B T := by
    funext x
    by_cases hx : Accepts B x
    · simp only [PartitionRank.pad,hx,↓reduceIte,eq x hx,Function.comp_apply]
    · simp [PartitionRank.pad,hx]
  have cost := hu.pad B
  rw [e] at cost
  exact ⟨_,cy F Fintype.one_lt_card _ _ cost,fun x hx => ite_eq_left hx⟩

def liftLoss (A : ℕ → ℕ) (d : ℕ) := (d * A (d+1)) * (2 * linearLoss d)

/-- Lemma F1. Descend the completely specified padded selector, not the
completion on the unspecified diagonal used to construct it. -/
theorem finite_lift [Finite F] {A : ℕ → ℕ} (cy : Stability.{u} A (Option I) X)
    {l r : E → I} (e : E) (ne : l e ≠ r e) {T : (I → X) → F} {n : ℕ}
    (h : BoxBound l r T n) :
    BoxBound (reduced l e) (reduced r e) (selector (l e) (r e) T)
      (liftLoss A (Fintype.card I) * n) := by
  intro B hb
  let Y := B ∘ some
  let U := pad Y T
  let i := fun _ : Unit => l e
  let j := fun _ : Unit => r e
  have boxes : BoxBound i j U n := by
    intro D hd
    apply Fits.pad
    apply h
    intro a
    by_cases eq : a = e
    · subst a
      exact (hd ()).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hb ⟨a,eq⟩).mono Set.inter_subset_left Set.inter_subset_left
  let := infiniteLine F
  have bound : Fintype.card Unit ≤ Fintype.card I * Fintype.card I := by
    rw [Fintype.card_unit]; exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  obtain ⟨V,hv,agree⟩ := comparison i j (fun _ => ne) bound _ n (boxes.map (toLine F))
  have se : selector (l e) (r e) V = toLine F ∘ selector (l e) (r e) U := by
    funext y
    by_cases he : y (some (l e)) = y (some (r e))
    · simp [selector,mark,he]
    · have eq := agree (y ∘ some) (fun _ => he)
      simp only [selector,mark,Pi.sub_apply,Function.comp_apply,map_sub,map_mul,apply_ite (toLine F),
        map_zero,map_one,eq]
  have cost := hv.selector (l e) (r e)
  rw [se] at cost
  have ret := cy F Fintype.one_lt_card _ _ cost
  rw [Fintype.card_option,Nat.add_sub_cancel,← Nat.mul_assoc 2,← Nat.mul_assoc] at ret
  refine ⟨_,ret,fun y hy => ?_⟩
  have ok : Accepts Y (y ∘ some) := fun t => hy (some t)
  simp only [selector,mark,Pi.sub_apply,U,pad,ok,↓reduceIte]

omit [Fintype I] [Nontrivial I] [Fintype X] in
/-- A field-size threshold fixed in advance costs only a constant factor:
one extension, then a single projection of the resulting presentation. -/
theorem enlarge_once [Finite F] {l r : E → I} (Q C : ℕ)
    (large : ∀ (K : Type) [Field K] [Finite K], Q ≤ Nat.card K →
      ∀ (T : (I → X) → K) (n : ℕ), BoxBound l r T n → Completes l r T (C*n))
    (T : (I → X) → F) (n : ℕ) (h : BoxBound l r T n) :
    Completes l r T ((Q+1)*C*n) := by
  let := Fintype.ofFinite F
  obtain ⟨p,hp,_,prime,_⟩ := FiniteField.card' F
  let : Fact p.Prime := ⟨prime⟩
  let K := FiniteField.Extension F p (Q+1)
  have size : Q ≤ Nat.card K := by
    rw [FiniteField.natCard_extension]
    exact (Nat.le_succ _).trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (Finite.one_lt_card (α := F)) _))
  have c := large K size _ n (h.map (algebraMap F K))
  have ret := descend T c
  rw [FiniteField.finrank_extension,← Nat.mul_assoc] at ret
  exact ret

end PartitionRank
end
