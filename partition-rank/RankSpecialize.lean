module

public import RankGraph
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Finset

variable {I X E F σ : Type*} [Field F] {l r : E → I} {n : ℕ}

/-- A flattened presentation permits a different cut in each term. The
indexing type is not tied to the universe of any of the slots. -/
def Products {R : Type*} [CommRing R] (T : (I → X) → R) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (S : J → Set I) (A B : J → (I → X) → R),
    Fintype.card J ≤ n ∧ (∀ j, (S j).Nonempty ∧ (S j)ᶜ.Nonempty ∧
      On (S j) (A j) ∧ On (S j)ᶜ (B j)) ∧ ∀ x, T x = ∑ j, A j x * B j x

theorem Cost.products {T : (I → X) → F} (h : Cost T n) : Products T n := by
  induction h with
  | zero =>
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,by simp,fun j => j.elim,?_⟩
    intro x; simp
  | @term S f g hl hr hf hg =>
    exact ⟨Unit,inferInstance,fun _ => S,fun _ => f,fun _ => g,by simp,
      fun _ => ⟨hl,hr,hf,hg⟩,fun _ => by simp⟩
  | add _ _ ih ig =>
    obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := ih
    obtain ⟨K,instK,R,C,D,hK,hR,f⟩ := ig
    refine ⟨J ⊕ K,inferInstance,Sum.elim S R,Sum.elim A C,Sum.elim B D,?_,?_,?_⟩
    · rw [Fintype.card_sum]; exact Nat.add_le_add hJ hK
    · rintro (j|k)
      · exact hS j
      · exact hR k
    · intro x
      rw [Pi.add_apply,e,f,Fintype.sum_sum_type]
      rfl
  | mono _ le ih =>
    obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := ih
    exact ⟨J,instJ,S,A,B,hJ.trans le,hS,e⟩

theorem Products.cost {T : (I → X) → F} (h : Products T n) : Cost T n := by
  obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := h
  have aux (s : Finset J) : Cost (fun x => ∑ j ∈ s, A j x * B j x) s.card := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty]; exact Cost.zero
    | @insert j s hj ih =>
      obtain ⟨hl,hr,hf,hg⟩ := hS j
      simp only [sum_insert hj,card_insert_of_notMem hj, Nat.add_comm s.card]
      exact (Cost.term hl hr hf hg).add ih
  rw [funext e]
  exact (aux univ).mono (by simpa using hJ)

abbrev RatFamily (σ F : Type*) [Field F] := FractionRing (MvPolynomial σ F)

open MvPolynomial in
theorem regularPoint [Infinite F] {d : MvPolynomial σ F} (hd : d ≠ 0) :
    ∃ a : σ → F, eval a d ≠ 0 := by
  by_contra! h
  exact hd (MvPolynomial.funext (fun a => by rw [h a,map_zero]))

section Denominators
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private theorem clearFamily (R : Type*) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] {Y : Type*} [Finite Y] (f : Y → K) :
    ∃ (d : R) (p : Y → R), d ≠ 0 ∧ ∀ y, algebraMap R K (p y) = algebraMap R K d * f y := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  have h (y : Y) : ∃ p : R, algebraMap R K p = algebraMap R K d.val * f y := by
    obtain ⟨p,hp⟩ := hd y
    exact ⟨p,by rw [hp,Algebra.smul_def]⟩
  choose p hp using h
  exact ⟨d.val,p,mem_nonZeroDivisors_iff_ne_zero.mp d.property,hp⟩

/-- One denominator for the entire certificate, not a separate choice of
regular point per cut, assignment or specified coordinate. -/
theorem clearCompletion [Finite I] [Finite X] (P : (I → X) → R)
    (h : Completes l r (fun x => algebraMap R K (P x)) n) :
    ∃ (d : R) (Q : (I → X) → R), d ≠ 0 ∧ Products Q n ∧
      ∀ x, Valid l r x → Q x = d * P x := by
  obtain ⟨T,hT,eq⟩ := h
  obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := hT.products
  obtain ⟨a,U,ha,hu⟩ := clearFamily R (fun z : J × (I → X) => A z.1 z.2)
  obtain ⟨b,V,hb,hv⟩ := clearFamily R (fun z : J × (I → X) => B z.1 z.2)
  let Q (x : I → X) := ∑ j, U (j,x) * V (j,x)
  refine ⟨a*b,Q,mul_ne_zero ha hb,?_,?_⟩
  · refine ⟨J,instJ,S,fun j x => U (j,x),fun j x => V (j,x),hJ,?_,fun _ => rfl⟩
    intro j
    obtain ⟨hl,hr,hf,hg⟩ := hS j
    refine ⟨hl,hr,?_,?_⟩
    · intro x y hxy
      apply IsFractionRing.injective R K
      simp only [hu,hf x y hxy]
    · intro x y hxy
      apply IsFractionRing.injective R K
      simp only [hv,hg x y hxy]
  · intro x hx
    apply IsFractionRing.injective R K
    have hx' : T x = algebraMap R K (P x) := eq x hx
    rw [map_mul,← hx',e,map_mul,mul_sum]
    unfold Q
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    simp only [map_mul,hu,hv]
    ring

end Denominators

/-- Rational completion of an array of constants descends without loss to
an infinite ground field. -/
theorem specialize [Infinite F] [Finite I] [Finite X] (σ : Type*)
    (T : (I → X) → F)
    (h : Completes l r (fun x => algebraMap (MvPolynomial σ F) (RatFamily σ F)
      (MvPolynomial.C (T x))) n) : Completes l r T n := by
  obtain ⟨d,Q,hd,hq,eq⟩ := clearCompletion (fun x => MvPolynomial.C (σ := σ) (T x)) h
  obtain ⟨a,ha⟩ := regularPoint hd
  obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := hq
  let ev := MvPolynomial.eval a
  let U (x : I → X) := ev (Q x) / ev d
  have hu : Products U n := by
    refine ⟨J,instJ,S,fun j x => ev (A j x), fun j x => ev (B j x) / ev d,hJ,?_,?_⟩
    · intro j
      obtain ⟨hl,hr,hf,hg⟩ := hS j
      exact ⟨hl,hr,fun x y he => congrArg ev (hf x y he),
        fun x y he => congrArg (fun p => ev p / ev d) (hg x y he)⟩
    · intro x
      simp only [U,e,map_sum,map_mul,div_eq_mul_inv,sum_mul,mul_assoc]
  refine ⟨U,hu.cost,?_⟩
  intro x hx
  simp only [U,eq x hx,ev,map_mul,MvPolynomial.eval_C]
  exact mul_div_cancel_left₀ _ ha

end PartitionRank
end
