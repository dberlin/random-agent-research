module

public import PromiseAdaptiveBill

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


variable {J : I → Type} [∀ i, Fintype (J i)] {g : ∀ i, Promise (Cube (J i))}
    {f : Promise (Cube I)} {δ : ℕ → ℝ}

def precisions (g : ∀ i, Promise (Cube (J i))) (δ : ℕ → ℝ) (i : I) :=
  SmallError.cost (ordinary (J i)) (g i) (δ (slot (actual g) i))

def Admissible (w : I → ℕ) (p : Cube I → ℝ) (δ : ℕ → ℝ) :=
  ∀ j ∈ bands w p, 0 ≤ δ j ∧ δ j ≤ 1/64

omit [Fintype I] [∀ i,Fintype (J i)] in
lemma lift_block (i : I) {p : Cube (J i) → ℝ} (d : Deg (ordinary (J i)).coord D p) :
    Deg (blocks J).coord D (fun z => p (z i)) := by
  have v (j : J i) : Deg (blocks J).coord 1 (fun z => (ordinary (J i)).coord j (z i)) :=
    Deg.var (x:=(blocks J).coord) ⟨i,j⟩
  simpa only [Nat.mul_one] using d.subst (fun z : Blocks J => z i) v

lemma provide (all : Defined g) (choices : Admissible (actual g) p δ) :
    ∃ (v : I → Blocks J → Bool) (u : ℕ → I → Blocks J → ℝ),
      (∀ x, complete g x (fun i => v i x)) ∧
      (∀ i ∈ used p, Deg (blocks J).coord (precisions g δ i) (u (slot (actual g) i) i)) ∧
      (∀ j ∈ bands (actual g) p, ∀ i z, Accurate (v i z) (δ j) (u j i z)) := by
  choose r hr using all
  let v (i : I) (x : Blocks J) := r i (x i)
  have poly (i : I) (hi : i ∈ used p) : ∃ q,
      Approx (ordinary (J i)) (g i) (precisions g δ i) q (1-2*δ (slot (actual g) i)) :=
    SmallError.optimal _ _ (choices _ (mem_image_of_mem _ hi)).1
  choose q hq using poly
  let u (j : ℕ) (i : I) (z : Blocks J) :=
    if h : i ∈ used p ∧ slot (actual g) i = j then q i h.1 (z i) else sgn (v i z)
  refine ⟨v,u,fun x i => hr i (x i),?_,?_⟩
  · intro i hi
    have e : u (slot (actual g) i) i = fun z => q i hi (z i) := by
      funext z
      exact dite_eq_left (And.intro hi rfl)
    rw [e]
    exact lift_block i (hq i hi).1
  · intro j hj i z
    obtain ⟨lo,small⟩ := choices j hj
    unfold u
    by_cases h : i ∈ used p ∧ slot (actual g) i = j
    · rw [dite_eq_left h]
      obtain ⟨hi,rfl⟩ := h
      exact ⟨lo,small,(hq i hi).2.1 _,(hq i hi).2.2 _ _ (hr i _)⟩
    rw [dite_eq_right h]
    exact ⟨lo,small,(abs_sgn _).le,by rw [← sq,sgn_sq]; linarith⟩

/-- This approximation is uniform on *all* raw inputs. No outer legality
hypothesis is made here. -/
theorem supplied (hp : Budget (actual g) bit D p) (unit : ∀ z, |p z| ≤ 1)
    (all : Defined g) (choices : Admissible (actual g) p δ) :
    ∃ q, Deg (blocks J).coord (bill D (actual g) p δ (precisions g δ)) q ∧
      ∀ x, ∃ y, complete g x y ∧ |p y-q x| ≤ 1/128 := by
  obtain ⟨v,u,hv,hd,ha⟩ := provide all choices
  refine ⟨_,synthesis_degree D δ _ _ u v hd,fun x => ⟨_,hv x,?_⟩⟩
  exact synthesis_error hp unit δ (fun _ h => (choices _ h).1) u v ha x

end PartialComposition.Adaptive
