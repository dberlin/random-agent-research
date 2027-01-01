module

public import PromisePopulationLocal
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity Spectral BinExtraction Weighted Equiv.Perm
open scoped Classical
variable {I : Type} {J : I → Type} {w : I → ℕ} {f : Promise (Cube I)}
    {D h j d B : ℕ} {c : I → Fin h}

/-- Populations are indexed independently within each *actual* dyadic
price class, not within the artificial floor or overflow bin. -/
def Symmetric (w : I → ℕ) (f : Promise (Cube I)) (c : I → Fin h) :=
  ∀ σ : Equiv.Perm I, (∀ i, c (σ i) = c i) → (∀ i, Nat.log 2 (w (σ i)) = Nat.log 2 (w i)) →
    ∀ z, f (z ∘ σ) = f z

abbrev localColor (c : I → Fin h) (D : ℕ) (w : I → ℕ) (j : ℕ) : Band D w j → Fin h := fun i => c i.val

lemma lift_rotation (sym : Symmetric w f c)
    (e : rotations (localColor c D w j)) (endpoint : j = 0 ∨ j = topBin D → e = 1)
    (z : Cube I) : ∃ y : Cube I, f y = f z ∧
      (∀ i, bucket D (w i) ≠ j → y i = z i) ∧
      restrictSigns (D:=D) (w:=w) (j:=j) y = restrictSigns z ∘ e.val := by
  by_cases stop : j = 0 ∨ j = topBin D
  · rw [endpoint stop]; exact ⟨z,rfl,fun _ _ => rfl,rfl⟩
  let σ := ofSubtype e.val
  have out (i : I) (hi : bucket D (w i) ≠ j) : σ i = i := ofSubtype_apply_of_not_mem _ hi
  have inside (i : I) (hi : bucket D (w i) = j) : σ i = (e.val ⟨i,hi⟩).val :=
    ofSubtype_apply_of_mem e.val (show (fun a => bucket D (w a) = j) i from hi)
  have exactLog (i : Band D w j) : Nat.log 2 (w i.val) = j+34 := by
    have eq := i.property
    unfold bucket at eq
    unfold topBin at stop
    omega
  refine ⟨z ∘ σ,sym σ ?_ ?_ z,fun i hi => congrArg z (out i hi),?_⟩
  · intro i
    by_cases hi : bucket D (w i) = j
    · rw [inside i hi]; exact e.property ⟨i,hi⟩
    rw [out i hi]
  · intro i
    by_cases hi : bucket D (w i) = j
    · rw [inside i hi,exactLog (e.val ⟨i,hi⟩),exactLog ⟨i,hi⟩]
    rw [out i hi]
  funext i
  exact congrArg z (inside i.val i.property)

variable [Fintype I] [∀ i, Fintype (J i)]

lemma term {K : Kernel (Group J D w j)} (ok : efficient D h j w K)
    {k : ℕ} {a : Cube I → ℝ} (ha : Budget w bit k a)
    {p : Blocks J → Blocks (Group J D w j) → ℝ}
    (s : Split (blocks J).coord (blocks (Group J D w j)).coord d p)
    (le : d ≤ D) (cap : 8^2*k + rate 8*d ≤ B) :
    Mix w J 8 D (B+fee D h j) (fun z x => act K (fun y => a z * p x y) (restrictSigns z)) := by
  induction s with
  | add _ _ f g =>
    simp only [act,mul_add,sum_add_distrib]
    exact .add (f le cap) (g le cap)
  | @term m n d u v f g joint =>
    obtain ⟨l,b,price⟩ := ok n (by omega) v g
    have charge : 8^2*(k+l) + rate 8*m ≤ B + fee D h j := by
      have bound := Nat.mul_le_mul_left (rate 8) joint
      rw [Nat.mul_add] at bound ⊢
      omega
    convert Mix.term (ha.mul b) f (show m ≤ D by omega) charge using 1
    funext z x
    unfold act
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun y _ => by ring

lemma advance {K : Kernel (Group J D w j)} (ok : efficient D h j w K)
    {p} (mix : Mix w J 8 D B p) : Mix w J 8 D (B+fee D h j) (process K p) := by
  induction mix with
  | term a b u v => exact term ok a (split_plug b) u v
  | add _ _ f g =>
    convert Mix.add f g using 1
    funext z x
    simp only [process,act,mul_add,sum_add_distrib]

end PartialComposition.Population
