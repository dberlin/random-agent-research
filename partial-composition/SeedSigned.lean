module

public import TermTransfer

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {w : ℕ}

/-- An indexed sublist, so that equal conjunctions at different indices
    still contribute twice. -/
def signed (F : J → Finset (I × Bool)) (s σ : Cube J) (x : Cube I) :=
  ∑ j ∈ hits (live F x) s, sgn (σ j)

theorem exact_signed {F : J → Finset (I × Bool)} (hw : ∀ i, (F i).card ≤ w) (s σ : Cube J) :
    Deg (ordinary I).coord w (signed F s σ) ∧ ∀ x b,
      colored (live F) s σ x = some b → signed F s σ x = sgn b := by
  constructor
  · have eq : signed F s σ = fun x =>
        ∑ j ∈ univ.filter (fun j => s j = true), sgn (σ j)*mask (live F) j x := by
      funext x
      have sets : hits (live F x) s = (univ.filter (fun j => s j = true)).filter (· ∈ live F x) := by
        ext i; simp [hits,and_comm]
      rw [signed,sets,sum_filter]
      simp only [mask,mul_ite,mul_one,mul_zero]
    rw [eq]
    exact Deg.sum _ (fun j x => sgn (σ j)*mask (live F) j x)
      (fun j _ => (literal_degree hw j).smul _)
  · intro x b h
    unfold colored at h
    split at h
    · rename_i one
      rw [signed,one.choose_spec,sum_singleton,Option.some.inj h]
    contradiction

/-- A bounded-degree separation together with a certificate polynomial
    for the very same occurrence list. -/
def Separation (I : Type) [Fintype I] (M w : ℕ) (d : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (F : J → Finset (I × Bool)) (s σ : Cube J),
    Fintype.card J ≤ M ∧ (∀ i, (F i).card ≤ w) ∧ d ≤ (bdeg (colored (live F) s σ):ℝ) ∧
    Deg (ordinary I).coord w (signed F s σ) ∧
    ∀ x b, colored (live F) s σ x = some b → signed F s σ x = sgn b

end PartialComposition.Isolation.Seed
