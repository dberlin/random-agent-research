module

public import PromiseExtractionRestore

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open Spectral ParityReset
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D j : ℕ} {S : Finset ℕ}

/-- A single numeric multiplicative factor, independent of all arities,
weights, occupied bins, and the degree. -/
def multiplier := 6*charge

omit [Fintype I] in
lemma empty_price [IsEmpty I] (w : I → ℕ) (f : Promise (Cube I)) : price w f ≤ 0 := by
  let z : Cube I := fun _ => true
  let y := (f z).getD true
  apply Nat.sInf_le (s:=costs w f)
  refine ⟨_,Budget.const (sgn y),fun _ => (abs_sgn y).le,?_⟩
  intro x b e
  have eq : x = z := Subsingleton.elim _ _
  rw [eq] at e
  have hy : y = b := by simp [y,e]
  rw [hy,← sq,sgn_sq]
  norm_num

/-- Sharp linear dependence on the actual occupied dyadic prices, for
arbitrary outer promises and arbitrary nonconstant inner promises. -/
theorem reverse_weighted (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    price (actual g) f ≤ multiplier * (occupied (actual g)).card *
      degree (blocks J) (composition f g) := by
  cases isEmpty_or_nonempty I with
  | inl e => exact (empty_price (actual g) f).trans (Nat.zero_le _)
  | inr e =>
    let D := degree (blocks J) (composition f g)
    obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
    have jp : 0 < (occupied (actual g)).card := card_pos.mpr (univ_nonempty.image _)
    have s := card_stages D (actual g)
    calc
      _ ≤ 3*((stages D (actual g)).card+1)*(D*charge) := extracted both h
      _ ≤ 3*(2*(occupied (actual g)).card)*(D*charge) := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (by omega)
      _ = multiplier * (occupied (actual g)).card * D := by unfold multiplier; ring

theorem reverse_wildcard (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    price (actual g) f ≤ multiplier * (occupied (actual g)).card *
      degree (blocks J) (wildcard f g) :=
  (reverse_weighted f g both).trans (Nat.mul_le_mul_left _
    (degree_mono _ (composition_le_wildcard f g)))

/-- On total inputs the same integer is the least real weighted degree
of the intrinsic multilinear polynomial and applies to either convention. -/
theorem total_reverse (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (total : ∀ x, ∃ b, f x = some b) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    IsLeast (FractionalPacking.weightedDegrees (fun i => (bdeg (g i):ℝ)) f) (price (actual g) f:ℝ) ∧
    wildcard f g = composition f g ∧
    price (actual g) f ≤ multiplier * (occupied (actual g)).card * degree (blocks J) (composition f g) :=
  ⟨minimum_price (fun i => Unbounded.bdeg_pos (both i)) ⟨fun _ => true,total _⟩,
    forced f g all,reverse_weighted f g both⟩

end PartialComposition.BinExtraction
