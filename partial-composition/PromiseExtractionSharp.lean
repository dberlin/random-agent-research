module

public import PromiseExtractionReverse
public import PromiseMajorityBins

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open ParityReset MajoritySeed PromiseGuard PromiseGuard.Annulus Filter
variable {G : ℕ}

lemma seed_bins (h : Good G) : (occupied (actual (majorityList G))).card ≤ G := by
  apply le_trans _ (few_bins h)
  apply card_le_card
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  let a : Fin (copies G) := ⟨0,pow_pos (arity_pos h) 4⟩
  exact mem_image.mpr ⟨(a,i),mem_univ _,rfl⟩

private lemma reverse_with_enumeration {I : Type} [Fintype I] {J : I → Type}
    [∀ i, Fintype (J i)] (F : Fintype (Blocks J))
    (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    price (actual g) f ≤ multiplier * (occupied (actual g)).card *
      @degree _ _ _ F (blocks J) (composition f g) := by
  rw [Subsingleton.elim F (inferInstance : Fintype (Blocks J))]
  exact reverse_weighted f g both

/-- The annulus upper bound is on the right scale even for the true
minimum physical degree, not just the degree of its displayed witness. -/
theorem actual_depth (h : Good G) (C : Code G) : 4^G ≤ (230400000*multiplier)*C.D := by
  have a := C.seed_cost h
  have b : G*4^G ≤ 230400000*C.W := by unfold L Annulus.threshold at a; omega
  have e : C.W ≤ multiplier * (occupied (actual (majorityList G))).card * C.D :=
    reverse_with_enumeration inferInstance C.outerSeed (majorityList G) inner_both
  apply le_of_mul_le_mul_left _ h.pos
  calc
    G*4^G ≤ 230400000*C.W := b
    _ ≤ 230400000*(multiplier*G*C.D) := Nat.mul_le_mul_left _
      (e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_bins h))))
    _ = G*((230400000*multiplier)*C.D) := by ring

/-- On a family of total outer functions with total odd-majority inner
blocks, the ratio is proportional to the actual number of occupied bands. -/
theorem sharp_total : ∀ᶠ G : ℕ in atTop, ∃ C : Code G,
    (∀ x, ∃ b, C.F x = some b) ∧ Defined (amplified G) ∧
    (∀ i, Unbounded.Nonconstant (amplified G i)) ∧
    wildcard C.F (amplified G) = composition C.F (amplified G) ∧
    0 < C.finalD ∧ G ≤ 7*(bins G).card ∧ (bins G).card ≤ G ∧
    (bins G).card*C.finalD ≤ MajoritySeed.constant*C.finalW ∧
    C.finalW ≤ multiplier*(bins G).card*C.finalD := by
  filter_upwards [eventually_precise] with G e
  obtain ⟨C⟩ := code_exists e.1
  obtain ⟨f,a,b,u,p,_⟩ := C.total_separation e.1 e.2
  obtain ⟨l,r,v⟩ := MajoritySeed.occupied e.1 e.2 C
  exact ⟨C,f,a,b,u,p,l,r,v,reverse_with_enumeration inferInstance C.F (amplified G) b⟩

end PartialComposition.BinExtraction
