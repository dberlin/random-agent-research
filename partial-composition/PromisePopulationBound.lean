module

public import PromisePopulationSweep

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)}
    {D h : ℕ} {c : I → Fin h}

lemma final_bill (dp : 0 < D) (h : ℕ) :
    billAt D h (range (topBin D+1)) / 8^2 ≤ 104*charge * height h * D := by
  have one : 1 ≤ height h := Nat.succ_pos _
  have b : D ≤ height h * D := Nat.le_mul_of_pos_left _ one
  have e := allowances dp h
  unfold billAt fee
  rw [← mul_sum]
  have cap : rate 8*D + 8^2*charge*(∑ j ∈ range (topBin D+1), allowance D h j) ≤
      8^2 * (104*charge * height h * D) := by
    calc
      _ ≤ rate 8*(height h*D) + 8^2*charge*(40*height h*D) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ e)
      _ = _ := by unfold rate; ring
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le ..).trans cap) (by decide : 0 < (8:ℕ)^2)

/-- Actual bounded weighted approximant; both the norm and the promise
margin are retained. No assumption is made on the sizes of the bins. -/
theorem population_extraction (both : ∀ i, Unbounded.Nonconstant (g i)) (dp : 0 < D)
    (sym : Symmetric (actual g) f c) {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (3/4)) :
    price (actual g) f ≤ 104*charge * height h * D := by
  let S := range (topBin D+1)
  obtain ⟨u,s⟩ := sweep both dp sym a S (Subset.refl _)
  let x : Blocks J := fun _ _ => true
  have rest (z : Cube I) : legalRest g D S z x := fun i hi =>
    (hi (mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..)))).elim
  have b := noise_bound (D:=D) S (Subset.refl _)
  apply le_trans _ (final_bill dp h)
  apply Nat.sInf_le (s:=costs (actual g) f)
  refine ⟨_,(s.mix.finish (by decide : 0 < 8) x).smul (2/3),?_,?_⟩
  · intro z
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
    linarith only [b,s.cap z x]
  intro z v hz
  rw [mul_left_comm]
  linarith only [b,s.valid z v hz x (rest z)]

/-- The price comparison is logarithmic in the number of independent
populations per actual dyadic bin. A global color function can be assembled
from the separate colorings because the bins are disjoint. -/
theorem reverse_population (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) (sym : Symmetric (actual g) f c) :
    price (actual g) f ≤ (104*charge*3^6) * height h * degree (blocks J) (composition f g) := by
  by_cases zero : degree (blocks J) (composition f g) = 0
  · have old := reverse_weighted f g both
    rw [zero,mul_zero] at old ⊢
    exact old
  obtain ⟨p,a⟩ := optimal (blocks J) (composition f g)
  exact (population_extraction both (by positivity) sym (PriceQuotient.amplified a)).trans_eq (by ring)

theorem reverse_population_wildcard (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) (sym : Symmetric (actual g) f c) :
    price (actual g) f ≤ (104*charge*3^6) * height h * degree (blocks J) (wildcard f g) :=
  (reverse_population f g both sym).trans (Nat.mul_le_mul_left _
    (degree_mono _ (composition_le_wildcard f g)))

end PartialComposition.Population
