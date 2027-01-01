module

public import PromiseQuotientReal
public import PromiseQuotientTotal

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset PriceDensity BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D : ℕ} {K : Finset (Finset I)}
    {φ : Cube I → ℝ} {f : Promise (Cube I)} {w : I → ℕ}

def realMass (K : Finset (Finset I)) (D : ℕ) (w : I → ℕ) (φ : Cube I → ℝ) :=
  ∑ j ∈ range (topBin D), (2:ℝ)^j *
    realPrice (localGroup K D (tag w) j) (active K D w φ j)

lemma mass_comparison (c : Closed K) (D : ℕ) (w : I → ℕ) (φ : Cube I → ℝ) :
    (mass K D w φ:ℝ) ≤ 2*realMass K D w φ := by
  rw [mass,realMass,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (remove_rounding (local_closed c D (tag w) j) (active K D w φ j)) (by positivity)

lemma remove_mass_rounding (c : Closed K) {b : ℕ} (old : b^3 ≤ constant * D^2 * mass K D w φ) :
    (b:ℝ)^3 ≤ (2:ℝ) * constant * (D:ℝ)^2 * realMass K D w φ := by
  calc
    _ ≤ (constant:ℝ) * (D:ℝ)^2 * (mass K D w φ:ℝ) := by exact_mod_cast old
    _ ≤ (constant:ℝ) * (D:ℝ)^2 * (2*realMass K D w φ) :=
      mul_le_mul_of_nonneg_left (mass_comparison c D w φ) (by positivity)
    _ = _ := by ring

theorem real_quotient (both : ∀ i, Unbounded.Nonconstant (g i)) (cap : ∀ i, actual g i ≤ D)
    (dp : 0 < D) (c : Closed K) (test : Witness f φ)
    {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (1/3)) :
    (quotientCost K (actual g) φ:ℝ)^3 ≤ (2:ℝ) * constant * (D:ℝ)^2 * realMass K D (actual g) φ :=
  remove_mass_rounding c (quotient_bound both cap dp c test a)

/-- A single law, actual sensitive-edge prices, all subgroups, and a
single agreement discount. The mass is precisely the sum of dyadic
prices times the unrounded real maxima from the proposition. -/
theorem total_real_quotient (total : ∀ z, ∃ b, f z = some b) (essential : Essential f)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (positive : 0 < price (actual g) f) :
    let D := degree (blocks J) (composition f g)
    ∃ φ : Cube I → ℝ, Witness f φ ∧
      (∀ T, moment φ T ≠ 0 → price (actual g) f ≤ ∑ i ∈ T, actual g i) ∧
      ∀ K, Closed K → (quotientCost K (actual g) φ:ℝ)^3 ≤ (2:ℝ) * constant * (D:ℝ)^2 * realMass K D (actual g) φ ∧
        ∀ A, Discount K (actual g) φ A →
          ((price (actual g) f-A:ℕ):ℝ)^3 ≤ (2:ℝ) * constant * (D:ℝ)^2 * realMass K D (actual g) φ := by
  intro D
  obtain ⟨φ,test,pure,law⟩ := total_quotient total essential both positive
  exact ⟨φ,test,pure,fun K c => ⟨remove_mass_rounding c (law K c).1,
    fun A h => remove_mass_rounding c ((law K c).2 A h)⟩⟩

end PartialComposition.PriceQuotient
