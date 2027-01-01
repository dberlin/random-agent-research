module

public import PromisePriceSweep

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- This elementary cap needs no positivity, totality, or nonempty-promise
assumptions; in particular it treats vanishing total tariff. -/
lemma price_total (w : I → ℕ) (f : Promise (Cube I)) : price w f ≤ ∑ i, w i := by
  obtain ⟨p,h⟩ := optimal (ordinary I) f
  apply Nat.sInf_le (s:=costs w f)
  refine ⟨p,budget_iff.mpr ?_,h.2⟩
  intro S high
  have le : ∑ i ∈ S, w i ≤ ∑ i, w i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Nat.zero_le _)
  exfalso
  apply high.not_ge
  change (∑ i ∈ S, (w i:ℝ)) ≤ ((∑ i, w i : ℕ):ℝ)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr le

def densityConstant := 8*(39*charge)^3

lemma bracket {D P : ℕ} (dp : 0 < D) (dl : D ≤ P) :
    ∃ q : ℕ, 0 < q ∧ P ≤ q^3*D ∧ q^3*D ≤ 8*P := by
  have ex : ∃ q : ℕ, P ≤ q^3*D :=
    ⟨P,(Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) P).trans (Nat.le_mul_of_pos_right _ dp)⟩
  let q := Nat.find ex
  have lo : P ≤ q^3*D := Nat.find_spec ex
  have pos : 0 < q := Nat.pos_of_ne_zero fun eq => by rw [eq] at lo; simp at lo; omega
  refine ⟨q,pos,lo,?_⟩
  by_cases e : q = 1
  · rw [e,one_pow,one_mul]; omega
  have min : (q-1)^3*D < P := lt_of_not_ge (Nat.find_min ex (show q-1 < q by omega))
  calc
    _ ≤ (2*(q-1))^3*D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8*((q-1)^3*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ min.le

lemma optimize {D P W : ℕ} (dp : 0 < D) (cap : W ≤ P)
    (family : ∀ q : ℕ, 0 < q → q^2*W ≤ 3*charge*(12*q^3*D+P)) :
    W^3 ≤ densityConstant * D^2 * P := by
  rcases le_total P D with low|high
  · have one : 0 < densityConstant := by unfold densityConstant charge; positivity
    calc
      _ = W^2 * W := pow_succ _ 2
      _ ≤ D^2 * P := Nat.mul_le_mul (Nat.pow_le_pow_left (cap.trans low) _) cap
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ one)
  obtain ⟨q,hq,lo,hi⟩ := bracket dp high
  have linear : W ≤ 39*charge*q*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    calc
      _ ≤ 3*charge*(12*q^3*D+P) := family q hq
      _ ≤ 3*charge*(12*q^3*D+q^3*D) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (39*charge*q*D)^3 := Nat.pow_le_pow_left linear _
    _ = (39*charge)^3 * D^2 * (q^3*D) := by ring
    _ ≤ (39*charge)^3 * D^2 * (8*P) := Nat.mul_le_mul_left _ hi
    _ = _ := by unfold densityConstant; ring

/-- Density-sensitive reverse composition on the original outer promise.
Only the inner functions have to take both values. In particular `f` may
be empty or constant, the index type may be empty, and `D` may be zero. -/
theorem reverse_density (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    (price (actual g) f)^3 ≤ densityConstant * (degree (blocks J) (composition f g))^2 *
      ∑ i, actual g i := by
  by_cases zero : degree (blocks J) (composition f g) = 0
  · have h := reverse_weighted f g both
    rw [zero,mul_zero] at h
    rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 3 ≠ 0)]
    exact Nat.zero_le _
  obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
  exact optimize (Nat.pos_of_ne_zero zero) (price_total _ _) (fun _ hq =>
    extraction both hq (Nat.pos_of_ne_zero zero) h)

theorem reverse_density_wildcard (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    (price (actual g) f)^3 ≤ densityConstant * (degree (blocks J) (wildcard f g))^2 *
      ∑ i, actual g i :=
  (reverse_density f g both).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (degree_mono _ (composition_le_wildcard f g)) _)))

end PartialComposition.PriceDensity
