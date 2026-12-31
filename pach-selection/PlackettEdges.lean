module

public import PlackettRestriction
public import PlackettMass
public import PlackettScore

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma offDiagonal (p : Positive I A) (i j : ↥I) (ne : i ≠ j) :
    (2:ℝ)^I.card * (test true (mixed (block I A)⁻¹ i j) / (2*normalizer I A)) =
      factor I A i j / π := by
  have hv : i.val ≠ j.val := fun h => ne (Subtype.ext h)
  have hn := mass_pos (conditioning p i j ne).2.1
  have hd := sqrt_pos.mpr (conditioning p i j ne).1
  rw [conditioned_face p i j ne,boundary,ite_eq_left rfl,one_mul,mass_split p i j ne,
    factor,ite_eq_right hv,ratio,probability_eq,remaining_size i j ne,pow_add]
  change _ = ((2:ℝ)^(remaining i j).card * (test true (kernel (remaining i j) (conditional A i j)) /
    normalizer (remaining i j) (conditional A i j)) / √(pairDet A i j)) / π
  field_simp

lemma full_cancel (p : Positive I A) {H : Matrix (↥I) (↥I) ℝ} (zero : ∀ i, H i i = 0) :
    hessianSum false (block I A)⁻¹ H = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases ne : i = j
  · rw [ne,zero,zero_mul]
  · rw [conditioned_face p i j ne]
    simp [boundary]

lemma edge_total (p : Positive I A) {B C : ArrayOn ι} (zero : ∀ i ∈ I, B i i = C i i) :
    (2:ℝ)^I.card * (hessianSum true (block I A)⁻¹ (block I C - block I B) /
      (2 * normalizer I A)) = edgeSum I B C A / π := by
  have convert_sum (f : ι → ℝ) : (∑ i ∈ I, f i) = ∑ i : ↥I, f i.val := (sum_attach I f).symm
  rw [edgeSum,convert_sum,hessianSum,sum_div,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [convert_sum,sum_div,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  change (2:ℝ)^I.card * (((C i j - B i j) * test true (mixed (block I A)⁻¹ i j)) /
    (2 * normalizer I A)) = (C i j - B i j) * factor I A i j / π
  by_cases h : i = j
  · simp [h,zero j j.property]
  · rw [mul_div_assoc,mul_left_comm,mul_div_assoc (C i j - B i j),offDiagonal p i j h]

end PachSelection.Orthant.Flux
