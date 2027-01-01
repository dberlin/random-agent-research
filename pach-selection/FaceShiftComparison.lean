module

public import FaceShiftBoundary
public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory Finset Real
variable {κ : Type} [Fintype κ] {P : Matrix κ κ ℝ}

def shiftedSum (m : κ → ℝ) (P H : Matrix κ κ ℝ) := ∑ i, ∑ j, H i j*shifted m (mixed P i j)

lemma shifted_expansion (hp : P.PosDef) (H : Matrix κ κ ℝ) (x : κ → ℝ) :
    quad (P*H*P) x*bell P x = (∑ i, ∑ j, H i j*mixed P i j x)+traceSum P H*bell P x := by
  have he (y : κ → ℝ) : quad H y = ∑ i, ∑ j, y i*(H i j*y j) := by
    simp only [quad,mulVec,dotProduct,mul_sum]
  rw [score_eq hp,he,traceSum]
  simp only [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mixed]; ring

lemma shift_rate_eq (hp : P.PosDef) (m : κ → ℝ) (H : Matrix κ κ ℝ) :
    shiftRate m P H = (shiftedSum m P H+traceSum P H*shifted m (bell P))/2 := by
  let g := fun i j x => H i j*mixed P i j x
  have hg (i j) : Integrable (g i j) := (mixed_integrable hp i j).const_mul _
  have hs (i) : Integrable (fun x => ∑ j, g i j x) := integrable_finsetSum _ fun j _ => hg i j
  rw [shiftRate]
  simp_rw [shifted_expansion hp]
  rw [shift_add m (integrable_finsetSum _ fun i _ => hs i) ((bell_integrable hp).const_mul _),
    shift_const m (traceSum P H),shift_sum m (fun i x => ∑ j, g i j x) hs]
  have hh (i) := shift_sum m (g i) (hg i)
  simp_rw [hh]
  simp only [g,shift_const,shiftedSum]

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B : ArrayOn ι}

def shiftedProbability (I : Finset ι) (A : ArrayOn ι) (m : ↥I → ℝ) :=
  shifted m (kernel I A)/normalizer I A

theorem shifted_mono (ha : Positive I A) (hb : Positive I B) (hd : ∀ i ∈ I, A i i = B i i)
    (hle : ∀ i ∈ I, ∀ j ∈ I, A i j ≤ B i j) (m : ↥I → ℝ) :
    shiftedProbability I A m ≤ shiftedProbability I B m := by
  let H := block I B-block I A
  have h₀ (i) : H i i = 0 := sub_eq_zero.mpr (hd _ i.property).symm
  have h₁ (i j) : 0 ≤ H i j := sub_nonneg.mpr (hle _ i.property _ j.property)
  have hh : shiftedProbability I (segment A B 0) m ≤ shiftedProbability I (segment A B 1) m := by
    apply endpoint_comparison (f := fun t => shiftedProbability I (segment A B t) m) zero_le_one
    intro t ht
    have p := positive_segment_closed ha hb ht
    let P := (block I (segment A B t))⁻¹
    have hp := block_posDef p
    have hz : 0 < test false (bell P) := mass_pos hp
    have hs : 0 ≤ shiftedSum m P H := by
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      by_cases e : i = j
      · subst j; rw [h₀,zero_mul]
      exact mul_nonneg (h₁ i j) (shift_face_nonneg (pivot i j e) hp.inv m)
    have hn := shifted_deriv m (segment_deriv I A B) hp
    have hd' := integral_deriv false (segment_deriv I A B) hp
    refine ⟨_,?_,hn.div hd' hz.ne'⟩
    rw [shift_rate_eq hp.inv,rate_eq hp.inv,full_cancel p h₀]
    refine div_nonneg ?_ (sq_nonneg _)
    change 0 ≤ (shiftedSum m P H+traceSum P H*shifted m (bell P))/2*test false (bell P)-
      shifted m (bell P)*((0+traceSum P H*test false (bell P))/2)
    linarith only [mul_nonneg hs hz.le]
  have hA : segment A B 0 = A := by funext i j; simp [segment]
  have hB : segment A B 1 = B := by funext i j; simp [segment]
  rwa [hA,hB] at hh

end PachSelection.Orthant.Flux
