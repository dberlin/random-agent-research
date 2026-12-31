module

public import PlackettFace

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory Finset
variable {κ : Type} [Fintype κ] {P : Matrix κ κ ℝ}

def hessianSum (b : Bool) (P H : Matrix κ κ ℝ) :=
  ∑ i, ∑ j, H i j * test b (mixed P i j)

def traceSum (P H : Matrix κ κ ℝ) := ∑ i, ∑ j, H i j * P j i

private lemma expansion (pp : P.PosDef) (H : Matrix κ κ ℝ) (x : κ → ℝ) :
    quad (P * H * P) x * bell P x =
      (∑ i, ∑ j, H i j * mixed P i j x) + traceSum P H * bell P x := by
  have he (y : κ → ℝ) : quad H y = ∑ i, ∑ j, y i * (H i j * y j) := by
    simp only [quad,mulVec,dotProduct,mul_sum]
  rw [score_eq pp,he,traceSum]
  simp only [sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mixed]
  ring

lemma rate_eq (pp : P.PosDef) (H : Matrix κ κ ℝ) (b : Bool) :
    rate b P H = (hessianSum b P H + traceSum P H * test b (bell P)) / 2 := by
  let g := fun i j x => H i j * mixed P i j x
  have hg (i j) : Integrable (g i j) := (mixed_integrable pp i j).const_mul _
  have hs (i) : Integrable (fun x => ∑ j, g i j x) := integrable_finsetSum _ fun j _ => hg i j
  rw [rate]
  simp_rw [expansion pp]
  rw [test_add b (integrable_finsetSum _ fun i _ => hs i) ((bell_integrable pp).const_mul _),
    test_const b (traceSum P H),test_sum b (fun i x => ∑ j, g i j x) hs]
  have hh (i) := test_sum b (g i) (hg i)
  simp_rw [hh]
  simp only [g,test_const,hessianSum]

/-- Subtract the full-space score before inserting the boundary terms.
    This avoids any derivative formula for determinants. -/
lemma cancel (pp : P.PosDef) (H : Matrix κ κ ℝ) (zero : hessianSum false P H = 0)
    (nz : test false (bell P) ≠ 0) :
    (rate true P H * test false (bell P) - test true (bell P) * rate false P H) /
      (test false (bell P))^2 = hessianSum true P H / (2 * test false (bell P)) := by
  rw [rate_eq pp,rate_eq pp,zero]
  field_simp
  ring

end PachSelection.Orthant.Flux
