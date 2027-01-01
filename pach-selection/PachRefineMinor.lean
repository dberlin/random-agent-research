module

public import PachRefineRetention

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real WithLp Metric
open scoped Pointwise
variable {d : ℕ} {K : Fin d → Set (EuclideanSpace ℝ (Fin d))} {x : ℝ}

lemma square_credit {t : ℕ} {a F D : ℝ}
    (h : exp F ≤ (1 + exp (-a*x)) ^ d * exp ((a-1)*x) ^ t * |D|) :
    exp (2*F + 2*(1-a)*t*x - 2*d*exp (-a*x)) ≤ D^2 := by
  have le := pow_le_pow_left₀ (show 0 ≤ 1+exp (-a*x) by positivity)
    ((add_comm _ _).le.trans (add_one_le_exp _)) d
  have cap := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (by positivity)) (abs_nonneg D))
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add] at cap
  have sq := pow_le_pow_left₀ (exp_pos _).le cap 2
  rw [mul_pow,sq_abs,← exp_nat_mul,← exp_nat_mul,Nat.cast_ofNat] at sq
  apply le_of_mul_le_mul_left _ (exp_pos (2*((d:ℝ)*exp (-a*x)+(t:ℝ)*((a-1)*x))))
  rw [← exp_add,show 2*((d:ℝ)*exp (-a*x)+(t:ℝ)*((a-1)*x)) +
    (2*F + 2*(1-a)*t*x - 2*d*exp (-a*x)) = 2*F by ring]
  exact sq

/-- The determinant minor with prescribed exponent a. The discarded
colors really are zero, not arbitrary representatives of their hulls. -/
theorem minor (X : Mat d) (a : ℝ) (zero : ∀ i, 0 ∈ K i)
    (hX : ∀ i, toLp 2 (X i) ∈ K i + closedBall 0 (exp (-x)))
    {F : ℝ} (hdet : exp F ≤ |X.det|) :
    ∃ (I : Finset (Fin d)) (v : Fin d → Vec d), (∀ i, toLp 2 (v i) ∈ K i) ∧
      (∀ i ∉ I, v i = 0) ∧
      exp (2*F + 2*(1-a)*(d-I.card : ℕ)*x - 2*d*exp (-a*x)) ≤ (rowGram v I).det := by
  obtain ⟨I,A,hi,hk,hu,_,h⟩ := pick_minor X a hX univ
  rw [card_univ,Fintype.card_fin] at h
  let v := fun i => if i ∈ I then A i else 0
  refine ⟨I,v,fun i => ?_,fun i hn => ite_eq_right hn,?_⟩
  · by_cases mem : i ∈ I
    · simpa only [v,ite_eq_left mem] using hk i mem
    simpa [v,mem] using zero i
  have he : rowGram v I = rowGram (fun i => A i) I := by
    ext i j
    change v i ⬝ᵥ v j = A i ⬝ᵥ A j
    simp only [v,ite_eq_left i.property,ite_eq_left j.property]
  have del := rowGram_det_le_of_subset (v := fun i => A i) hi hu
  rw [rowGram_univ_det] at del
  rw [he]
  exact (square_credit (hdet.trans h)).trans del

end PachSelection.Refine
