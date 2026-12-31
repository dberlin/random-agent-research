module

public import PachRayDeterminant
public import PachRayStrict
public import PachLocalRegular

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Orthant Real Matrix Finset
variable {n : ℕ}
local notation "ι" => Fin (n+2)

def rayBenchmark (I : Finset ι) : Matrix (↥I) (↥I) ℝ :=
  Matrix.of fun i j => if i = j then 1 else 1/((Iᶜ.card:ℝ)+1)

lemma benchmark_inverse {I : Finset ι} (hc : I.card < n+2) :
    ∃ r : ℝ, 0 < r ∧ rayBenchmark I * block I (fun i j => r*r*regular n i j) = 1 := by
  let h := (Iᶜ.card:ℝ)
  let q := (I.card:ℝ)
  have hq : h+q = (n:ℝ)+2 := by
    have he : Iᶜ.card + I.card = n+2 := by rw [card_compl_add_card,Fintype.card_fin]
    unfold h q
    exact_mod_cast he
  have hh : 0 < h := by
    have he : 0 < Iᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    unfold h
    exact_mod_cast he
  let u := 1/(h+1)
  let r := √((h+1)*((n:ℝ)+1)/(h*((n:ℝ)+2)))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r*r = (h+1)*((n:ℝ)+1)/(h*((n:ℝ)+2)) := by rw [← sq]; exact sq_sqrt (by positivity)
  have he₁ : r*r*(1-u)*(1+s n) = 1 := by
    rw [hr']; unfold u s; field_simp; ring
  have he₂ : -(1-u)*s n + u*(1+s n) - q*(u*s n) = 0 := by
    rw [show q = (n:ℝ)+2-h by linarith]; unfold u s; field_simp; ring
  refine ⟨r,hr,?_⟩
  ext i j
  let e (a b : ↥I) := if a = b then (1:ℝ) else 0
  have hB (k : ↥I) : rayBenchmark I i k = (1-u)*e i k+u := by
    change (if i = k then (1:ℝ) else u) = _
    unfold e
    split <;> ring
  have hA (k : ↥I) : block I (fun a b => r*r*regular n a b) k j =
      r*r*((1+s n)*e k j-s n) := by
    change r*r*regular n k.val j.val = _
    simp only [regular,e,Subtype.val_inj]
    split <;> ring
  have he (k : ↥I) : rayBenchmark I i k * block I (fun a b => r*r*regular n a b) k j =
      r*r*((1-u)*(1+s n)*(e i k*e k j) + (-(1-u)*s n)*e i k + u*(1+s n)*e k j - u*s n) := by
    rw [hB,hA]; ring
  have h₁ : ∑ k, e i k*e k j = e i j := by simp [e]
  have h₂ : ∑ k, e i k = 1 := by simp [e]
  have h₃ : ∑ k, e k j = 1 := by simp [e]
  rw [Matrix.mul_apply]
  simp only [he,← mul_sum,sum_sub_distrib,sum_add_distrib,h₁,h₂,h₃,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_one]
  rw [Matrix.one_apply]
  change r*r*((1-u)*(1+s n)*e i j + -(1-u)*s n + u*(1+s n) - u*(q*s n)) = e i j
  linarith only [congrArg (fun a => a*e i j) he₁,congrArg (fun a => r*r*a) he₂]

lemma benchmark_value {I : Finset ι} (hc : I.card < n+2) : regularAngle I = rayValue (rayBenchmark I) := by
  obtain ⟨r,hr,he⟩ := benchmark_inverse hc
  have h (i : ι) (_ : i ∈ I) : 0 < r := hr
  rw [regularAngle,← scaled_probability (regular_positive hc) h]
  exact precision_value (scaled_positive (regular_positive hc) h) he

theorem strict_ray_benchmark {I : Finset ι} (hc : I.card < n+2) {C : Matrix (↥I) (↥I) ℝ}
    (hC : C.PosSemidef) (hp : 0 < rayValue C) (hd : ∀ i, C i i = 1)
    (hl : ∀ i j, i ≠ j → 1/((Iᶜ.card:ℝ)+1) ≤ C i j)
    (hs : ∃ i j, i ≠ j ∧ 1/((Iᶜ.card:ℝ)+1) < C i j) : rayValue C < regularAngle I := by
  obtain ⟨r,hr,he⟩ := benchmark_inverse hc
  have h (i : ι) (_ : i ∈ I) : 0 < r := hr
  have hB : 0 < rayValue (rayBenchmark I) := by
    rw [← benchmark_value hc,regularAngle,probability_sqrt (regular_positive hc)]
    exact mask_pos (sqrt_block (regular_positive hc)).1
  have hle (i j : ↥I) : rayBenchmark I i j ≤ C i j := by
    by_cases h' : i = j
    · subst j; simp [rayBenchmark,hd]
    · simpa only [rayBenchmark,of_apply,ite_eq_right h'] using hl i j h'
  rw [benchmark_value hc]
  refine ray_strict hB hp (determinant_regular (scaled_positive (regular_positive hc) h) he hC ?_
    (fun i => by simp [hd,rayBenchmark]) hle) hle ?_
  · intro i j hij
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    rw [regular,ite_eq_right hne]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by unfold s; positivity))
  · obtain ⟨i,j,hij,hlt⟩ := hs
    exact ⟨i,j,by simpa only [rayBenchmark,of_apply,ite_eq_right hij] using hlt⟩

end PachSelection.FacetWeights
