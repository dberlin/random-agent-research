module

public import PachRefineMaskLimit

/-! The original light test is integrated against p, not ν. Only the
cofactor quadratic form and its payment use the masked conditional law.
Young's inequality is applied before averaging the comparison weights. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Real
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
  {ν w p Y F L : Ω → ℝ} {U H B R D C : ℝ}

lemma local_payment (hn : 0 ≤ H) (bn : 0 ≤ B) (dn : 0 ≤ D) (cn : 0 ≤ C)
    (np : ∀ j, 0 ≤ p j) (nw : ∀ j, 0 ≤ w j) (nv : ∀ j, 0 ≤ ν j)
    (ny : ∀ j, 0 ≤ Y j) (nf : ∀ j, 0 ≤ F j) (nl : ∀ j, 0 ≤ L j)
    (light : ∑ j, p j*(Y j*L j) ≤ R) (density : ∀ j, ν j ≤ B*p j)
    (tail : ∀ j, 0 < ν j → F j ≤ H*L j)
    (lev : ∀ j, w j*Y j ≤ √(C*∑ l, ν l*w l*(Y l)^2))
    (pay : 2*D*√C*B*H*R ≤ U) :
    4*D*(∑ j, ν j*w j*(Y j^2*F j)) ≤ U^2 + ∑ j, ν j*w j*(Y j)^2 := by
  let T := ∑ j, ν j*w j*(Y j)^2
  have tn : 0 ≤ T := sum_nonneg fun j _ => mul_nonneg (mul_nonneg (nv j) (nw j)) (sq_nonneg _)
  have cost : (∑ j, ν j*w j*(Y j^2*F j)) ≤ B*√(C*T)*H*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left light (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases (nv j).eq_or_lt with eq|pj
    · have z := np j
      have z' := ny j
      have zz := nl j
      rw [← eq,zero_mul,zero_mul]
      positivity
    calc
      _ = ν j*(w j*Y j)*(Y j*F j) := by ring
      _ ≤ (B*p j)*√(C*T)*(Y j*(H*L j)) := by
        exact mul_le_mul (mul_le_mul (density j) (lev j) (mul_nonneg (nw j) (ny j))
          (mul_nonneg bn (np j))) (mul_le_mul_of_nonneg_left (tail j pj) (ny j))
          (mul_nonneg (ny j) (nf j)) (mul_nonneg (mul_nonneg bn (np j)) (sqrt_nonneg _))
      _ = _ := by ring
  rw [sqrt_mul cn] at cost
  refine (mul_le_mul_of_nonneg_left cost (show 0 ≤ 4*D by positivity)).trans ?_
  change _ ≤ U^2+T
  linarith only [mul_le_mul_of_nonneg_right pay (sqrt_nonneg T),sq_nonneg (U-√T),sq_sqrt tn]

def rowMix (ρ : I → ℝ) (ν w : I → Ω → ℝ) (j : Ω) := ∑ i, ρ i*(ν i j*w i j)

lemma mix_sum (ρ : I → ℝ) (ν w : I → Ω → ℝ) (g : Ω → ℝ) :
    (∑ j, rowMix ρ ν w j*g j) = ∑ i, ρ i*(∑ j, ν i j*w i j*g j) := by
  simp only [rowMix,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

lemma mix_payment {ρ : I → ℝ} {ν w : I → Ω → ℝ} (pn : ∀ i, 0 ≤ ρ i) (pt : ∑ i, ρ i = 1)
    (localBound : ∀ i, 4*D*(∑ j, ν i j*w i j*(Y j^2*F j)) ≤ U^2 + ∑ j, ν i j*w i j*Y j^2) :
    4*D*(∑ j, rowMix ρ ν w j*(Y j^2*F j)) ≤ U^2 + ∑ j, rowMix ρ ν w j*Y j^2 := by
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (localBound i) (pn i)
  simp only [mul_add,sum_add_distrib,← sum_mul,pt,one_mul] at h
  rw [mix_sum,mix_sum,mul_sum]
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)) h

lemma mix_sub {ρ : I → ℝ} {ν w : I → Ω → ℝ} (pn : ∀ i, 0 ≤ ρ i) (pt : ∑ i, ρ i = 1)
    (nn : ∀ i j, 0 ≤ ν i j) (nt : ∀ i, ∑ j, ν i j = 1) (box : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1) :
    (∀ j, 0 ≤ rowMix ρ ν w j) ∧ ∑ j, rowMix ρ ν w j ≤ 1 := by
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (pn i) (mul_nonneg (nn i j) (box i j).1),?_⟩
  unfold rowMix
  rw [sum_comm]
  refine le_trans ?_ pt.le
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (pn i) ((sum_le_sum fun j _ =>
    mul_le_of_le_one_right (nn i j) (box i j).2).trans_eq (nt i))

end PachSelection.Refine
