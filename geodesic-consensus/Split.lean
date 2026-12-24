module

public import Orbit

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def bit (x : Word I) (i : I) : ℝ := (x i).toNat

private lemma population {x : Word I} {k : ℕ} (hx : x ∈ layer I k) :
    ∑ i, bit x i = (k : ℝ) := by
  have e := mem_layer.mp hx
  unfold ones at e
  unfold bit
  exact_mod_cast e

private lemma first (k : ℕ) (i : I) :
    (Fintype.card I : ℝ) * (∑ x ∈ layer I k, bit x i) = (layer I k).card * (k : ℝ) := by
  calc
    _ = ∑ j : I, ∑ x ∈ layer I k, bit x j := by
      have e (j : I) : ∑ x ∈ layer I k, bit x j = ∑ x ∈ layer I k, bit x i := by
        simpa [bit] using layer_invariant k (fun x : Word I => bit x i) (Equiv.swap i j)
      simp only [e,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      exact (sum_congr rfl (fun _ h => population h)).trans (by simp)

private def cross (k : ℕ) (i j : I) := ∑ x ∈ layer I k, bit x i * (1 - bit x j)

private lemma cross_self (k : ℕ) (i : I) : cross k i i = 0 := by
  apply sum_eq_zero; intro x _
  unfold bit; cases x i <;> norm_num

private lemma second (k : ℕ) {i j : I} (ne : i ≠ j) :
    (Fintype.card I : ℝ) * (Fintype.card I - (1:ℝ)) * cross k i j =
      (layer I k).card * (k : ℝ) * (Fintype.card I - (k : ℝ)) := by
  have h : (Fintype.card I - (1:ℝ)) * cross k i j = ∑ u : I, cross k i u := by
    have e (u : I) : cross k i u = if u = i then 0 else cross k i j := by
      by_cases hi : u = i
      · simp [hi,cross_self]
      · have fixed : Equiv.swap j u i = i := Equiv.swap_apply_of_ne_of_ne ne (Ne.symm hi)
        simpa [cross,bit,fixed,hi] using
          layer_invariant k (fun x : Word I => bit x i * (1 - bit x j)) (Equiv.swap j u)
    have eq (u : I) : cross k i u = cross k i j - (if u = i then cross k i j else 0) := by
      rw [e u]; split <;> simp
    conv_rhs => arg 2; ext u; rw [eq u]
    rw [sum_sub_distrib]; simp; ring
  rw [mul_assoc,h,← first k i]
  unfold cross
  rw [sum_comm,mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl; intro x hx
  rw [← mul_sum,sum_sub_distrib,population hx]
  simp

def picked (x : Word I) (v : I → ℝ) := ∑ i, bit x i * v i

private lemma expand (x : Word I) (v : I → ℝ) (center : ∑ i, v i = 0) :
    picked x v ^ 2 = ∑ i, ∑ j, bit x i * (1-bit x j) * (-(v i * v j)) := by
  have h : ∑ j, (1 - bit x j) * v j = -picked x v := by
    simp only [sub_mul,one_mul,sum_sub_distrib,center,zero_sub,picked]
  calc
    _ = -(picked x v * (∑ j, (1 - bit x j) * v j)) := by rw [h]; ring
    _ = _ := by
      unfold picked
      rw [sum_mul,← sum_neg_distrib]
      apply sum_congr rfl; intro i _
      rw [mul_sum,← sum_neg_distrib]
      apply sum_congr rfl; intro j _; ring

/-- Sampling without replacement. The cleared identity also covers empty and
full samples and populations of size zero or one. -/
theorem centered_square (k : ℕ) (v : I → ℝ) (center : ∑ i, v i = 0) :
    (Fintype.card I : ℝ) * (Fintype.card I - (1:ℝ)) * (∑ x ∈ layer I k, picked x v ^ 2) =
      (layer I k).card * (k : ℝ) * (Fintype.card I - (k : ℝ)) * ∑ i, v i ^ 2 := by
  let a := (Fintype.card I : ℝ) * (Fintype.card I - (1:ℝ))
  let b := (layer I k).card * (k : ℝ) * (Fintype.card I - (k : ℝ))
  have entry (i j : I) : a * cross k i j = b - (if j = i then b else 0) := by
    by_cases h : j = i
    · simp [h,cross_self]
    · simpa [h] using second k (Ne.symm h)
  simp only [fun x => expand x v center]
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ j, (b - (if j = i then b else 0)) * (-(v i * v j)) := by
      apply sum_congr rfl; intro j _
      rw [← sum_mul,← mul_assoc,← entry i j]
      rfl
    _ = b * v i ^ 2 := by
      simp only [sub_mul,sum_sub_distrib,← mul_sum,sum_neg_distrib,center,ite_mul,zero_mul]
      simp [sq]

/-- A binary population with mean u has centered squared norm q u (1-u). -/
lemma binary_norm (z : Word I) (u : ℝ) (mean : ∑ i, ((z i).toNat : ℝ) = Fintype.card I * u) :
    ∑ i, (((z i).toNat : ℝ)-u)^2 = Fintype.card I * u * (1-u) := by
  have e (i : I) : (((z i).toNat : ℝ)-u)^2 = (1-2*u)*(z i).toNat + u^2 := by
    cases z i <;> norm_num
    ring
  simp only [e,sum_add_distrib,← mul_sum,mean,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem binary_square (k : ℕ) (z : Word I) (u : ℝ)
    (mean : ∑ i, ((z i).toNat : ℝ) = Fintype.card I * u) :
    (Fintype.card I : ℝ) * (Fintype.card I - (1:ℝ)) *
        (∑ x ∈ layer I k, (picked x (fun i => (z i).toNat) - k*u)^2) =
      (layer I k).card * (k : ℝ) * (Fintype.card I - (k : ℝ)) *
        (Fintype.card I * u * (1-u)) := by
  let v := fun i => ((z i).toNat : ℝ) - u
  have center : ∑ i, v i = 0 := by simp [v,sum_sub_distrib,mean]
  have eq : (∑ x ∈ layer I k, (picked x (fun i => (z i).toNat) - k*u)^2) =
      ∑ x ∈ layer I k, picked x v ^ 2 := by
    apply sum_congr rfl; intro x hx
    simp only [picked,v,mul_sub,sum_sub_distrib,← sum_mul,population hx]
  rw [eq,centered_square k v center,← binary_norm z u mean]

/-- The two eligible incidence terms share the same mixed class. Treating
their four marginals as unrelated would lose the factor √2. -/
theorem incidence (p₀₀ p₀₁ p₁₁ : ℝ) (h₀ : 0 ≤ p₀₀) (h : 0 ≤ p₀₁) (h₁ : 0 ≤ p₁₁)
    (mass : p₀₀ + p₀₁ + p₁₁ ≤ 1) :
    Real.sqrt (p₁₁*p₀₁) + Real.sqrt (p₀₁*p₀₀) ≤ 1 / Real.sqrt 2 := by
  have e := sq_nonneg (Real.sqrt (p₁₁*p₀₁) - Real.sqrt (p₀₁*p₀₀))
  have a := Real.sq_sqrt (mul_nonneg h₁ h)
  have b := Real.sq_sqrt (mul_nonneg h h₀)
  have t := mul_le_mul_of_nonneg_left mass h
  have s : (Real.sqrt (p₁₁*p₀₁) + Real.sqrt (p₀₁*p₀₀))^2 ≤ (1 / Real.sqrt 2)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_nonneg (2*p₀₁-1)]
  exact le_of_sq_le_sq s (by positivity)

end
end GeodesicConsensus.Split
