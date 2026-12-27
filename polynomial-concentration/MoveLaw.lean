module

public import MoveCompare
public import MoveFiber

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}

/-- The restriction probability depends only on the exterior. The inclusion
bound is pointwise, not an average over exteriors. -/
structure Mask (μ : Cube I → Finset I → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ x H, 0 ≤ μ x H
  total : ∀ x, ∑ H, μ x H = 1
  outside : ∀ x H y, μ (overwrite x H y) H = μ x H
  site : ∀ x i, (∑ H, if i ∈ H then μ x H else 0) ≤ p

/-- An arbitrary coupling of two uniform completions, presented by its conditional law. -/
structure Live (I : Type*) [Fintype I] [DecidableEq I] where
  avg : Finset I → Cube I → (Cube I → ℝ) → ℝ
  mono : ∀ H x {f g}, (∀ y, f y ≤ g y) → avg H x f ≤ avg H x g
  add : ∀ H x f g, avg H x (fun y => f y + g y) = avg H x f + avg H x g
  scale : ∀ H x c f, avg H x (fun y => c*f y) = c * avg H x f
  const : ∀ H x c, avg H x (fun _ => c) = c
  uniform : ∀ H x f, (𝔼 y, avg H (overwrite x H y) f) = 𝔼 y, f (overwrite x H y)

def resample (I : Type*) [Fintype I] [DecidableEq I] : Live I where
  avg H x f := 𝔼 y, f (overwrite x H y)
  mono _ _ _ _ h := expect_le_expect fun _ _ => h _
  add _ _ _ _ := expect_add_distrib ..
  scale _ _ _ _ := (mul_expect ..).symm
  const _ _ _ := expect_const univ_nonempty _
  uniform _ _ _ := by simp only [overwrite_overwrite, expect_const univ_nonempty]

def flip (x : Cube I) (H : Finset I) := overwrite x H (fun i => !x i)

def reverse (I : Type*) [Fintype I] [DecidableEq I] : Live I where
  avg H x f := f (flip x H)
  mono _ _ _ _ h := h _
  add _ _ _ _ := rfl
  scale _ _ _ _ := rfl
  const _ _ _ := rfl
  uniform H x f := by
    let neg : Cube I → Cube I := fun y i => !y i
    have hi : Function.Involutive neg := by intro y; funext i; simp [neg]
    have he (y : Cube I) : flip (overwrite x H y) H = overwrite x H (neg y) := by
      funext i; by_cases hh : i ∈ H <;> simp [flip, overwrite, neg, hh]
    simp only [he,expect_eq_sum_div_card]
    exact congrArg (· / _) (Equiv.sum_comp hi.toPerm (fun y => f (overwrite x H y)))

variable {μ : Cube I → Finset I → ℝ}

def mixture (μ : Cube I → Finset I → ℝ) (L : Live I) (f : Cube I → Cube I → ℝ) :=
  𝔼 x, ∑ H, μ x H * L.avg H x (f x)

theorem Mask.mix_left (m : Mask μ p) (L : Live I) (f : Cube I → ℝ) :
    mixture μ L (fun x _ => f x) = 𝔼 x, f x := by
  simp only [mixture,L.const, ← sum_mul,m.total,one_mul]

theorem Mask.mix_right (m : Mask μ p) (L : Live I) (f : Cube I → ℝ) :
    mixture μ L (fun _ y => f y) = 𝔼 y, f y := by
  rw [← m.mix_left L f,mixture,mixture,expect_sum_comm,expect_sum_comm]
  apply sum_congr rfl
  intro H _
  rw [← fresh H (fun x => μ x H * L.avg H x f), ← fresh H (fun x => μ x H * L.avg H x (fun _ => f x))]
  simp only [m.outside,L.const, ← mul_expect, L.uniform]

theorem Mask.mix_bound (m : Mask μ p) (L : Live I) (f : Cube I → ℝ) :
    mixture μ L (gap f) ≤ 1*p*(𝔼 x, edges f univ x) := by
  have hf (H : Finset I) (x : Cube I) : (𝔼 z, L.avg H (overwrite x H z) (gap f (overwrite x H z))) ≤
      𝔼 z, edges f H (overwrite x H z) := by
    let c := liveMean f x H
    have h (z : Cube I) : L.avg H (overwrite x H z) (gap f (overwrite x H z)) ≤
        2 * ‖f (overwrite x H z)-c‖^2 + 2 * L.avg H (overwrite x H z) (fun y => ‖f y-c‖^2) := by
      rw [← L.scale, ← L.const H (overwrite x H z) (2 * ‖f (overwrite x H z)-c‖^2), ← L.add]
      apply L.mono
      intro y
      simp only [gap,Real.norm_eq_abs,sq_abs]
      nlinarith [sq_nonneg (f (overwrite x H z) + f y - 2*c)]
    refine (expect_le_expect fun z _ => h z).trans ?_
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, L.uniform]
    have he : (𝔼 y, ‖f (overwrite x H y)-c‖^2) = liveSigma f x H ^2 := by
      rw [liveSigma,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    rw [he]
    linarith [poincare f x H]
  have hh (H : Finset I) : (𝔼 x, μ x H * L.avg H x (gap f x)) ≤ 𝔼 x, μ x H * edges f H x := by
    rw [← fresh H (fun x => μ x H * L.avg H x (gap f x)), ← fresh H (fun x => μ x H * edges f H x)]
    simp only [m.outside, ← mul_expect]
    exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (hf H x) (m.nonneg x H)
  rw [mixture,expect_sum_comm]
  refine (sum_le_sum fun H _ => hh H).trans ?_
  rw [← expect_sum_comm,one_mul,mul_expect]
  apply expect_le_expect
  intro x _
  have he (H : Finset I) : μ x H * edges f H x =
      ∑ i, (if i ∈ H then μ x H else 0)*‖f x - f (toggle i x)‖^2 := by
    simp [edges,mul_sum,ite_mul]
  simp only [he]
  rw [sum_comm,edges,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (m.site x i) (sq_nonneg _)

def Mask.pair (m : Mask μ p) (L : Live I) : Pair I p 1 where
  avg := mixture μ L
  mono h := expect_le_expect fun x _ => sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (L.mono H x (h x)) (m.nonneg x H)
  add _ _ := by simp only [mixture,L.add,mul_add,sum_add_distrib,expect_add_distrib]
  scale c f := by simp only [mixture,L.scale,mul_left_comm _ c,← mul_sum, ← mul_expect]
  left := m.mix_left L
  right := m.mix_right L
  bound := m.mix_bound L

theorem independent {ν : Finset I → ℝ} (hn : ∀ H, 0 ≤ ν H) (ht : ∑ H, ν H = 1)
    (hs : ∀ i, (∑ H, if i ∈ H then ν H else 0) ≤ p) : Mask (fun _ => ν) p where
  nonneg _ := hn
  total _ := ht
  outside _ _ _ := rfl
  site _ := hs

end Move
#print axioms Move.Mask.pair
