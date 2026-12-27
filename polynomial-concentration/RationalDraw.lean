module

public import SpectralThinning

@[expose] public section
noncomputable section
namespace RationalDraw
open Finset Function JumpCharge
open scoped RealInnerProductSpace

variable {I E : Type*} {X : I → Type*}

/-- Two independent samples, selected coordinatewise by fair signs. -/
def draw (x y : ∀ i, X i) (z : Cube I) : ∀ i, X i := fun i => if z i then y i else x i

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]

structure Law (X : I → Type*) [∀ i, Fintype (X i)] where
  w : ∀ i, X i → ℝ
  nonneg : ∀ i s, 0 ≤ w i s
  total : ∀ i, ∑ s, w i s = 1

namespace Law
variable (p : Law X)

def prob (x : ∀ i, X i) : ℝ := ∏ i, p.w i (x i)
def mean (f : (∀ i, X i) → ℝ) := ∑ x, p.prob x * f x

def avg₂ (f : (∀ i, X i) → (∀ i, X i) → ℝ) : ℝ := p.mean fun x => p.mean (f x)

theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  have ht := Fintype.prod_sum p.w
  simp only [p.total, prod_const_one] at ht
  unfold mean prob
  rw [← sum_mul, ← ht, one_mul]

theorem mean_mono {f g : (∀ i, X i) → ℝ} (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => p.nonneg _ _)

private theorem resample (i : I) (f : (∀ i, X i) → ℝ) :
    p.mean (fun x => ∑ t, p.w i t * f (update x i t)) = p.mean f := by
  let flip : (∀ i, X i) × X i → (∀ i, X i) × X i := fun a => (update a.1 i a.2, a.1 i)
  have hi : Involutive flip := by intro a; simp [flip]
  have swap (x : ∀ i, X i) (t : X i) : p.prob (update x i t) * p.w i (x i) = p.prob x * p.w i t := by
    have he : (∏ j ∈ univ.erase i, p.w j (update x i t j)) =
        ∏ j ∈ univ.erase i, p.w j (x j) := prod_congr rfl fun j hj => by
      rw [update_of_ne (mem_erase.mp hj).1]
    unfold prob
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => p.w j (x j))
      (mem_univ i), he, update_self]; ring
  have he := Equiv.sum_comp hi.toPerm (fun a => p.prob a.1 * (p.w i a.2 * f a.1))
  change (∑ a : (∀ i, X i) × X i, p.prob (update a.1 i a.2) *
    (p.w i (a.1 i) * f (update a.1 i a.2))) = _ at he
  simp only [Fintype.sum_prod_type, ← mul_assoc, swap] at he
  unfold mean
  simp only [mul_sum, ← mul_assoc]
  rw [he]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, ← mul_sum, p.total, mul_one]

private theorem rotate (z : Cube I) (f : (∀ i, X i) → (∀ i, X i) → ℝ) :
    p.avg₂ (fun x y => f (draw x y z) (draw y x z)) = p.avg₂ f := by
  let sw : (∀ i, X i) × (∀ i, X i) → (∀ i, X i) × (∀ i, X i) := fun a =>
    (draw a.1 a.2 z, draw a.2 a.1 z)
  have hs : Involutive sw := by
    intro a
    ext i <;> cases h : z i <;> simp [sw, draw, h]
  have hp (x y : ∀ i, X i) : p.prob (draw x y z) * p.prob (draw y x z) = p.prob x * p.prob y := by
    unfold prob
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases h : z i <;> simp [draw, h, mul_comm]
  have he := Equiv.sum_comp hs.toPerm (fun a => p.prob a.1 * p.prob a.2 * f a.1 a.2)
  change (∑ a : (∀ i, X i) × (∀ i, X i), p.prob (draw a.1 a.2 z) * p.prob (draw a.2 a.1 z) *
    f (draw a.1 a.2 z) (draw a.2 a.1 z)) = _ at he
  simpa only [Fintype.sum_prod_type, hp, avg₂, mean, mul_sum, ← mul_assoc] using he

theorem mean_comm (f : (∀ i, X i) → (∀ i, X i) → ℝ) : p.avg₂ f = p.avg₂ (fun x y => f y x) := by
  simp only [avg₂, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg₂_sum {J : Type*} (s : Finset J) (f : J → (∀ i, X i) → (∀ i, X i) → ℝ) :
    p.avg₂ (fun x y => ∑ j ∈ s, f j x y) = ∑ j ∈ s, p.avg₂ (f j) := by
  have hm (v : J → (∀ i, X i) → ℝ) : p.mean (fun x => ∑ j ∈ s, v j x) =
      ∑ j ∈ s, p.mean (v j) := by simp only [mean, mul_sum]; rw [sum_comm]
  unfold avg₂
  simp_rw [hm]

theorem avg₂_smul (c : ℝ) (f : (∀ i, X i) → (∀ i, X i) → ℝ) :
    p.avg₂ (fun x y => c * f x y) = c * p.avg₂ f := by
  simp only [avg₂, mean, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A product Fourier component, allowing zero-probability points. -/
structure Component (S : Finset I) (f : (∀ i, X i) → E) : Prop where
  support : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y
  centered : ∀ i ∈ S, ∀ x, (∑ t, p.w i t • f (update x i t)) = 0

variable {p} {S R : Finset I} {f g : (∀ i, X i) → E}

private theorem cancel (hf : p.Component S f) (hg : p.Component R g)
    (z u : Cube I) (i : I) (hi : i ∈ S) (ho : i ∈ R → z i ≠ u i) :
    p.avg₂ (fun x y => ⟪f (draw x y z), g (draw x y u)⟫) = 0 := by
  let h (x y : ∀ i, X i) := ⟪f x, g (draw (draw x y z) (draw y x z) u)⟫
  have he : (fun x y => ⟪f (draw x y z), g (draw x y u)⟫) =
      fun x y => h (draw x y z) (draw y x z) := by
    funext x y
    have hd (a b : ∀ i, X i) : draw (draw a b z) (draw b a z) z = a := by
      funext j; cases e : z j <;> simp [draw, e]
    simp only [h, hd]
  rw [he, p.rotate, p.mean_comm]
  have hzero (y : ∀ i, X i) : p.mean (fun x => h x y) = 0 := by
    rw [← p.resample i]
    have hh (x : ∀ i, X i) : (∑ t, p.w i t * h (update x i t) y) = 0 := by
      have hg' (t : X i) : g (draw (draw (update x i t) y z) (draw y (update x i t) z) u) =
          g (draw (draw x y z) (draw y x z) u) := by
        apply hg.support
        intro j hj
        by_cases e : j = i
        · subst j
          have hn := ho hj
          cases hz : z i <;> cases hu : u i <;> simp [draw, hz, hu] at hn ⊢
        · simp only [draw, update_of_ne e]
      simp only [h, hg', ← real_inner_smul_left, ← sum_inner, hf.centered i hi, inner_zero_left]
    simp only [hh, mean_const]
  simp only [avg₂, hzero, mean_const]

/-- The paired covariance vanishes off the diagonal, or whenever the choices
use different copies at any coordinate of the common set. -/
theorem covariance (hf : p.Component S f) (hg : p.Component R g) (z u : Cube I) :
    p.avg₂ (fun x y => ⟪f (draw x y z), g (draw x y u)⟫) =
      if S = R ∧ ∀ i ∈ S, z i = u i then p.mean (fun x => ⟪f x, g x⟫) else 0 := by
  split
  · rename_i he
    obtain ⟨rfl, hu⟩ := he
    have eq (x y : ∀ i, X i) : g (draw x y u) = g (draw x y z) := by
      apply hg.support
      intro i hi
      simp only [draw, hu i hi]
    simp only [eq]
    have h := p.rotate z (fun x _ => ⟪f x, g x⟫)
    simpa only [avg₂, mean_const] using h
  · rename_i h
    by_cases hr : S ⊆ R
    · by_cases hs : R ⊆ S
      · have hu : ¬ ∀ i ∈ S, z i = u i := fun he => h ⟨Subset.antisymm hr hs, he⟩
        push Not at hu
        obtain ⟨i, hi, he⟩ := hu
        exact cancel hf hg z u i hi (fun _ => he)
      obtain ⟨i, hi, he⟩ := not_subset.mp hs
      refine Eq.trans ?_ (cancel hg hf u z i hi (fun h => (he h).elim))
      apply congrArg p.avg₂
      funext x y
      exact real_inner_comm _ _
    obtain ⟨i, hi, he⟩ := not_subset.mp hr
    exact cancel hf hg z u i hi (fun h => (he h).elim)

end Law
end RationalDraw
