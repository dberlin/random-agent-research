module

public import SpectralThinning
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
noncomputable section
namespace Confidence
open scoped BigOperators
open Finset JumpCharge SpectralThinning

private def evenPart (a b : ℝ) (m : ℕ) := (((a+b)^2)^m + ((a-b)^2)^m)/2
private def crossPart (a b : ℝ) (m : ℕ) := a*b*(((a+b)^2)^m - ((a-b)^2)^m)/2

private theorem step (a b : ℝ) (m : ℕ) :
    evenPart a b (m+1) = (a^2+b^2)*evenPart a b m + 2*crossPart a b m ∧
    crossPart a b (m+1) = (a^2+b^2)*crossPart a b m + 2*a^2*b^2*evenPart a b m := by
  unfold evenPart crossPart
  constructor <;> simp only [pow_succ _ m] <;> ring

private theorem cross (a b : ℝ) (m : ℕ) :
    0 ≤ crossPart a b m ∧ crossPart a b m ≤ 2*m*b^2*evenPart a b m := by
  induction m with
  | zero => simp [crossPart]
  | succ m ih =>
    have he : 0 ≤ evenPart a b m := by unfold evenPart; positivity
    obtain ⟨hl,hu⟩ := ih
    rw [(step a b m).2, (step a b m).1, Nat.cast_succ]
    constructor
    · positivity
    calc
      _ ≤ (a^2+b^2)*(2*m*b^2*evenPart a b m) + 2*(a^2+b^2)*b^2*evenPart a b m := by
        gcongr; exact le_add_of_nonneg_right (sq_nonneg b)
      _ = 2*((m:ℝ)+1)*b^2*((a^2+b^2)*evenPart a b m) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

private theorem pair (a b : ℝ) (m : ℕ) :
    evenPart a b m ≤ (a^2 + (1+4*m)*b^2)^m := by
  induction m with
  | zero => norm_num [evenPart]
  | succ m ih =>
    rw [(step a b m).1, Nat.cast_succ]
    calc
      _ ≤ (a^2+b^2)*evenPart a b m + 2*(2*m*b^2*evenPart a b m) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cross a b m).2 (by norm_num))
      _ = (a^2+(1+4*m)*b^2)*evenPart a b m := by ring
      _ ≤ (a^2+(1+4*m)*b^2)^(m+1) := by
        rw [pow_succ' _ m]
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by gcongr; linarith

variable {X : Type*} [Fintype X] {m : ℕ}

private theorem vanish {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : 0 < m)
    (h : (𝔼 x, f x ^ m) ≤ (0:ℝ)^m) (x : X) : f x = 0 := by
  rw [zero_pow hm.ne'] at h
  symm
  refine (hf x).eq_or_lt.resolve_right fun hx => ?_
  exact (not_lt.mpr h) (expect_pos' (fun y _ => pow_nonneg (hf y) m)
    ⟨x, mem_univ _, pow_pos hx m⟩)

private theorem combine {f g : X → ℝ} {A B : ℝ} (hm : 0 < m)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (𝔼 x, f x ^ m) ≤ A^m) (k : (𝔼 x, g x ^ m) ≤ B^m) :
    (𝔼 x, (f x + g x)^m) ≤ (A+B)^m := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [vanish hf hm h, zero_add]; exact k
  rcases hb.eq_or_lt with rfl|hb
  · simp only [vanish hg hm k, add_zero]; exact h
  have hab : 0 < A+B := by positivity
  have w : A/(A+B) + B/(A+B) = 1 := by rw [← add_div, div_self hab.ne']
  have pt (x : X) : (f x+g x)^m / (A+B)^m ≤
      A/(A+B)*(f x ^ m / A^m) + B/(A+B)*(g x ^ m / B^m) := by
    have hv := (convexOn_pow m).2 (show f x/A ∈ Set.Ici (0:ℝ) from div_nonneg (hf x) ha.le)
      (show g x/B ∈ Set.Ici (0:ℝ) from div_nonneg (hg x) hb.le)
      (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le) w
    simp only [smul_eq_mul, div_pow] at hv
    rw [show A/(A+B)*(f x/A) + B/(A+B)*(g x/B) = (f x+g x)/(A+B) by field_simp,
      div_pow] at hv
    exact hv
  have hv := expect_le_expect (s := univ) fun x _ => pt x
  simp only [← expect_div, expect_add_distrib, ← mul_expect] at hv
  exact (div_le_one (pow_pos hab m)).mp (hv.trans (calc
    _ ≤ A/(A+B)*1 + B/(A+B)*1 := add_le_add
      (mul_le_mul_of_nonneg_left ((div_le_one (pow_pos ha m)).mpr h) (by positivity))
      (mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hb m)).mpr k) (by positivity))
    _ = 1 := by simpa using w))

variable {I : Type*} [Fintype I] [DecidableEq I]

def series (H : Finset I) (c : Finset I → ℝ) (x : Cube I) :=
  ∑ S ∈ H.powerset, walsh S x * c S

def budget (H : Finset I) (c : Finset I → ℝ) (m : ℕ) :=
  ∑ S ∈ H.powerset, c S ^ 2 * (1+4*(m:ℝ))^S.card

omit [Fintype I] in
private theorem split_series {H : Finset I} {i : I} (hi : i ∉ H) (c : Finset I → ℝ) (x : Cube I) :
    series (insert i H) c x = series H c x + (if x i then -1 else 1) *
      series H (fun S => c (insert i S)) x := by
  unfold series
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hs
  rw [walsh,prod_insert (notMem_mono (mem_powerset.mp hs) hi),mul_assoc]
  rfl

omit [Fintype I] in
private theorem fixed {H : Finset I} {i : I} (hi : i ∉ H) (c : Finset I → ℝ) (x : Cube I) :
    series H c (toggle i x) = series H c x := by
  apply sum_congr rfl
  intro S hs
  simp [walsh_toggle, notMem_mono (mem_powerset.mp hs) hi]

/-- A finite scalar Walsh moment bound, with no restriction on the support degrees. -/
theorem moment (H : Finset I) (c : Finset I → ℝ) (hm : 0 < m) :
    (𝔼 x, (series H c x ^ 2)^m) ≤ budget H c m ^ m := by
  induction H using Finset.induction_on generalizing c with
  | empty => simp [series, budget, walsh, expect_const univ_nonempty]
  | @insert i H hi ih =>
    let b := fun S => c (insert i S)
    let D : ℝ := 1+4*m
    have hd : 0 ≤ D := by unfold D; positivity
    have bd : budget (insert i H) c m = budget H c m + D * budget H b m := by
      unfold budget
      rw [sum_powerset_insert hi, mul_sum]
      congr 1
      apply sum_congr rfl
      intro S hs
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) hi),pow_succ]
      unfold D; ring
    let f := fun x => (series (insert i H) c x ^ 2)^m
    have he : (𝔼 x, f x) = 𝔼 x, (f x + f (toggle i x))/2 := by
      rw [← expect_div, expect_add_distrib, expect_toggle]; ring
    rw [bd]
    refine he.le.trans ((expect_le_expect fun x _ => ?_).trans
      (combine (f := fun x => series H c x ^ 2) (g := fun x => D * series H b x ^ 2)
        hm (fun _ => sq_nonneg _) (fun _ => by positivity) (by unfold budget; positivity)
        (by unfold budget; positivity) (ih c) ?_))
    · simp only [f, split_series hi, fixed hi, b]
      have ht : toggle i x i = !(x i) := by simp [toggle]
      rw [ht]
      cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg]
      · exact pair _ _ m
      · rw [add_comm (((series H c x - _) ^ 2)^m)]; exact pair _ _ m
    · simp only [mul_pow, ← mul_expect]
      exact mul_le_mul_of_nonneg_left (ih b) (pow_nonneg hd m)

end Confidence
#check Confidence.moment
#print axioms Confidence.moment
