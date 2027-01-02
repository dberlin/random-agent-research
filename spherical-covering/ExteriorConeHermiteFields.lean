module

public import ExteriorConeMiddleBudget
public import ExteriorConeHermite

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Diagonal ConeTransfer Finset

variable {s : Strip} {n : ℕ} {a K T x : ℝ}

namespace Divide

/-- Contract each signed degree only after forming its divided difference. -/
lemma expand_first_hermite (hne : x ≠ a) (n : ℕ) (K T : ℝ) (k : ℕ) (f : ℕ → ℝ) (b c : ℕ) :
    expand n K T k f b c (first n a x) = ∑ i ∈ range (k+1),
      f i * Hermite.first a x (hermite a x (fun y => mixed n K T y i b c)) := by
  simp only [expand, first, Hermite.first_hermite, diffAt, hne, ↓reduceIte, mixed,
    ← sum_sub_distrib, sum_div, ← mul_sub, mul_div_assoc]

lemma expand_second_hermite (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n)
    (hne : x ≠ a) (K T : ℝ) (k : ℕ) (f : ℕ → ℝ) (b c : ℕ) :
    expand n K T k f b c (second n a x) = ∑ i ∈ range (k+1),
      f i * (hermite a x (fun y => mixed n K T y i b c)).d := by
  unfold expand
  apply sum_congr rfl
  intro i _
  let w (j : ℕ) := (i.choose j:ℝ)*T^(i-j)*(√K/n)^j
  have hd : HasDerivAt (fun y => mixed n K T y i b c)
      (∑ j ∈ range (i+1), w j * deriv (fun y => moment n y (i+b+c) (j+c)) a) a := by
    unfold mixed
    apply HasDerivAt.fun_sum
    intro j hj
    exact ((moment_deriv hn ha (show j+c ≤ i+b+c by have := mem_range.mp hj; omega)).differentiableAt.hasDerivAt).const_mul _
  simp only [hermite, second, diffAt, hne, ↓reduceIte, hd.deriv]
  simp only [mixed, w, ← sum_sub_distrib, sum_div, ← mul_sub, mul_div_assoc]

lemma expand_value_hermite (n : ℕ) (K T a x : ℝ) (k : ℕ) (f : ℕ → ℝ) (b c : ℕ) :
    expand n K T k f b c (moment n x) = ∑ i ∈ range (k+1),
      f i * Hermite.value a x (hermite a x (fun y => mixed n K T y i b c)) := by
  simp only [Hermite.value_hermite]
  rfl

end Divide

namespace Budget

lemma price_hermite (hs : s.Covers n K) (hT : T ∈ Set.Icc (0:ℝ) 1) (hne : x ≠ axis n K T) :
    let a := axis n K T
    price s n K T x = L s n K * (hermite a x (angularG₀ n)).d -
      T * (∑ i ∈ range (degree s+1), C16.H s n K i * (hermite a x (fun y => Q n K T y (i+1))).d) +
      (1-1/(n:ℝ))*√K * (∑ i ∈ range (degree s+1), C16.H s n K i * (hermite a x (fun y => Y n K T y (i+1))).d) -
      (hermite a x (angularM n)).d -
      √K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.first a x (hermite a x (fun y => Q n K T y (i+1)))) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  simp only [price, Divide.expand_second_hermite hn (axis_band hs hT).2 hne,
    Divide.expand_first_hermite hne, sub_sub_eq_add_sub, Divide.second, Diagonal.base]
  rw [add_sub_right_comm]
  rfl

lemma aux_hermite (s : Strip) (hne : x ≠ axis n K T) :
    let a := axis n K T
    aux s n K T x =
      √K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.first a x (hermite a x (fun y => Y n K T y (i+1)))) -
      (∑ i ∈ range (degree s+1), C16.B s n K i * Hermite.first a x (hermite a x (fun y => P n K T y i))) +
      s.b.theta*√K * (∑ i ∈ range (degree s+1), C16.C s n K i * Hermite.value a x (hermite a x (fun y => Q n K T y (i+1)))) := by
  simp only [aux, Divide.expand_first_hermite hne, Divide.expand_value_hermite n K T (axis n K T) x]
  rfl

private lemma transverse (n : ℕ) (K T : ℝ) :
    (fun y => moment n y 1 1) = (fun y => Y n K T y 1) := by
  funext y
  simp [Y, mixed]

lemma loss_hermite (s : Strip) (n : ℕ) (K T x : ℝ) :
    let a := axis n K T
    let N := hermite a x (angularN n)
    let M := hermite a x (angularM n)
    let y₁ := hermite a x (fun y => Y n K T y 1)
    loss s n K T x = (Left.dhShift s:ℝ) * |T*N.d - (1-1/(n:ℝ))*√K*y₁.d| +
      0.00001*M.d + ((Left.dcShift s:ℝ)+0.00001) * |√K*Hermite.first a x N| := by
  simp only [loss, Divide.first, Divide.second, Hermite.first_hermite,
    Diagonal.base, Diagonal.retained, transverse n K T]
  rfl

lemma charge_hermite (s : Strip) (n : ℕ) (K T x : ℝ) :
    let a := axis n K T
    let N := hermite a x (angularN n)
    let M := hermite a x (angularM n)
    let y₁ := hermite a x (fun y => Y n K T y 1)
    charge s n K T x = 0.005*|Hermite.first a x M| +
      (Left.dcShift s:ℝ)*|√K*(Hermite.first a x y₁ + s.b.theta*Hermite.value a x N)| := by
  simp only [charge, Divide.first, Hermite.first_hermite, Hermite.value_hermite,
    Diagonal.base, Diagonal.retained, transverse n K T]

end Budget
end SphericalCovering.AngularLoss.Exterior.C16.Cone
