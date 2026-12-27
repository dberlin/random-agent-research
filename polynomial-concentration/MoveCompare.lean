module

public import MoveWeight
public import MoveGram

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}

def noise (p : ℝ) (f : Cube I → Cube I → ℝ) : ℝ :=
  splitAvg univ p (fun H => 𝔼 x, 𝔼 y, f x (overwrite x H y))

def gap (f : Cube I → ℝ) (x y : Cube I) := (f x - f y)^2

def weight (p : ℝ) (S : Finset I) := 1 - (1-p)^S.card

theorem spectrum_noise (p : ℝ) (f : Cube I → ℝ) :
    noise p (gap f) = 2 * ∑ S, weight p S * ‖TransportPin.coeff f S‖ ^ 2 := by
  have h (H : Finset I) (x : Cube I) :
      (𝔼 y, gap f x (overwrite x H y)) = (f x)^2 - 2 * f x * liveMean f x H +
        (𝔼 y, (f (overwrite x H y))^2) := by
    simp only [gap, sub_sq, expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty,
      ← mul_expect]
    rw [liveMean, expect_eq_sum_div_card, card_univ, smul_eq_mul, div_eq_inv_mul]
  have hw (S H : Finset I) (x : Cube I) : (𝔼 y, walsh S (overwrite x H y)) =
      if Disjoint S H then walsh S x else 0 := by
    split
    · rename_i hs
      have hh (y : Cube I) : walsh S (overwrite x H y) = walsh S x :=
        prod_congr rfl fun i hi => by simp [overwrite, disjoint_left.mp hs hi]
      simp only [hh,expect_const univ_nonempty]
    · rename_i hs
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hs
      have hh := expect_toggle i (fun y => walsh S (overwrite x H y))
      simp only [← toggle_live hj, walsh_toggle, ite_eq_left hi, expect_neg_distrib] at hh
      linarith
  have hm (H : Finset I) (x : Cube I) : liveMean f x H =
      ∑ S, (if Disjoint S H then walsh S x else 0) * TransportPin.coeff f S := by
    have hh : liveMean f x H = 𝔼 y, f (overwrite x H y) := by
      rw [liveMean, expect_eq_sum_div_card, card_univ, smul_eq_mul, div_eq_inv_mul]
    rw [hh]
    conv_lhs => arg 2; ext y; rw [← RationalWalsh.inversion f (overwrite x H y)]
    simp only [smul_eq_mul,expect_sum_comm, ← expect_mul,hw]; rfl
  have hx (H : Finset I) : (𝔼 x, 2 * f x * liveMean f x H) =
      2 * ∑ S, if Disjoint S H then ‖TransportPin.coeff f S‖ ^ 2 else 0 := by
    simp only [hm, mul_sum, expect_sum_comm]
    apply sum_congr rfl
    intro S _
    split
    · have hc : (𝔼 x, f x * walsh S x) = TransportPin.coeff f S := by
        rw [TransportPin.coeff, expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
        simp only [smul_eq_mul, mul_comm (walsh _ _)]
      have he (x : Cube I) : 2 * f x * (walsh S x * TransportPin.coeff f S) =
          2 * ((f x * walsh S x) * TransportPin.coeff f S) := by ring
      simp only [he, ← mul_expect, ← expect_mul, hc, Real.norm_eq_abs, sq_abs]; ring
    · simp
  have hh (H : Finset I) : (𝔼 x, 𝔼 y, gap f x (overwrite x H y)) =
      2 * (𝔼 x, (f x)^2) - 2 * ∑ S, if Disjoint S H then ‖TransportPin.coeff f S‖ ^ 2 else 0 := by
    simp only [h, expect_add_distrib, expect_sub_distrib, hx, fresh H (fun x => (f x)^2)]
    ring
  have hsub (g j : Finset I → ℝ) : splitAvg univ p (fun H => g H - j H) =
      splitAvg univ p g - splitAvg univ p j := by simp only [splitAvg,mul_sub,sum_sub_distrib]
  have ht : (𝔼 x, (f x)^2) = ∑ S, ‖TransportPin.coeff f S‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, RationalWalsh.coeff, TransportPin.coeff] using
      (RationalWalsh.parseval f).symm
  simp only [noise, hh, hsub, split_const, split_mul, split_sum, miss, ht, weight,
    sub_mul, one_mul, sum_sub_distrib, mul_sub]

/-- Uniform second endpoint and a scalar Dirichlet comparison. Energies here
are squared differences, i.e. four times the paper's influence normalization. -/
structure Pair (I : Type*) [Fintype I] [DecidableEq I] (p A : ℝ) where
  avg : (Cube I → Cube I → ℝ) → ℝ
  mono : ∀ {f g}, (∀ x y, f x y ≤ g x y) → avg f ≤ avg g
  add : ∀ f g, avg (fun x y => f x y + g x y) = avg f + avg g
  scale : ∀ c f, avg (fun x y => c*f x y) = c * avg f
  left : ∀ f : Cube I → ℝ, avg (fun x _ => f x) = 𝔼 x, f x
  right : ∀ f : Cube I → ℝ, avg (fun _ y => f y) = 𝔼 y, f y
  bound : ∀ f, avg (gap f) ≤ A*p*(𝔼 x, edges f univ x)

variable {A : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem weight_lower (h : 0 ≤ p) (h' : p ≤ 1) (S : Finset I) :
    min 1 (p * S.card) ≤ 2 * weight p S := by
  have hp := sub_nonneg.mpr h'
  have hx : (1 + S.card*p)*(1-p)^S.card ≤ 1 := calc
    _ ≤ (1+p)^S.card * (1-p)^S.card := mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (by linarith : -2 ≤ p) S.card) (by positivity)
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith)
  unfold weight
  rcases le_total (p*S.card) 1 with ht|ht
  · rw [min_eq_right ht]; nlinarith [pow_le_one₀ hp (by linarith : 1-p ≤ 1) (n := S.card)]
  · rw [min_eq_left ht]; nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (1-p)^S.card by positivity)]

theorem Pair.scalar (L : Pair I p A) (hA : 1 ≤ A) (h : 0 ≤ p) (h' : p ≤ 1) (f : Cube I → ℝ) :
    L.avg (gap f) ≤ 8 * A * noise p (gap f) := by
  let c := TransportPin.coeff f
  let b (S : Finset I) := if p*S.card ≤ 1 then c S else 0
  let g (x : Cube I) := ∑ S, walsh S x • b S
  let j (x : Cube I) := f x - g x
  have he (x : Cube I) : j x = ∑ S, walsh S x • (c S - b S) := by
    unfold j g
    conv_lhs => lhs; rw [← RationalWalsh.inversion f x]
    simp only [smul_sub,sum_sub_distrib]; rfl
  have hcoeff (S : Finset I) : TransportPin.coeff g S = b S := by
    have hh : TransportPin.coeff g S = ∑ T, TransportPin.coeff (fun x => walsh T x • b T) S := by
      simp only [TransportPin.coeff,g,smul_sum]; rw [sum_comm]
    simp only [hh, TransportPin.coeff_term, sum_ite_eq, mem_univ, ite_true]
  have ht (x y : Cube I) : gap f x y ≤ 2 * gap g x y + 4 * (‖j x‖^2 + ‖j y‖^2) := by
    simp only [gap,j, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f x-f y-2*(g x-g y)),sq_nonneg (f x-g x + (f y-g y))]
  refine (L.mono ht).trans ?_
  rw [L.add, L.scale, L.scale, L.add, L.left, L.right, spectrum_noise]
  refine (add_le_add (mul_le_mul_of_nonneg_left (L.bound g) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl).trans ?_
  simp only [dirichlet, hcoeff, he, synth_energy, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  change _ ≤ 8 * A * (2 * (weight p S * ‖c S‖^2))
  have hn := weight_lower h h' S
  have ha : 0 ≤ A := by linarith
  unfold b
  split
  · rename_i hs
    rw [min_eq_right hs] at hn
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg ha (sq_nonneg ‖c S‖))]
  · rename_i hs
    rw [min_eq_left (le_of_not_ge hs)] at hn
    simp only [sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg ha (sq_nonneg ‖c S‖)),
      mul_le_mul_of_nonneg_right hA (sq_nonneg ‖c S‖)]

def distSq (R : Cube I → Cube I → ℝ) (x y : Cube I) := R x x + R y y - 2 * R x y

theorem Pair.gram (L : Pair I p A) (hA : 1 ≤ A) (h : 0 ≤ p) (h' : p ≤ 1)
    {R : Cube I → Cube I → ℝ} (hR : Gram R) :
    L.avg (distSq R) ≤ 8 * A * noise p (distSq R) := by
  induction hR with
  | rank a =>
    have he : distSq (fun x y => a x*a y) = gap a := by funext x y; unfold gap distSq; ring
    rw [he]; exact L.scalar hA h h' a
  | @add f g _ _ ih jh =>
    have he : distSq (fun x y => f x y + g x y) = fun x y => distSq f x y + distSq g x y := by
      funext x y; unfold distSq; ring
    rw [he, L.add]
    simp only [noise,expect_add_distrib,split_add,mul_add]
    exact add_le_add ih jh

end Move
#print axioms Move.Pair.gram
