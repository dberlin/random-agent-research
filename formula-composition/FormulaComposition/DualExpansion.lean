module

public import FormulaComposition.DualMeasure
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset

variable {k D : ℕ} {X : Type} [Fintype X] [Nonempty X]

noncomputable def centered (r : X → Bool) (x : X) := boolSign (r x) - bias r

noncomputable def frequency (r : X → Bool) (b : Bool) := boolSign b / (2 * mass r b)

noncomputable def coeff (ψ : Bits k → ℝ) (R : Tables k X) (S : Finset (Fin k)) :=
  overlap ψ fun z => ∏ i ∈ S, frequency (R i) (z i)

noncomputable def tensor (R : Tables k X) (S : Finset (Fin k)) (x : Fin k → X) :=
  ∏ i ∈ S, centered (R i) (x i)

theorem centered_zero (r : X → Bool) : expUnif (centered r) = 0 := by
  have he (x) : centered r x = boolSign (r x) + -bias r := by rw [centered, sub_eq_add_neg]
  rw [show centered r = _ from funext he, expUnif_add, expUnif_const]
  exact add_neg_cancel _

theorem frequency_mass (r : X → Bool) (b : Bool) (x : X) (h : 0 < mass r b) :
    (if r x = b then (1 : ℝ) else 0) / mass r b = 1 + frequency r b * centered r x := by
  unfold frequency centered
  field_simp
  rw [mass_identity]
  cases r x <;> cases b <;> norm_num [boolSign]; ring

theorem density_delta {R : Tables k X} (h : Full R) (ψ : Bits k → ℝ) (x : Fin k → X) :
    density ψ R x = expUnif (fun z : Bits k => ψ z *
      ∏ i, (1 + frequency (R i) (z i) * centered (R i) (x i))) := by
  have he (z : Bits k) : (∏ i, (1 + frequency (R i) (z i) * centered (R i) (x i))) =
      (if output R x = z then (1 : ℝ) else 0) / law R z := by
    simp_rw [← frequency_mass _ _ _ (h _ _), prod_div_distrib]
    unfold law
    congr 1
    split
    · next hh => exact prod_eq_one fun i _ => ite_eq_left (congrFun hh i)
    · next hh =>
      have ha : ∃ i, R i (x i) ≠ z i := not_forall.mp fun e => hh (funext e)
      obtain ⟨i, hi⟩ := ha
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [he]
  simp [density, expUnif, mul_ite, div_eq_mul_inv]; ring

theorem density_expansion {R : Tables k X} (h : Full R) (ψ : Bits k → ℝ) (x : Fin k → X) :
    density ψ R x = ∑ S : Finset (Fin k), coeff ψ R S * tensor R S x := by
  rw [density_delta h]
  have he (z : Bits k) : ψ z * (∏ i, (1 + frequency (R i) (z i) * centered (R i) (x i))) =
      ∑ S : Finset (Fin k), tensor R S x * (ψ z * ∏ i ∈ S, frequency (R i) (z i)) := by
    have hu : (univ : Finset (Fin k)).powerset = univ := by ext; simp
    simp_rw [add_comm (1 : ℝ), prod_add, prod_const_one, mul_one, hu, mul_sum]
    apply sum_congr rfl
    intro S _; rw [prod_mul_distrib, tensor]; ring
  simp_rw [he]
  rw [mean_sum univ (fun S z => tensor R S x * (ψ z * ∏ i ∈ S, frequency (R i) (z i)))]
  apply sum_congr rfl
  intro S _; rw [expUnif_mul, mul_comm]; rfl

theorem Balanced.coeff_eq {R : Tables k X} (h : Balanced R) (ψ : Bits k → ℝ)
    (S : Finset (Fin k)) : coeff ψ R S = fourier ψ S := by
  simp [coeff, fourier, frequency, h.mass_eq]; rfl

omit [Nonempty X] in
theorem coeff_zero {ψ : Bits k → ℝ} (hp : ∀ S, S.card < D → fourier ψ S = 0)
    (R : Tables k X) (S : Finset (Fin k)) (hS : S.card < D) : coeff ψ R S = 0 := by
  let a (i : Fin k) := (frequency (R i) false - frequency (R i) true) / 2
  let b (i : Fin k) := (frequency (R i) false + frequency (R i) true) / 2
  let c (T : Finset (Fin k)) := (∏ i ∈ T, a i) * ∏ i ∈ S \ T, b i
  have he (z : Bits k) (i : Fin k) : frequency (R i) (z i) = a i * boolSign (z i) + b i := by
    unfold a b; cases z i <;> norm_num [boolSign] <;> ring
  have hsum (z : Bits k) : (∏ i ∈ S, frequency (R i) (z i)) =
      ∑ T ∈ S.powerset, c T * character T z := by
    simp_rw [he, prod_add]
    apply sum_congr rfl
    intro T _; rw [prod_mul_distrib, character]; unfold c; ring
  unfold coeff
  simp_rw [hsum]
  rw [overlap_sum_right _ _ (fun T z => c T * character T z)]
  apply sum_eq_zero
  intro T hT
  have hh := hp T ((card_le_card (mem_powerset.mp hT)).trans_lt hS)
  unfold fourier overlap at hh
  unfold overlap
  simp_rw [mul_left_comm _ (c T), expUnif_mul, hh, mul_zero]

theorem coeff_bound {ψ : Bits k → ℝ} (hn : expUnif (fun z => |ψ z|) ≤ 1)
    {R : Tables k X} (hb : ∀ i, |bias (R i)| ≤ 1 / 2) (S : Finset (Fin k)) :
    |coeff ψ R S| ≤ 2 ^ S.card := by
  have hs (i : Fin k) (b : Bool) : |frequency (R i) b| ≤ 2 := by
    have hh : 1 / 4 ≤ mass (R i) b := by
      rw [mass_identity]
      cases b <;> norm_num [boolSign] <;> linarith [(abs_le.mp (hb i)).1, (abs_le.mp (hb i)).2]
    have hp : 0 < 2 * mass (R i) b := by linarith
    rw [frequency, abs_div, abs_boolSign, abs_of_pos hp, div_le_iff₀ hp]; linarith
  refine (abs_expUnif_le _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right (show 0 ≤ (2 : ℝ) ^ S.card by positivity) hn)
  rw [← expUnif_mul]
  apply expUnif_mono
  intro z
  rw [abs_mul, abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simpa using prod_le_prod₀ (s := S) (f := fun i => |frequency (R i) (z i)|)
    (g := fun _ => (2 : ℝ)) (fun _ _ => abs_nonneg _) (fun i _ => hs i (z i))

end FormulaComposition.Smooth
