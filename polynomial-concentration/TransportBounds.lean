module

public import TransportGenerator
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning TransportLaw
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

/-- No live signs: all positive levels vanish, including on the zero fiber. -/
theorem no_sites (P : Cube I → E) {x : State I} (hx : sites x = ∅) {k : ℕ → ℝ} (hk : k 0 = 0) :
    test P k x = 0 := by
  let z : Cube I := fun _ => false
  have hfill (w : Cube I) : fill x w = fill x z := by
    funext i
    have hi : x i ≠ none := by
      intro he
      have hm : i ∈ sites x := mem_filter.mpr ⟨mem_univ i, he⟩
      simp [hx] at hm
    cases he : x i with
    | none => exact (hi he).elim
    | some s => simp [fill, he]
  have hs (S : Finset I) (hn : S ≠ ∅) : spectrum P x S = 0 := by
    have he : (fun w => P (fill x w)) = (fun w => walsh ∅ w • P (fill x z)) := by
      funext w
      rw [hfill w]
      simp [walsh]
    rw [spectrum, he, coeff_term, ite_eq_right hn]
  unfold test raw
  rw [sum_eq_zero, zero_div]
  intro S _
  by_cases h : S = ∅
  · simp [h, hk]
  · simp [SpectralThinning.energy, hs S h]

theorem first_zero (P : Cube I → E) (d : ℕ) : J P d 0 = 0 :=
  TransportLaw.mean_zero _ fun _ hx => no_sites P hx (by simp [first])

theorem smooth_zero (P : Cube I → E) (v : ℝ) : U P 0 v = 0 := by
  apply TransportLaw.mean_zero
  intro x hx
  rw [smoothed, no_sites P hx (by simp [gen])]
  simp [smooth]

theorem first_le (hp : Poly univ d P) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : J P d a ≤ 1 := by
  refine (TransportLaw.mono ha ha' (f := test P (first d)) (g := fun _ => 1) ?_).trans_eq
    (mean_const _ _)
  intro x
  rw [test_score hp]
  exact (score_first_bounds fun S _ => coeff_degree (poly_fill hp x) S).2

theorem gen_pos (hp : Poly univ d P) {v : ℝ} (hv : 0 ≤ v) (x : State I) :
    0 ≤ test P (gen v) x := by
  rw [test_score hp]
  exact gen_nonneg _ _ hv

theorem smooth_le (hp : Poly univ d P) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    U P a v ≤ 1 := by
  refine (TransportLaw.mono ha ha' (f := smoothed P v) (g := fun _ => 1) ?_).trans_eq
    (mean_const _ _)
  intro x
  have hx := gen_pos hp hv x
  exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem gen_small {v : ℝ} (hv : 0 ≤ v) (hd : 1 ≤ d) (hdv : d*v ≤ 1) {j : ℕ} (hj : j ≤ d) :
    gen v j ≤ 2*(d*v)*first d j := by
  have hjv : j*v ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hv).trans hdv
  have he := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg (by positivity)] : |j*v| ≤ 1)
  rw [abs_of_nonneg (show 0 ≤ (j : ℝ)*v by positivity)] at he
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  calc
    gen v j ≤ Real.exp (j*v) - 1 := by
      rw [gen, Real.exp_nat_mul]
      exact sub_le_sub (pow_le_pow_left₀ (by positivity : 0 ≤ 1+v)
        (by linarith [Real.add_one_le_exp v] : 1+v ≤ Real.exp v) j) le_rfl
    _ ≤ 2*(j*v) := (le_abs_self _).trans he
    _ = _ := by unfold first; field_simp

theorem linear_point (hp : Poly univ d P) (hd : 1 ≤ d) {v : ℝ} (hv : 0 ≤ v)
    (hdv : d*v ≤ 1) (x : State I) : test P (gen v) x ≤ 2*(d*v)*test P (first d) x := by
  rw [test, test, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (expect_nonneg fun _ _ => sq_nonneg _)
  unfold raw
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  by_cases h : S.card ≤ d
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gen_small hv hd hdv h) (sq_nonneg _)
  · have hs : spectrum P x S = 0 := coeff_degree (poly_fill hp x) S (not_le.mp h)
    simp [SpectralThinning.energy, hs]

theorem smooth_linear (hp : Poly univ d P) (hd : 1 ≤ d) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : 0 ≤ v) (hdv : d*v ≤ 1) : U P a v ≤ 2*(d*v)*J P d a := by
  have h (x : State I) : smoothed P v x ≤ 2*(d*v)*test P (first d) x :=
    (div_le_self (gen_pos hp hv x) (le_add_of_nonneg_right (gen_pos hp hv x))).trans
      (linear_point hp hd hv hdv x)
  refine (TransportLaw.mono ha ha' h).trans_eq ?_
  unfold J mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The actual capped, rather than smoothed, expectation. -/
def capped (P : Cube I → E) (a v : ℝ) := mean a (fun x => min 1 (test P (gen v) x))

theorem capped_smooth (hp : Poly univ d P) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    capped P a v ≤ 2 * U P a v := by
  have h (x : State I) : min 1 (test P (gen v) x) ≤ 2 * smoothed P v x := by
    have hx := gen_pos hp hv x
    rw [smoothed, smooth, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rcases le_total (test P (gen v) x) 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  refine (TransportLaw.mono ha ha' h).trans_eq ?_
  unfold U mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end TransportPin

#print axioms TransportPin.smooth_linear
#print axioms TransportPin.capped_smooth
