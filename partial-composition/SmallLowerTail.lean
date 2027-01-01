module
public import SmallLowerRadius

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)}
  {r n D k j : ℕ} {ε : ℝ}

private theorem annulus_power (l : 0 < n) : radius n ^ n ≤ 2 := by
  have g : 1 ≤ radius n := by unfold radius; simp
  calc
    _ ≤ (Real.exp (1/(2*n)))^n := by
      apply pow_le_pow_left₀ (by linarith)
      unfold radius
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (1/2) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 2 := by
      have a := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at a
      linarith

/-- Keep j Taylor coefficients. The unused factor 32^(j-1) pays the unit-bound
repair, including the first-coefficient case j = 1. -/
theorem scaled_tail (l : 0 < n) (pos : 0 < j) (cut : D ≤ n*j) (fit : digits ε ≤ k*j) :
    radius n ^ D * (2/(128 * (2:ℝ)^k))^j * 2^digits ε ≤ 1/32 := by
  have g : 1 ≤ radius n := by unfold radius; simp
  have a : radius n ^ D ≤ 2^j := by
    apply (pow_le_pow_right₀ g cut).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (annulus_power l) _
  calc
    _ ≤ (2:ℝ)^j * (2/(128 * 2^k))^j * 2^(k*j) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity))
        (pow_le_pow_right₀ (by norm_num) fit) (by positivity) (by positivity)
    _ = (1/32:ℝ)^j := by
      rw [pow_mul,← mul_pow,← mul_pow]
      have eq : 2 * (2/(128 * (2:ℝ)^k)) * 2^k = 1/32 := by
        rw [← mul_div_assoc,← div_div,div_mul_cancel₀ _ (by positivity)]
        norm_num
      rw [eq]
    _ ≤ (1/32:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) pos
    _ = _ := pow_one _

open Complex in
theorem approximate_average (P : System g r) (p : Blocks J → ℝ) (d : Deg (blocks J).coord D p)
    (b : ∀ x, |p x| ≤ 1) (l : 0 < n) (scale : 16384 * 2^k * n ≤ r)
    (cut : D ≤ n*(j+1)) (fit : digits ε ≤ k*(j+1)) :
    ∃ Q, Deg (ordinary ι).coord j Q ∧ ∀ z, |avg P p z - Q z| * 2^digits ε ≤ 1/32 := by
  have h := lift_form P p
  have trunc := h.truncate bit (m:=1) (fun i => Deg.var _) j
  obtain ⟨Q,a,u⟩ := trunc.apply_real (m:=0) (fun _ _ => 0) (fun _ => Deg.const 0)
  refine ⟨Q,by simpa using a,fun z => ?_⟩
  have line := h.line_poly bit z 0
  have rad : (1:ℝ) ≤ 128 * (2:ℝ)^k := by
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)
    linarith
  have bnd := Disk.tail (p:=Disk.series (Form.line (Spectral.lift P p) bit z 0)) (j+1) rad
    (by intro t q; rw [line.eval]; exact lift_scaled P p d b l scale z t q)
  have err := (mul_le_mul_of_nonneg_right bnd (by positivity : 0 ≤ (2:ℝ)^digits ε)).trans
    (scaled_tail l (Nat.succ_pos j) cut fit)
  rw [line.eval,Spectral.at_one] at err
  have he : Form.cut (Spectral.lift P p) bit j z 0 = (Q z:ℂ) := by
    change Form.cut (Spectral.lift P p) bit j z (fun _ => 0) = (Q z:ℂ)
    simpa only [ofReal_zero] using u z
  unfold Form.cut at he
  rw [he,← ofReal_sub,norm_real,Real.norm_eq_abs] at err
  exact err

end PartialComposition.SmallError
