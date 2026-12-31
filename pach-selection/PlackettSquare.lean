module

public import PlackettTrace

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter MeasureTheory Set
open scoped Topology
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ}

lemma flux_factor (b : Bool) (r : ℝ) {F D : ℝ → ℝ} (diff : ∀ s, HasDerivAt F (D s) s)
    (decay : Tendsto F (cocompact ℝ) (𝓝 0)) (int : Integrable (fun s => r * (gate b s * D s))) :
    (∫ s, r * (gate b s * D s)) = r * (-boundary b * F 0) := by
  by_cases hr : r = 0
  · simp [hr]
  have h := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr) _).mp int
  rw [integral_const_mul,flux b diff decay h]

variable (b : Bool) (r : ℝ) (x : κ → ℝ) (i j : κ)

def square (P : Matrix κ κ ℝ) (p : ℝ × ℝ) :=
  (r * gate b p.1) * (gate b p.2 * mixed P j i (line (line x i p.1) j p.2))

lemma square_integral (hp : P.PosDef) (hi : x i = 0) (hj : x j = 0) (ne : i ≠ j)
    (int : Integrable (square b r x i j P)) :
    (∫ p, square b r x i j P p) = boundary b * (r * bell P x) := by
  let G (s : ℝ) := r * (-boundary b) * (gate b s * gradient P i (line x i s))
  have eq : (fun s => ∫ t, square b r x i j P (s,t)) =ᵐ[volume] G := by
    filter_upwards [int.prod_right_ae] with s hs
    have zj : line x i s j = 0 := by simp [line,Pi.single_eq_of_ne ne.symm,hj]
    have h := flux_factor b (r * gate b s) (second hp (line x i s) j i)
      (gradient_decay hp (line x i s) j i zj) hs
    refine h.trans ?_
    have hz : line (line x i s) j 0 = line x i s := by simp [line]
    rw [hz]
    unfold G
    ring
  have hG : Integrable G := int.integral_prod_left.congr eq
  refine (integral_prod _ int).trans ((integral_congr_ae eq).trans ?_)
  have h := flux_factor b (r * (-boundary b)) (first hp x i) (bell_decay hp x i hi) hG
  refine h.trans ?_
  rw [show line x i 0 = x by simp [line]]
  cases b <;> simp [boundary]

end PachSelection.Orthant.Flux
