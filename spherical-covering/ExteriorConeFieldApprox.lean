module

public import ExteriorConeFactors
public import ExteriorLaurentField
public import ExteriorPlaneCharge
import all ExteriorLaurentField
import all ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
open Ops Finset Laurent

/-- Ordinary radial and reciprocal Chebyshev coefficients in units of 2⁻⁴⁴. -/
abbrev Ticks := List (List ℤ)

/-- The unreduced field can reach radial degree 42 after all shifts. -/
abbrev Wide := Laurent 89 767

def tick (q : Ticks) (i j : ℕ) := (q[i]?.getD [])[j]?.getD 0

/-- Expand a Chebyshev row into symmetric Laurent pairs. At frequency zero
both copies occupy the central lane. -/
def centered {m w : ℕ} (d : ℕ) (c : ℕ → ℤ) : Data m w :=
  Laurent.Field.collect (fun j => (((xMode j).data.scale (c j)).shift (d-j) 0)) (d+1)

def row (q : Ticks) (i : ℕ) : Data 53 223 := centered 11 (tick q i)

/-- Reconstruct the tick array on the full field grid, with radius fastest.
No source coefficient is truncated when taking the residual below. -/
def reconstructed (q : Ticks) : Wide :=
  ⟨Laurent.Field.collect (fun j =>
    let r := centered 13 (fun i => tick q i j)
    r.shift 0 (11+j) + r.shift 0 (11-j)) 12, 13, 11, 2^46⟩

def approx (src : Wide) (q : Ticks) : Contraction.Field :=
  let r := reconstructed q
  ⟨row q, r.charge, (src-r).charge⟩

noncomputable section
variable {m w : ℕ} {x u : ℂ} {X Y : ℝ}

private lemma centered_eval (d : ℕ) (c : ℕ → ℤ) (hx : ‖x‖ = 1) (he : x+x⁻¹ = 2*(X:ℂ))
    (u : ℂ) : Raw x u (centered d c : Data m w)
      ((∑ j ∈ range (d+1), (c j:ℂ) * (cheb X j:ℂ)) * 2 * x^d) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  rw [sum_mul, sum_mul]
  apply Raw.sum
  intro j hj
  have h : Raw x u (xMode j : Laurent m w).data ((cheb X j:ℂ)*2*x^j) := by
    refine ⟨_,(Models.xPow (2*j)).add Models.one,?_⟩
    rw [map_add, map_pow, atX, map_one, mul_comm _ (2:ℂ), symmetric hn he, two_mul,
      pow_add, inv_pow, add_mul, inv_mul_cancel₀ (pow_ne_zero _ hn)]
  convert (h.scale (c j)).shift (d-j) 0 using 1
  rw [pow_zero, mul_one, mul_assoc (c j:ℂ) _ (x^(d-j)), mul_assoc _ (x^j),
    ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
  ring

private lemma dims (d : ℕ) (c : ℕ → ℤ) (l : ℕ) (hl : l ≤ d+1) :
    let r := Laurent.Field.collect (stride := m) (w := w)
      (fun j => ((xMode j).data.scale (c j)).shift (d-j) 0) l
    r.cols ≤ 2*d+1 ∧ r.rows ≤ 1 := by
  induction l with
  | zero => exact ⟨show 1 ≤ 2*d+1 by omega, le_rfl⟩
  | succ l ih =>
    obtain ⟨hc,hr⟩ := ih (by omega)
    exact ⟨max_le hc (show max (2*l+1) 1 + (d-l) ≤ 2*d+1 by omega), max_le hr le_rfl⟩

private def radial (q : Ticks) (Y : ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range 12, (tick q i j:ℝ) * cheb Y j) * 2

private lemma row_eval (q : Ticks) (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*(Y:ℂ)) (i : ℕ) :
    ∃ p, Models (row q i) p ∧ Plane.Box p 23 1 ∧
      (∑ j ∈ range 53, ((p.coeff 0).coeff j:ℂ)*u^j)/u^11 = (radial q Y i:ℂ) := by
  obtain ⟨p,hp,h⟩ := centered_eval (m := 53) (w := 223) 11 (tick q i) hu he 1
  obtain ⟨hc,hr⟩ := dims (m := 53) (w := 223) 11 (tick q i) 12 le_rfl
  have hb : Plane.Box p 23 1 :=
    ⟨hp.box.hy.trans_le hr,fun j hj => (hp.box.hx j (by
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
      exact Nat.zero_lt_of_lt hp.box.hy)).trans_le hc⟩
  have hw : Models ({row q i with cols := 53, rows := 1}) p :=
    ⟨⟨hb.hy,fun j hj => (hb.hx j hj).trans (by decide : 23 < 53)⟩,hp.mass,hp.word⟩
  refine ⟨p,hp,hb,?_⟩
  have heval := hw.eval_sum u 1
  change Plane.atXY u 1 p = ∑ j ∈ range 1, ∑ k ∈ range 53,
    ((p.coeff j).coeff k:ℂ)*u^k*1^j at heval
  simp only [sum_range_one, one_pow, mul_one] at heval
  rw [← heval, h, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))]
  unfold radial
  push_cast
  rfl

private lemma reconstructed_eval (q : Ticks) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (he : x+x⁻¹ = 2*(X:ℂ)) (ht : u+u⁻¹ = 2*(Y:ℂ)) :
    Eval x u (reconstructed q) (((∑ i ∈ range 14, radial q Y i * cheb X i)/2^45 : ℝ):ℂ) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let r := fun j => centered (m := 89) (w := 767) 13 (fun i => tick q i j)
  let v := fun j => (∑ i ∈ range 14, (tick q i j:ℂ) * (cheb X i:ℂ)) * 2 * x^13
  have h : Raw x u (reconstructed q).data
      (∑ j ∈ range 12, v j * (2*(cheb Y j:ℂ)) * u^11) := by
    apply Raw.sum
    intro j hj
    have hr : Raw x u (r j) (v j) := centered_eval 13 _ hx he u
    convert (hr.shift 0 (11+j)).add (hr.shift 0 (11-j)) using 1
    rw [symmetric hn ht, pow_add, pow_sub₀ _ hn (Nat.le_of_lt_succ hj), ← inv_pow]
    ring
  refine ⟨show 0 < 2^46 by decide,?_⟩
  change Raw x u (reconstructed q).data _
  convert h using 1
  simp only [reconstructed, radial, v, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Nat.cast_pow, Nat.cast_ofNat, sum_mul, sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem correct {src : Wide} {f : ℝ} (q : Ticks) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (he : x+x⁻¹ = 2*(X:ℂ)) (ht : u+u⁻¹ = 2*(Y:ℂ)) (hs : Eval x u src (f:ℂ)) :
    (approx src q).Correct u X f := by
  choose p hp hb hv using row_eval q hu ht
  have h := reconstructed_eval q hx hu he ht
  refine ⟨p,radial q Y,fun i _ => ⟨hp i,hb i,hv i⟩,?_,?_⟩
  · exact h.bound hx hu
  exact (hs.sub h).bound hx hu

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
