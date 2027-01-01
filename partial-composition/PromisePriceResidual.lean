module

public import PromisePriceProjection

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset Spectral BinExtraction ProductLaw
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n q k D : ℕ}

open Complex in
/-- Retain the disk radius as an adjustable parameter instead of fixing it
at 128. The extra radius will pay for the homogeneous projection. -/
lemma wide_disk (P : System g r) (p : Blocks J → ℝ)
    (d : Deg (blocks J).coord D p) (b : ∀ x, |p x| ≤ 1) (l : 0 < n) (hq : 0 < q)
    (e : 16384*(4*q)*n ≤ r) (z : Cube I) (t : ℂ) (a : ‖t‖ ≤ 512*q) :
    ‖Form.line (lift P p) bit z 0 t‖ ≤ radius n^D := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast l
  have j : 0 < r := lt_of_lt_of_le (by positivity) e
  let L : ℝ := 1/(4*n)
  have hl : 0 < L := by unfold L; positivity
  let c := fun i => t*sgn (z i)*Complex.I/(2*(P i).rate)
  have small (i : I) : ‖c i‖ ≤ L/2 := by
    have f : (16384:ℝ)*(4*q)*n ≤ r := by exact_mod_cast e
    have y := (P i).bound
    have u : 0 < (P i).rate := lt_of_lt_of_le (by positivity) y
    unfold c L
    rw [norm_div,norm_mul,norm_I,mul_one,norm_mul,norm_real,Real.norm_eq_abs,abs_sgn,mul_one,
      norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos u]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n)]
  have m (w : ℂ) (k : w ∈ Metric.ball (1:ℂ) L) : (radius n)⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ radius n := by
    rw [Metric.mem_ball,dist_eq_norm] at k
    have v := abs_le.mp ((abs_norm_sub_norm_le w 1).trans k.le)
    rw [norm_one] at v
    have y : (radius n)⁻¹ ≤ 1-L := by
      rw [inv_le_iff_one_le_mul₀ (by unfold radius; positivity)]
      unfold L radius
      field_simp
      nlinarith
    have u : L ≤ 1/(2*n) := by unfold L; field_simp; linarith
    exact ⟨by linarith,by unfold radius; linarith⟩
  have k := substitute (fun x => (p x:ℂ)) (fun i w x => (P i).law w (x i))
    (fun i x => (P i).changeAt (x i)) c small hl (fun i x => (P i).derivative (x i)) (by
      intro i x w v
      have nz : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by unfold radius; positivity) (m w v).1)
      exact ((P i).regular (x i) w nz).differentiableWithinAt)
    (fun u h => annulus_bound P p d b (R:=radius n) (by unfold radius; simp) u (fun i => m _ (h i)))
  simp only [c,Pair.affine _ _ _ _ j] at k
  simpa only [Form.line,Spectral.lift,Pi.zero_apply,zero_add,bit,mix,mul_comm t] using k

def decay (q k : ℕ) : ℝ := (1/(128*q:ℝ))^k

lemma residual_bound (P : System g r) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k)
    (fit : 16384*(4*q)*n ≤ r) (p : Blocks J → ℝ) (d : Deg (blocks J).coord (n*k-1) p)
    (cap : ∀ x, |p x| ≤ 1) (z : Cube I) :
    |avg P p z - slice P (k-1) p z| ≤ decay q k := by
  have qr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have u := ((lift_form P p).line_poly bit z 0).eval
  have e := Disk.tail (p:=Disk.series (Form.line (lift P p) bit z 0)) (k-1+1)
    (show (1:ℝ) ≤ 512*q by linarith) (by intro t h; rw [u]; exact wide_disk P p d cap hn hq fit z t h)
  rw [u,at_one] at e
  have real := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re,Complex.ofReal_re] at real
  apply real.trans
  rw [Nat.sub_add_cancel hk]
  have idx : (n*k-1)/n+1=k := by
    have a : (n*k-1)/n < k := (Nat.div_lt_iff_lt_mul hn).mpr (by
      rw [Nat.mul_comm k n]; exact Nat.sub_lt (by positivity) (by decide))
    have b : k-1 ≤ (n*k-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by
      rw [Nat.sub_mul,one_mul,Nat.mul_comm k n]; omega)
    omega
  have s := spectral_tail (n*k-1) hn
  rw [idx] at s
  rw [show 2/(512*q:ℝ) = (2/128)*(1/(4*q:ℝ)) by field_simp; ring,mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right s (by positivity : (0:ℝ) ≤ (1/(4*q:ℝ))^k)).trans
  rw [← mul_pow,decay,show (1/32:ℝ)*(1/(4*q:ℝ))=1/(128*q:ℝ) by field_simp; ring]

/-- Hahn--Banach applies to the residual before projecting it. It is
essential to extend each output row, not each Fourier coefficient. -/
lemma correction_row (P : System g r) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k)
    (fit : 16384*(4*q)*n ≤ r) (z : Cube I) :
    ∃ a : Blocks J → ℝ, (∑ x, |a x|) ≤ decay q k ∧ ∀ p, Deg (blocks J).coord (n*k-1) p →
      (∑ x, a x*p x) = avg P p z - slice P (k-1) p z := by
  let v (x : Blocks J) := (∏ i, (P i).selected (z i) (x i)) - column P (k-1) x z
  have split (p : Blocks J → ℝ) : (∑ x, v x*p x) = avg P p z - slice P (k-1) p z := by
    rw [avg,slice_expand,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold v
    ring
  obtain ⟨a,ha,h⟩ := Secret.extend_small (space (blocks J).coord (n*k-1)) v
    (show 0 ≤ decay q k by unfold decay; positivity) (fun p d b => by
      rw [split]; exact residual_bound P hn hq hk fit p d b z)
  exact ⟨a,ha,fun p d => (h p d).trans (split p)⟩

end PartialComposition.PriceDensity
