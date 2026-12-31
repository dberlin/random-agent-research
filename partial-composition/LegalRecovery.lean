module

public import LegalEvolution

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.LegalProduct
open Spectral Finset Complex
open scoped Classical
variable {I J Ω : Type} [Fintype I] [Fintype Ω] {r D n : ℕ} {x : J → Ω → ℝ} {g : Promise Ω}
variable (P : Pair x g r) (p : (I → Ω) → ℝ)

def blend (v : Ω) (u : ℂ) := ((1+u)*(P.plus v:ℂ)^2+(1-u)*(P.minus v:ℂ)^2)/2

def extension : Field (Cube I) I := fun _ z => ∑ y : I → Ω, (p y : ℂ) * ∏ i, blend P (y i) (z i)

def average (z : Cube I) := ∑ y : I → Ω, p y * ∏ i, P.selected (z i) (y i)

lemma form : Form (ordinary I).coord (Fintype.card I) 0 (extension P p) := by
  apply Form.sum
  intro y _
  have factor (i : I) : Form (ordinary I).coord 1 0 (fun _ z => blend P (y i) (z i)) := by
    let u := P.plus (y i)
    let v := P.minus (y i)
    convert ((Form.scalar (I:=I) (Deg.const ((u^2+v^2)/2))).mono (by decide : 0 ≤ 1) le_rfl).add
      ((Form.scalar (Deg.const ((u^2-v^2)/2))).slot i) using 1
    funext a z
    unfold blend u v
    push_cast
    ring
  have h (s : Finset I) : Form (ordinary I).coord s.card 0
      (fun _ z => (p y : ℂ) * ∏ i ∈ s, blend P (y i) (z i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [card_empty,prod_empty,mul_one]; exact .scalar (.const _)
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi]
      convert ih.mul (factor i) using 1
      funext a z
      rw [prod_insert hi]
      ring
  exact h univ

lemma endpoint (z : Cube I) : Form.line (extension P p) bit z 0 1 = (average P p z : ℂ) := by
  simp only [Form.line,extension,average,Pi.zero_apply,zero_add,mul_one,ofReal_sum,ofReal_mul,ofReal_prod]
  apply sum_congr rfl
  intro y _
  congr 1
  apply prod_congr rfl
  intro i _
  unfold bit
  cases z i <;> norm_num [sgn,blend,Pair.selected]

private lemma disk (hn : 0 < n) (u : ℂ) (hu : u ∈ Metric.ball (1:ℂ) (1/(4*n))) :
    (radius n)⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ radius n := by
  rw [Metric.mem_ball,dist_eq_norm] at hu
  have h := abs_le.mp ((abs_norm_sub_norm_le u 1).trans hu.le)
  rw [norm_one] at h
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l : (radius n)⁻¹ ≤ 1-1/(4*n) := by
    rw [inv_le_iff_one_le_mul₀ (by unfold radius; positivity)]
    unfold radius
    field_simp
    nlinarith
  have a : (1:ℝ)/(4*n) ≤ 1/(2*n) := by field_simp; linarith
  constructor
  · linarith
  · unfold radius; linarith

lemma growth (hp : Deg (input x) D p) (b : ∀ y, |p y| ≤ 1) (hn : 0 < n) (hr : 16384*n ≤ r)
    (z : Cube I) (t : ℂ) (ht : ‖t‖ ≤ 128) :
    ‖Form.line (extension P p) bit z 0 t‖ ≤ radius n ^ D := by
  let L : ℝ := 1/(4*n)
  have hl : 0 < L := by unfold L; positivity
  let c := fun i => t*sgn (z i)*Complex.I/(2*P.rate)
  have size (i : I) : ‖c i‖ ≤ L/2 := by
    have h : (16384:ℝ)*n ≤ r := by exact_mod_cast hr
    have np : (1:ℝ) ≤ n := by exact_mod_cast hn
    have rate := P.bound
    have pos : 0 < P.rate := by linarith
    unfold c L
    rw [norm_div,norm_mul,norm_I,mul_one,norm_mul,norm_real,Real.norm_eq_abs,abs_sgn,mul_one,
      norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos pos]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]
  have k := substitute (fun y => (p y:ℂ)) (fun i w y => P.law w (y i))
    (fun i y => P.changeAt (y i)) c size hl (fun i y => P.derivative (y i)) (by
      intro i y w v
      have ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by unfold radius; positivity) (disk hn w v).1)
      exact (P.regular (y i) w ne).differentiableWithinAt)
    (fun u h => annulus P p hp b (R:=radius n) (by unfold radius; simp) u (fun i => disk hn _ (h i)))
  simp only [c,P.affine _ _ _ (by omega)] at k
  simpa only [Form.line,extension,Pi.zero_apply,zero_add,bit,blend,mul_comm t] using k

lemma recover (hp : Deg (input x) D p) (b : ∀ y, |p y| ≤ 1) (hn : 0 < n) (hr : 16384*n ≤ r) :
    ∃ q, Deg (ordinary I).coord (D/n) q ∧ ∀ z, |average P p z - q z| ≤ 1/32 := by
  have h := form P p
  have j := h.truncate bit (m:=1) (fun i => Deg.var _) (D/n)
  obtain ⟨q,d,u⟩ := j.apply_real (m:=0) (fun _ _ => 0) (fun _ => Deg.const 0)
  refine ⟨q,by simpa using d,fun z => ?_⟩
  have s := h.line_poly bit z 0
  have k := Disk.tail (p:=Disk.series (Form.line (extension P p) bit z 0)) (D/n+1)
    (show (1:ℝ) ≤ 128 by norm_num) (by intro t ht; rw [s.eval]; exact growth P p hp b hn hr z t ht)
  have a := k.trans (small_tail hn D)
  rw [s.eval,endpoint] at a
  have val : Form.cut (extension P p) bit (D/n) z 0 = (q z:ℂ) := by
    change Form.cut (extension P p) bit (D/n) z (fun _ => 0) = (q z:ℂ)
    simpa only [ofReal_zero] using u z
  unfold Form.cut at val
  rw [val,← ofReal_sub,norm_real,Real.norm_eq_abs] at a
  exact a

end PartialComposition.Unbounded.LegalProduct
