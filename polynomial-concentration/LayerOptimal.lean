module

public import LayerSharpRadius
public import LayerRetained
public import LayerMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge Filter

/-- The uniform inequality with two candidate witness exponents, even just
    for real-valued polynomials and zero target. -/
def Uniform (d j : ℕ) (C α β : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (P W : Cube I → ℝ) (h : ℝ) (k : ℕ),
    Poly univ d P → Poly univ k W → W ≠ 0 → 0 ≤ h → 0 < tail P j d →
    prob P h W ≤ C * (((k:ℝ)+1)^α * (b P j / tail P j d) +
      ((k:ℝ)+1)^β * (h / tail P j d)^(1/(d:ℝ)))

variable {d j : ℕ} {C α β : ℝ}

private theorem force {p q : ℕ} {B : ℝ} (m₀ : ℕ)
    (h : ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ x : ℝ, 0 ≤ x ∧
      1 ≤ C * (5*(m:ℝ))^α * x ∧ (m:ℝ)^p * x^q ≤ B) (hc : 0 ≤ C) : (p:ℝ) ≤ α*q := by
  by_contra! hn
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^((p:ℝ)-α*q)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hn)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hp,hl⟩ := ((eventually_ge_atTop m₀).and ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (eventually_gt_atTop ((C*5^α)^q * B))))).exists
  obtain ⟨x,hx,hu,hb⟩ := h m hm hp
  have hm' : (0:ℝ) < m := by positivity
  have h₁ : 1 ≤ (C * 5^α)^q * ((m:ℝ)^α)^q * x^q := by
    rw [Real.mul_rpow (by norm_num) hm'.le,← mul_assoc] at hu
    simpa only [mul_pow] using one_le_pow₀ (n := q) hu
  apply hl.not_ge
  change (m:ℝ)^((p:ℝ)-α*q) ≤ _
  rw [Real.rpow_sub hm',Real.rpow_natCast,Real.rpow_mul_natCast hm'.le]
  apply (div_le_iff₀ (by positivity : 0 < ((m:ℝ)^α)^q)).mpr
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m:ℝ)^p by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (C*5^α)^q*((m:ℝ)^α)^q by positivity)]

private theorem scale_out {R y : ℝ} {p : ℕ} (hR : 0 < R) (m : ℕ) {B : ℝ}
    (hy : (m:ℝ)^p * y^2 ≤ B * R^2) : (m:ℝ)^p * (y/R)^2 ≤ B := by
  rw [div_pow,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr hy

theorem force_atom (hd : 0 < d) (hj : j ≤ d) (hc : 0 < C) (h : Uniform d j C α β) :
    ((d:ℝ)-j+1)/2 ≤ α := by
  suffices ((d-j+1:ℕ):ℝ) ≤ α*(↑(2:ℕ):ℝ) by
    rw [Nat.cast_add,Nat.cast_sub hj,Nat.cast_one,Nat.cast_ofNat] at this; linarith
  refine force (B := atomCost d j) (2*d) ?_ hc.le
  intro m hm hp
  have : NeZero m := ⟨hp.ne'⟩
  obtain ⟨P,W,hP,hW,hW',hr,he,hb⟩ := sharp_atom hd hj hm
  refine ⟨_,div_nonneg (Real.sqrt_nonneg _) hr.le,?_,scale_out hr m hb⟩
  have hu := h _ P W 0 (5*m-1) hP (hW.mono (by omega)) hW' le_rfl hr
  have hcast : (↑(5*m-1:ℕ):ℝ)+1 = 5*m := by exact_mod_cast (show 5*m-1+1=5*m by omega)
  rw [he,zero_div,Real.zero_rpow (by positivity : (1/(d:ℝ)) ≠ 0),mul_zero,add_zero,
    ← mul_assoc,hcast] at hu
  exact hu

theorem force_radius (hd : 0 < d) (hj : j ≤ d) (hc : 0 < C) (h : Uniform d j C α β) :
    1-(j:ℝ)/(2*d) ≤ β := by
  suffices ((2*d-j:ℕ):ℝ) ≤ β*((2*d:ℕ):ℝ) by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat] at this
    rw [sub_le_comm,le_div_iff₀ (by positivity)]; linarith
  refine force (B := radiusCost d j) 1 ?_ (by positivity : 0 ≤ 4*C)
  intro m _ hm
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*C*(5*(m:ℝ))^α)^2*d + 8*m + 2*d)
  have hn' : 8*m ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp; push_cast
    linarith [show 0 ≤ (4*C*(5*(m:ℝ))^α)^2*d by positivity, Nat.cast_nonneg (α := ℝ) d]
  have hn'' : 2*d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp; push_cast
    linarith [show 0 ≤ (4*C*(5*(m:ℝ))^α)^2*d by positivity, Nat.cast_nonneg (α := ℝ) m]
  have hn₀ : 0 < n := by omega
  have : NeZero n := ⟨hn₀.ne'⟩
  obtain ⟨P,W,r,hP,hW,hW',hr,hR,he,hb,hrate⟩ := sharp_radius hj hm hn' hn''
  have hu := h _ P W r (5*m-1) hP (hW.mono (by omega)) hW' hr.le hR
  have hcast : (↑(5*m-1:ℕ):ℝ)+1 = 5*m := by exact_mod_cast (show 5*m-1+1=5*m by omega)
  rw [hcast] at hu
  have ht : 4*C*(5*(m:ℝ))^α * (b P j / tail P j d) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hR]
    apply le_of_sq_le_sq _ hR.le
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
    have h₁ : (4*C*(5*(m:ℝ))^α)^2*d ≤ n := by
      linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) m]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (4*C*(5*(m:ℝ))^α)),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (tail P j d))]
  refine ⟨(r / tail P j d)^(1/(d:ℝ)),by positivity,by linarith only [he,hu,ht],?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_mul,Nat.cast_ofNat,
    show 1/(d:ℝ)*(2*d)=2 by field_simp,Real.rpow_two]
  exact scale_out hR m hrate

theorem optimal (hd : 0 < d) (hj : j ≤ d) (hc : 0 < C) (h : Uniform d j C α β) :
    ((d:ℝ)-j+1)/2 ≤ α ∧ 1-(j:ℝ)/(2*d) ≤ β :=
  ⟨force_atom hd hj hc h,force_radius hd hj hc h⟩

end Layer
#check Layer.upper_layers
#check Layer.centered_normalization
#check Layer.translated_normalization
#check Layer.sharp_radius
#check Layer.sharp_atom
#check Layer.optimal
#print axioms Layer.recurrence
#print axioms Layer.upper_layers
#print axioms Layer.centered_normalization
#print axioms Layer.translated_normalization
#print axioms RadiusCascade.C_bound
#print axioms Layer.retained
#print axioms Layer.retained_weighted
#print axioms Layer.constant
#print axioms Layer.load_second
#print axioms Layer.noise_weighted
#print axioms Layer.tensor_moment
#print axioms Layer.sharp_atom
#print axioms Layer.sharp_radius
#print axioms Layer.optimal
