module

public import PowerPartialSurvivor
public import PowerColourCount

/-! The linear payment at the manuscript thresholds, independently of
which nonlinear trim is used in the iterative completion proof. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R P : Type*} [Fintype I] [Field F] {X J Y : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (Y i)]
  {s h q : ℝ} {ρ : I → ℝ} {T : R → (∀ i, X i) → F}
  {a : ∀ i, Basis (J i) F (X i → F)} {w v : ∀ i, J i → ℝ}

theorem demand_cut {U : (∀ i, X i) → F} (hc : Covers a U w q)
    (cap : Fintype.card I*h + 1/2 ≤ q) : Covers a U (fun i j => cut h (w i j)) 1 := by
  refine ⟨fun _ _ => mul_nonneg (by norm_num) (le_max_right ..),fun e he => ?_⟩
  have hsum := sum_le_sum (s:=univ) (fun i _ => le_max_left (w i (e i)-h) 0)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hsum
  simp only [cut,← Finset.mul_sum]
  linarith only [hc.2 e he,cap,hsum]

/-- At full demand the doubled threshold spends exactly half the cover. -/
theorem full_linear_survivor [Nonempty I] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hc : ∀ r, Covers a (T r) w 1)
    (M : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (g : P → R)
    (low : ∀ i j, M i (a i j) ≠ 0 → v i j ≤ 1/(4*Fintype.card I : ℝ)) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s *
      ∑ i, ∑ j, ρ i*gap s (w i j) (v i j) := by
  let h := 1/(4*Fintype.card I : ℝ)
  have n : 0 < (Fintype.card I : ℝ) := by positivity
  have cap : Fintype.card I*(2*h) + 1/2 ≤ (1:ℝ) := by
    unfold h
    apply le_of_eq
    field_simp
    ring
  exact survivor_payment hs hs' hr hw hv (h:=h) (z:=fun i j => cut (2*h) (w i j))
    (fun _ _ => mul_nonneg (by norm_num) (le_max_right ..)) (fun r => demand_cut (hc r) cap)
    M g (fun i j => cut_le_trim hs (hw i j) (by unfold h; positivity)) low

/-- The sum of the projected pivot dimensions at exactly `1/(4d)`. -/
theorem linear_pivot_price [Nonempty I] {B : ℝ} (hs : 1 < s)
    (b : ∀ i, Basis (X i) F (X i → F)) (z : ∀ i, X i → ℝ)
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (nn : ∀ i j, 0 ≤ z i j)
    (marg : ∀ i, (∑ j, (z i j)^(s-1)) ≤ B) :
    let d := (Fintype.card I : ℝ)
    ((∑ i, finrank F ((levelSpan F (b i) (z i) (1/(4*d))).map (L i)) : ℕ) : ℝ) ≤
      d * (4*d)^(s-1) * B := by
  intro d
  have dp : 0 < d := by unfold d; positivity
  rw [Nat.cast_sum]
  refine (sum_le_sum fun i _ => high_dimension (b i) (z i) (L i) hs (nn i)
    (by positivity : 0 < 1/(4*d)) (marg i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,one_div,Real.inv_rpow (by positivity),div_inv_eq_mul]
  unfold d
  ring

/-- The optimized reciprocal threshold grows linearly, even at one active axis. -/
theorem Prescribed.linear_threshold {k : ℝ} (hk : 1 ≤ k) :
    let u := max 1 (Real.log (k+1))
    let h := 1/(8*k)
    h^(-(1+1/u)) ≤ 64*Real.exp 1*k := by
  intro u h
  have kp : 0 < k := by linarith
  have hu : 1 ≤ u := le_max_left _ _
  have up : 0 < u := by linarith
  have root : k^(1/u) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos kp,mul_one_div]
    refine Real.exp_le_exp.mpr ((div_le_iff₀ up).mpr ?_)
    rw [one_mul]
    exact (Real.log_le_log kp (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)
  have eight : (8:ℝ)^(1/u) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) ((div_le_one up).mpr hu)).trans_eq
      (Real.rpow_one _)
  rw [Real.rpow_neg (by unfold h; positivity),show h = (8*k)⁻¹ from one_div _,
    Real.inv_rpow (by positivity),inv_inv,Real.rpow_add (by positivity),Real.rpow_one,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) kp.le]
  calc
    _ ≤ 8*k*(8*Real.exp 1) := by gcongr
    _ = _ := by ring

#print axioms demand_cut
#print axioms full_linear_survivor
#print axioms linear_pivot_price
#print axioms Prescribed.linear_threshold
end SliceCore.TensorTransport.Power
