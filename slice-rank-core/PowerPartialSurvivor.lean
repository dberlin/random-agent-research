module

public import PowerContract

/-! Theorem 33: discard at most a quarter of the demand on the list
axis. Use the printed linear cutoffs, including the sharper quadratic one. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R P : Type*} [Fintype I] [Field F] {X J Y : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (Y i)]
  {s h : ℝ} {ρ : I → ℝ} {T : R → (∀ i, X i) → F}
  {a : ∀ i, Basis (J i) F (X i → F)} {w v : ∀ i, J i → ℝ}

/-- The manuscript uses a linear cutoff. Its cost is bounded by the
nonlinear payment of `trim`, not by assuming the two cutoffs coincide. -/
def cut (t x : ℝ) := 2 * max (x-t) 0

theorem cut_le_trim {x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    cut (2*h) x ≤ trim s h x := by
  by_cases small : x ≤ 2*h
  · simpa [cut, max_eq_right (sub_nonpos.mpr small)] using trim_nonneg s h hx
  have xp : 0 < x := by linarith
  have hr : 0 < 1-h/x := sub_pos.mpr ((div_lt_one xp).mpr (by linarith))
  have hr' : 1-h/x ≤ 1 := sub_le_self _ (by positivity)
  have hp : (1-h/x)^2 ≤ (1-h/x)^(2/s) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr' ((div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith))
  rw [cut, trim, max_eq_left (sub_nonneg.mpr (lt_of_not_ge small).le), max_eq_left hr.le]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hp hx)) (by norm_num)
  field_simp
  nlinarith [sq_nonneg h]

theorem cut_eq_trim_two {x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) : cut h x = trim 2 h x := by
  by_cases small : x ≤ h
  · rw [trim_of_le (by norm_num) hx small,cut,max_eq_right (sub_nonpos.mpr small),mul_zero]
  have xp : 0 < x := lt_of_le_of_lt hh (lt_of_not_ge small)
  have hr : 0 ≤ 1-h/x := sub_nonneg.mpr ((div_le_one xp).mpr (lt_of_not_ge small).le)
  rw [cut, trim, max_eq_left (sub_nonneg.mpr (lt_of_not_ge small).le), max_eq_left hr,
    div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one,mul_sub x 1,mul_one,mul_div_cancel₀ _ xp.ne']

theorem cut_cover {T : (∀ i, X i) → F} (hc : Covers a T w (3/4))
    (cap : Fintype.card I*h ≤ 1/4) : Covers a T (fun i j => cut h (w i j)) 1 := by
  refine ⟨fun _ _ => mul_nonneg (by norm_num) (le_max_right ..),fun e he => ?_⟩
  have hsum := sum_le_sum (s:=univ) (fun i _ => le_max_left (w i (e i)-h) 0)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hsum
  simp only [cut,← Finset.mul_sum]
  linarith only [hc.2 e he,cap,hsum]

theorem partial_survivor [Nonempty I] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hc : ∀ r, Covers a (T r) w (3/4))
    (M : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (g : P → R) (hh : 0 ≤ h)
    (cap : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (low : ∀ i j, M i (a i j) ≠ 0 → v i j ≤ h) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s *
      ∑ i, ∑ j, ρ i*gap s (w i j) (v i j) := by
  rcases cap with small | ⟨rfl,small⟩
  · have budget : (Fintype.card I : ℝ) * (2*h) ≤ 1/4 := by linarith
    exact survivor_payment hs hs' hr hw hv (z:=fun i j => cut (2*h) (w i j))
      (fun _ _ => mul_nonneg (by norm_num) (le_max_right ..)) (fun r => cut_cover (hc r) budget)
      M g (fun i j => cut_le_trim hs (hw i j) hh) low
  · exact survivor_payment hs hs' hr hw hv (z:=fun i j => cut h (w i j))
      (fun _ _ => mul_nonneg (by norm_num) (le_max_right ..)) (fun r => cut_cover (hc r) small)
      M g (fun i j => (cut_eq_trim_two (hw i j) hh).le) low

#print axioms survivor_payment
#print axioms cut_le_trim
#print axioms cut_eq_trim_two
#print axioms cut_cover
#print axioms partial_survivor
end SliceCore.TensorTransport.Power
