import FirstPrice

/-! Corollary 1, including the preliminary dimension estimate and the
stronger one-log-log conclusion. The common factor does not depend on
which branch of the hypothesis holds. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

/-- A common constant for the two regimes of Corollary 1. -/
def firstFactor (α δ H : ℝ) :=
  let Q := codimFactor α δ H
  let P := 5700 * Q^2
  max (firstCountFactor α δ H) (max (1+4*Q) (4*P*(3+logb 2 P)))

/-- **Corollary 1**, from the actual table in both regimes. -/
theorem first_communication {n s : ℕ} {α δ H : ℝ} (f : Cube n → ℝ)
    (bit : ∀ z, f z = 1 ∨ f z = -1) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hn : 1 ≤ n) (ha : 0 < α) (large : α*n ≤ logb 2 (sp f)) (hh : 1 ≤ H)
    (regime : logb 2 (2*s) ≤ H*logb 2 (2+n) ∨
      ∃ c : ℕ, (∀ i, dim (perp (D i)) ≤ c) ∧ 1+(c:ℝ) ≤ H*logb 2 (2+n)) :
    let u := logb 2 (2+n)
    let v := logb 2 (2+(tbl f X Y).rank)
    let K := firstFactor α δ H
    (n:ℝ) ≤ K*u^2*(u+v) ∧ LogCommunication (tbl f X Y) n K := by
  intro u v K
  have hr := (spectral_entropy_rank f (sign_ne_zero bit) X Y hδ h1 floor).1
  have hu : 1 ≤ u := log_two_plus (by positivity)
  have hv : 1 ≤ v := log_two_plus (by positivity)
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  rcases regime with count|⟨c,cap,hc⟩
  · obtain ⟨dim0,comm⟩ := first_price f bit X Y D a hs pieces hδ h1 floor hn ha large hh count
    have le : firstCountFactor α δ H ≤ K := le_max_left _ _
    exact ⟨dim0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
      (sq_nonneg u)) (by positivity : 0 ≤ u+v)),comm.mono hr le⟩
  · let Q := codimFactor α δ H
    let q := logb 2 (2*(n:ℝ))
    obtain ⟨q1,base⟩ := codim_price f (sign_ne_zero bit) X Y D a pieces cap hδ h1 floor hn ha large hc
    have hp : 1 ≤ Q := q1
    have qpos : 0 ≤ q := logb_nonneg (by norm_num) (by
      have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      linarith)
    have qle : q ≤ 2*u := by
      have npos : (0:ℝ) < n := Nat.cast_pos.mpr hn
      unfold q
      rw [logb_mul (by norm_num) npos.ne',logb_self_eq_one (by norm_num)]
      have cmp : logb 2 n ≤ u := logb_le_logb_of_le (by norm_num) npos (by linarith)
      linarith
    have le : 1+4*Q ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have one : 1 ≤ u^2*(u+v) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (by linarith)
    have est : Q*q*(q+v) ≤ Q*(2*u^2)*(2*(u+v)) := by
      have qp : 0 ≤ Q := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) qp) (by linarith)
        (by positivity) (by positivity)
    refine ⟨base.trans ?_,(codimension_communication f bit X Y D a pieces hδ h1 floor hn ha
      large cap hc).mono hr ((le_max_right _ _).trans (le_max_right _ _))⟩
    change 1 + Q*q*(q+v) ≤ K*u^2*(u+v)
    linarith only [est,one,mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ u^2*(u+v))]

end
end AffineCoverRank.Flats
