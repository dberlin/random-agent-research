module

public import Mathlib
public import PachGrouped

@[expose] public section

namespace PachSelection

open Filter Topology Polynomial

/-- On the ray `v = u * t`, division by `u` removes exactly the vanishing constant
term. Neither polynomial needs a sign or root condition. -/
theorem grouped_ray_slope {A : ℝ[X]} (B : ℝ[X]) (t : ℝ) (ha : A.coeff 0 = 0) :
    Tendsto (fun u : ℝ => (A.eval (u * t) + u * B.eval (u * t)) / u)
      (𝓝[>] 0) (𝓝 (B.coeff 0 + t * A.coeff 1)) := by
  have hA : A.divX * X = A := by simpa [ha] using divX_mul_X_add A
  have h : Continuous (fun u : ℝ => B.eval (u * t) + t * A.divX.eval (u * t)) :=
    (B.continuous.comp (continuous_id.mul continuous_const)).add
      (continuous_const.mul (A.divX.continuous.comp (continuous_id.mul continuous_const)))
  have hl := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul, ← coeff_zero_eq_eval_zero, coeff_divX, zero_add] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have he := congrArg (eval (u * t)) hA
  rw [eval_mul, eval_X] at he
  rw [← he, eq_div_iff (ne_of_gt (show 0 < u from hu))]
  ring

/-- The linear coefficient of a normalized product is its scale times the sum
of the slopes. In particular the empty product has zero linear coefficient. -/
theorem grouped_factor_coeff_one {ι : Type*} [Fintype ι] {A : ℝ[X]} {a : ℝ} {r : ι → ℝ}
    (hfac : ∀ v : ℝ, A.eval v = a * ∏ j, (1 + r j * v)) :
    A.coeff 1 = a * ∑ j, r j := by
  classical
  have hd : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun v : ℝ => 1 + r j * v) (r j) 0 := by
    intro j _
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (r j)).const_add 1
  have hp : HasDerivAt (fun v : ℝ => a * ∏ j, (1 + r j * v)) (a * ∑ j, r j) 0 := by
    simpa using (HasDerivAt.fun_finsetProd (f := fun j v => 1 + r j * v) hd).const_mul a
  rw [← funext hfac] at hp
  simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using (A.hasDerivAt 0).unique hp

/-- For positive constant term, control `A` factor by factor and compare `B/A`
with its value at zero. -/
theorem grouped_polynomial_envelope {ι : Type*} [Fintype ι] {A B : ℝ[X]} {r : ι → ℝ}
    (ha : 0 < A.coeff 0) (hb : 0 ≤ B.coeff 0) (hr : ∀ j, 0 ≤ r j)
    (hfac : ∀ v : ℝ, A.eval v = A.coeff 0 * ∏ j, (1 + r j * v))
    (hmono : AntitoneOn (fun v => B.eval v / A.eval v) (Set.Ici 0))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A.eval v + u * B.eval v ≤
      (A.coeff 0 + B.coeff 0 * u) * Real.exp (A.coeff 1 * v / A.coeff 0) := by
  have hf (j : ι) : 0 < 1 + r j * v := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hr j) hv)
  have hAv : 0 < A.eval v := by
    rw [hfac]
    exact mul_pos ha (Finset.prod_pos fun j _ => hf j)
  have hratio : B.eval v / A.eval v ≤ B.coeff 0 / A.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hv hv
  have hB : B.eval v ≤ B.coeff 0 * ∏ j, (1 + r j * v) := by
    have h := (div_le_div_iff₀ hAv ha).mp hratio
    rw [hfac, mul_left_comm, mul_comm (A.coeff 0)] at h
    exact (mul_le_mul_iff_left₀ ha).mp h
  calc
    _ ≤ A.eval v + u * (B.coeff 0 * ∏ j, (1 + r j * v)) := by gcongr
    _ = (A.coeff 0 + B.coeff 0 * u) * ∏ j, (1 + r j * v) := by rw [hfac]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (add_nonneg ha.le (mul_nonneg hb hu))
      rw [grouped_factor_coeff_one hfac, mul_assoc, mul_div_cancel_left₀ _ ha.ne',
        Finset.sum_mul, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun j _ => (hf j).le) fun j _ => by
        rw [add_comm]; exact Real.add_one_le_exp _

/-- Single-pair elimination from polynomial data alone. The factorization and
ratio condition are needed only when `A` has positive constant term. -/
theorem grouped_polynomial_elimination {A B : ℝ[X]} {t L : ℝ}
    (ha : 0 ≤ A.coeff 0) (hb : 0 ≤ B.coeff 0) (hc : 0 ≤ A.coeff 1)
    (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcap : ∀ u : ℝ, 0 < u → L * u ≤ A.eval (u * t) + u * B.eval (u * t))
    (hfac : 0 < A.coeff 0 → ∃ n : ℕ, ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
      ∀ v : ℝ, A.eval v = A.coeff 0 * ∏ j, (1 + r j * v))
    (hmono : 0 < A.coeff 0 → AntitoneOn (fun v => B.eval v / A.eval v) (Set.Ici 0)) :
    L ≤ (B.coeff 0 + A.coeff 1) * Real.exp t := by
  refine grouped_elimination (P := fun u v => A.eval v + u * B.eval v)
    ha hb hc ht ht₁ hcap ?_ (grouped_ray_slope B t)
  intro ha' u hu
  obtain ⟨n, r, hr, hf⟩ := hfac ha'
  exact grouped_polynomial_envelope ha' hb hr hf (hmono ha') hu.le (mul_pos hu ht).le

end PachSelection
