module

public import PlackettPath

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter Metric
open scoped Matrix.Norms.Operator Topology
variable {κ : Type} [Fintype κ]

def energy (x : κ → ℝ) : ℝ := x ⬝ᵥ x

lemma energy_eq (x : κ → ℝ) : energy x = ∑ i, x i ^ 2 := by simp only [energy,dotProduct,sq]

lemma energy_nonneg (x : κ → ℝ) : 0 ≤ energy x := by
  rw [energy_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_pos {x : κ → ℝ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rw [energy_eq]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma energy_cont : Continuous (energy (κ:=κ)) := by unfold energy dotProduct; fun_prop

lemma energy_smul (r : ℝ) (x : κ → ℝ) : energy (r • x) = r^2 * energy x := by
  simp only [energy,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,sq]

private lemma sphere_bound {f g : (κ → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, x ≠ 0 → 0 < g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ sphere 0 1, f x < C * g x := by
  have h (x : κ → ℝ) (hx : x ∈ sphere 0 1) : 0 < g x := by
    exact hp x (norm_pos_iff.mp (zero_lt_one.trans_eq (mem_sphere_zero_iff_norm.mp hx).symm))
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:κ → ℝ) 1).exists_bound_of_continuousOn
    (hf.continuousOn.div hg.continuousOn fun x hx => (h x hx).ne')
  refine ⟨|C|+1,by positivity,fun x hx => (div_lt_iff₀ (h x hx)).mp ?_⟩
  have b : ‖f x / g x‖ ≤ C := hC x hx
  rw [Real.norm_eq_abs] at b
  exact (le_abs_self _).trans_lt ((b.trans (le_abs_self _)).trans_lt (lt_add_one _))

private lemma extend {f g : (κ → ℝ) → ℝ} (h : ∀ x ∈ sphere 0 1, f x < g x)
    (z : f 0 ≤ g 0) (hf : ∀ (r : ℝ) x, f (r • x) = r^2 * f x)
    (hg : ∀ (r : ℝ) x, g (r • x) = r^2 * g x) (x : κ → ℝ) : f x ≤ g x := by
  by_cases hx : x = 0
  · rwa [hx]
  have he := (h (‖x‖⁻¹ • x) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx))).le
  rw [hf,hg] at he
  exact le_of_mul_le_mul_left he (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)))

lemma coercive {P : Matrix κ κ ℝ} (hp : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in 𝓝 P, ∀ x, c * energy x ≤ quad M x := by
  have pos (x : κ → ℝ) (hx : x ≠ 0) : 0 < quad P x := by
    simpa only [star_trivial,quad] using hp.dotProduct_mulVec_pos hx
  have hq : Continuous (quad P) := quad_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC,h⟩ := sphere_bound energy_cont hq pos
  have ev : ∀ᶠ M in 𝓝 P, ∀ x ∈ sphere 0 1, C⁻¹ * energy x < quad M x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    exact (continuous_const.mul (energy_cont.comp continuous_snd)).continuousAt.eventually_lt
      quad_cont.continuousAt ((inv_mul_lt_iff₀ hC).mpr (h y hy))
  refine ⟨C⁻¹,inv_pos.mpr hC,ev.mono fun M hm => extend hm ?_ ?_ (quad_smul M)⟩
  · simp [energy,quad]
  · intro r x
    rw [energy_smul,mul_left_comm]

lemma dominated (P : Matrix κ κ ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M in 𝓝 P, ∀ x, |quad M x| ≤ C * energy x := by
  have hq : Continuous (quad P) := quad_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC,h⟩ := sphere_bound hq.abs energy_cont (fun _ hx => energy_pos hx)
  have ev : ∀ᶠ M in 𝓝 P, ∀ x ∈ sphere 0 1, |quad M x| < C * energy x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    exact quad_cont.abs.continuousAt.eventually_lt
      (continuous_const.mul (energy_cont.comp continuous_snd)).continuousAt (h y hy)
  refine ⟨C,hC,ev.mono fun M hm => extend hm ?_ ?_ ?_⟩
  · simp [energy,quad]
  · intro r x
    rw [quad_smul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  · intro r x
    rw [energy_smul,mul_left_comm]

end PachSelection.Orthant.Flux
