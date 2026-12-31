module

public import PachFrameMix

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Filter Topology Orthant
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def quad (A : ArrayOn ι) (x : ι → ℝ) := ∑ i, ∑ j, x i * A i j * x j

def line (A B : ArrayOn ι) (s : ℝ) : ArrayOn ι := fun i j => A i j + s*B i j

lemma quad_continuous (A : ArrayOn ι) : Continuous (quad A) := by unfold quad; fun_prop

lemma quad_smul (A : ArrayOn ι) (r : ℝ) (x : ι → ℝ) : quad A (r • x) = r^2 * quad A x := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma quad_line (A B : ArrayOn ι) (s : ℝ) (x : ι → ℝ) :
    quad (line A B s) x = quad A x + s*quad B x := by
  simp only [quad,line,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma quad_gram (u : ι → κ → ℝ) (x : ι → ℝ) :
    quad (gram u) x = (∑ i, x i • u i) ⬝ᵥ (∑ i, x i • u i) := by
  simp only [quad,gram,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm (u j) (u i)]
  ring

lemma quad_gram_nonneg (u : ι → κ → ℝ) (x : ι → ℝ) : 0 ≤ quad (gram u) x := by
  rw [quad_gram]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma quad_gram_zero (u : ι → κ → ℝ) (x : ι → ℝ) :
    quad (gram u) x = 0 ↔ ∑ i, x i • u i = 0 := by rw [quad_gram,dotProduct_self_eq_zero]

lemma quad_pos_of_sphere (A : ArrayOn ι)
    (hp : ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, 0 < quad A x) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < quad A x := by
  have h := hp (‖x‖⁻¹ • x) (by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
  rw [quad_smul] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- Strictly positive first variation on the kernel suffices for a
one-sided perturbation of any semidefinite Gram. -/
theorem positive_line {u : ι → κ → ℝ} {B : ArrayOn ι} (hs : ∀ i j, B i j = B j i)
    (hk : ∀ x : ι → ℝ, x ≠ 0 → (∑ i, x i • u i) = 0 → 0 < quad B x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Positive univ (line (gram u) B s) := by
  let P (s : ℝ) (x : ι → ℝ) := 0 < quad (line (gram u) B s) x ∨ 0 < quad B x
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, P s x := by
    apply (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hx' : x ≠ 0 := by intro he; simp [he] at hx
    rcases (quad_gram_nonneg u x).eq_or_lt with he|hp
    · have hq := hk x hx' ((quad_gram_zero u x).mp he.symm)
      have hc := (quad_continuous B).comp (continuous_snd (X := ℝ))
      filter_upwards [hc.continuousAt (x := (0,x)) |>.eventually (Ioi_mem_nhds hq)] with z hz
      exact Or.inr hz
    · have hc : Continuous (fun z : ℝ × (ι → ℝ) => quad (line (gram u) B z.1) z.2) := by
        unfold quad line; fun_prop
      have he : 0 < quad (line (gram u) B 0) x := by simpa only [quad_line,zero_mul,add_zero] using hp
      filter_upwards [hc.continuousAt (x := (0,x)) |>.eventually (Ioi_mem_nhds he)] with z hz
      exact Or.inl hz
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with s hs' hpos
  refine ⟨fun i _ j _ => by rw [line,line,hs,gram_symmetric],?_⟩
  rintro x ⟨i,_,hi⟩
  apply quad_pos_of_sphere _ _ x (by intro he; exact hi (congrFun he i))
  intro y hy
  rcases hpos y hy with h'|h'
  · exact h'
  rw [quad_line]
  exact add_pos_of_nonneg_of_pos (quad_gram_nonneg u y) (mul_pos hs' h')

end PachSelection.Spherical
