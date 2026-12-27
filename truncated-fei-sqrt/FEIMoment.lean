module

public import FEICube

/-! Derivative hypercontractivity, including vanishing marginals. -/

@[expose] public section
namespace FEI
noncomputable section
open Finset Real
open scoped BigOperators
variable {n : ℕ}

/-- Bonami–Beckner on the uniform Boolean cube, in squared Fourier form
with noise parameter `√δ` (Friedgut, reference [2] in the paper). -/
def BonamiBeckner : Prop := ∀ {n : ℕ} (g : Cube n → ℝ) (δ : ℝ), 0 < δ → δ < 1 →
  ∑ S : Finset (Fin n), δ ^ S.card * transform g S ^ 2 ≤
    (𝔼 x, |g x| ^ (1 + δ)) ^ (2 / (1 + δ))

theorem derivative_bound (bb : BonamiBeckner) (f : Cube n → Bool) (i : Fin n)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1) :
    ∑ S : Finset (Fin n) with i ∈ S, δ ^ (S.card - 1) * spectrum f S ≤
      marginal (spectrum f) i ^ (2 / (1 + δ)) := by
  let A := univ.filter fun S : Finset (Fin n) => i ∈ S
  let eraseI := fun S : Finset (Fin n) => S.erase i
  let w := fun S : Finset (Fin n) => δ ^ S.card * transform (derivative f i) S ^ 2
  have inj : Set.InjOn eraseI A := by
    intro S hS T hT h
    have he := congrArg (insert i) h
    simpa only [eraseI,insert_erase (mem_filter.mp hS).2,insert_erase (mem_filter.mp hT).2] using he
  have h := bb (derivative f i) δ hδ hd
  rw [derivative_pow f i (by positivity)] at h
  refine le_trans ?_ h
  calc
    _ = ∑ S ∈ A.image eraseI, w S := by
      rw [sum_image inj]
      refine sum_congr rfl fun S hS => ?_
      have hi := (mem_filter.mp hS).2
      simp only [w,eraseI,card_erase_of_mem hi,derivative_coeff f i hi,spectrum]
    _ ≤ ∑ S, w S := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ => by
      unfold w; positivity)

/-- The exponential tilt is well-defined also on zero-marginal coordinates;
then every summand is zero. -/
theorem tilted_bound (bb : BonamiBeckner) (f : Cube n → Bool) (i : Fin n)
    {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    let δ := (1-h)/(1+h)
    ∑ S : Finset (Fin n) with i ∈ S, spectrum f S *
      exp (h * info (marginal (spectrum f) i) + log δ * (S.card - 1 : ℝ)) ≤
        marginal (spectrum f) i := by
  let δ := (1-h)/(1+h)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hd : δ < 1 := (div_lt_one (by linarith : 0 < 1+h)).mpr (by linarith)
  let p := spectrum f
  let u := marginal p i
  have hu : 0 ≤ u := by
    unfold u marginal
    exact sum_nonneg fun S _ => by split; exact (law f).1 S; exact le_rfl
  have he : 2 / (1+δ) = 1+h := by unfold δ; field_simp; ring
  have hb := derivative_bound bb f i hδ hd
  rw [he] at hb
  have hmul : exp (h * info u) * u ^ (1+h) = u := by
    rcases hu.eq_or_lt with hz | hp
    · rw [← hz,zero_rpow (by linarith : 1+h ≠ 0),mul_zero]
    · rw [info,rpow_def_of_pos hp,← exp_add,show h * -log u + log u * (1+h) = log u by ring,
        exp_log hp]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb (exp_pos (h * info u)).le).trans hmul.le)
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs : 1 ≤ S.card := card_pos.mpr ⟨i,(mem_filter.mp hS).2⟩
  have hpow : exp (log δ * (S.card - 1 : ℝ)) = δ ^ (S.card - 1) := by
    rw [← rpow_natCast, rpow_def_of_pos hδ, Nat.cast_sub hs,Nat.cast_one]
  rw [exp_add,hpow]
  change p S * (exp (h * info u) * δ ^ (S.card - 1)) ≤ _
  exact le_of_eq (by ring)

end
end FEI

#print axioms FEI.law
#print axioms FEI.spectral_influence
#print axioms FEI.derivative_bound
#print axioms FEI.tilted_bound
