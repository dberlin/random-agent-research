module

public import QueryRows

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset ProductLaw
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Fourier data sufficient for the transfer. The shifted support condition
    concerns only the nonzero differences, not the whole Boolean cube. -/
structure Spectrum (ρ : J → Cube I → ℝ) (m : J → Finset I → ℝ)
    (S : J → Finset I → Prop) (δ : ℝ) : Prop where
  nonneg : ∀ j x, 0 ≤ ρ j x
  mass : ∀ j, ∑ x, ρ j x = 1
  ortho : ∀ j, Orthogonal (ρ j) (S j)
  start : ∀ j, m j ∅ = 1
  bounded : ∀ j s, |m j s| ≤ 1
  active : ∀ j s, m j s ≠ 0 → S j s
  neighbor : ∀ i j s, m j s - m j (twist i s) ≠ 0 → S j (twist i s)
  roughness : ∀ i s, (Fintype.card J:ℝ)⁻¹ * (∑ j, (m j s - m j (twist i s))^2) ≤ δ

variable {ρ : J → Cube I → ℝ} {m : J → Finset I → ℝ} {S : J → Finset I → Prop}
  {δ : ℝ} (h : Spectrum ρ m S δ)

include h in
lemma bounded_rms [Nonempty J] (s : Finset I) :
    (Fintype.card J:ℝ)⁻¹ * (∑ j, (m j s)^2) ≤ 1 := by
  have pos : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ pos,mul_one]
  have b (j) : (m j s)^2 ≤ 1 := by nlinarith [abs_le.mp (h.bounded j s)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=univ) (fun j _ => b j)

/-- Construct the real-space signed kernel used by the machine proof. -/
def Spectrum.transfer [Nonempty J] (spectrum : Spectrum ρ m S δ) :
    Transfer I (J × Cube I) fair δ where
  word := Prod.snd
  row := joined ρ
  nonneg := fun p => mul_nonneg (by positivity) (spectrum.nonneg _ _)
  kernel := table m
  constant := fun p => preserves_one (spectrum.start p.1) p.2
  contract f := by
    change sq (joined ρ) (fun p => mix (kernel (m p.1)) f p.2) ≤ _
    simp only [action]
    simpa only [Equiv.refl_apply,one_mul] using averaged spectrum.mass spectrum.ortho
      (Equiv.refl _) m spectrum.active (bounded_rms spectrum) f
  shift i f := by
    change sq (joined ρ) (fun p => bit i p.2 * mix (kernel (m p.1)) f p.2 -
      mix (kernel (m p.1)) (fun x => bit i x * f x) p.2) ≤ _
    simp only [difference]
    exact averaged spectrum.mass spectrum.ortho (twist i)
      (fun j s => m j s - m j (twist i s)) (spectrum.neighbor i) (spectrum.roughness i) f

end PartialComposition.Quantum.Comparison
