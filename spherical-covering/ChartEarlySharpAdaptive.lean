module

public import ChartEarlySharpCells

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp.Adaptive
open Set ChartConcentration ChartMesh Concentration

/-- Proposal only: round the positive root at the left endpoint down
with a mesh of `10⁻⁷`. The tests below verify both the value and slope. -/
def start (x : ℚ) : ℚ :=
  let q := (5946/10000)^2+2-1415/1000*(1249/10000)+119/100*x^2-2657/10000*x-x^2/41
  (Nat.sqrt (q.num.toNat*10^14/q.den):ℚ)/10^7-5946/10000

def valid (x s R : ℚ) : Prop :=
  0 < s ∧ 0 ≤ R ∧
  s^2+11892/10000*s ≤ 2-1415/1000*(1249/10000)+119/100*x^2-2657/10000*x-x^2/41 ∧
  (2*s+11892/10000)/10 ≤ 2*(119/100-1/41)*x-2657/10000 ∧
  10215/10000*s+66/1000*x ≤ R*s^2 ∧ 66/1000 ≤ (2*R*s-10215/10000)/10

instance (x s R : ℚ) : Decidable (valid x s R) := by unfold valid; infer_instance

/-- Each accepted radius holds on the entire remaining tail, not just
on the short interval which uses it. -/
def ok (x R : ℚ) : Bool := decide (R = 59/50) || decide (valid x (start x) R)

noncomputable section
variable {ρ r : ℝ} {x s R : ℚ}

private lemma sloping (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (hx : (x:ℝ) ≤ ρ) (hv : valid x s R) :
    Row costs 41 ρ ρ 1.415 ((s:ℝ)+(ρ-x)/10) R := by
  obtain ⟨hp,hR,hb,hd,hc,he⟩ := hv
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr hb
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr hd
  have h₃ := Rat.cast_le (K := ℝ) |>.mpr hc
  have h₄ := Rat.cast_le (K := ℝ) |>.mpr he
  push_cast at h₁ h₂ h₃ h₄
  have hs := Rat.cast_pos (K := ℝ) |>.mpr hp
  have hR' := Rat.cast_nonneg (K := ℝ) |>.mpr hR
  have hy := sub_nonneg.mpr hx
  obtain ⟨a,b,c,_⟩ := sharpRow hr hr'
  refine ⟨a,b,c,by positivity,?_,?_⟩
  · norm_num [costs]
    refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 41)) le_rfl)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hy,sq_nonneg (ρ-x)]
  · norm_num [costs]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₄ hy,mul_nonneg hR' (sq_nonneg (ρ-x))]

lemma row (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (h : ok x R = true) (hx : (x:ℝ) ≤ ρ) :
    ∃ σ, Row costs 41 ρ ρ 1.415 σ R := by
  simp only [ok,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl|h
  · rw [show ((59/50:ℚ):ℝ) = 1.18 by norm_num]
    exact ⟨_,sharpRow hr hr'⟩
  exact ⟨_,sloping hr hr' hx h⟩

/-- One concentration witness works for every accepted lower endpoint
and for the baseline row in the same signed grid. -/
theorem first (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial 41 r, h.t = 617/2000 ∧ h.gap ≤ 0.00125 ∧
      ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
        u ≤ 6.057 ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 →
          ChartAssembly.Radius h u ρ χ 1.18 ∧ ∀ x R : ℚ, ok x R = true → (x:ℝ) ≤ ρ →
            ChartAssembly.Radius h u ρ χ R := by
  obtain ⟨base,ht,_,_⟩ := ExitMesh.first (by decide : 41 ≤ 41) (by decide) hK
  have ht' : base.t = edge.t := ht.trans (by norm_num [site,edge,Cell.t])
  obtain ⟨z,hz,_,he,hf,hg⟩ := tighten hK base ht'
  refine ⟨z,hz.trans (by norm_num [edge,Cell.t]),hg,?_⟩
  intro u hu
  have hb : u ∈ Icc (6:ℝ) 6.057 := ⟨by linarith only [hK.1,hu.1],by linarith only [hK.2,hu.2,hg]⟩
  refine ⟨hb.2,?_⟩
  intro ρ χ hr hr'
  refine ⟨.initial (step hK hz he hf hb (sharpRow hr hr')),?_⟩
  intro x R h hx
  obtain ⟨σ,hs⟩ := row hr hr' h hx
  exact .initial (step hK hz he hf hb hs)

end
end SphericalCovering.ChartEarly.Sharp.Adaptive
