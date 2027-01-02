module

public import AngularRootPolynomial
public import AngularRootTicks

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Ticks
open AngularBands.Polynomial Exterior.Slope Exterior.C16.Arithmetic Finset
open Exterior.C16 (Jet)

/- Charge the signed polynomial before taking absolute values. The remaining
coefficient error has only one budget, common to all three numerators. -/
def center (p : List ℤ) (t : ℝ) := power t p / (den : ℝ)

def passes (p : List ℤ) : Bool :=
  check p den 2 (10^18) && check (diff p) den 2320 (10^18) &&
    check (diff (diff p)) den 2691200 (10^18)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem charges : passes price ∧ passes partialX ∧ passes balance := by decide +kernel

private lemma value {p : List ℤ} {a : ℤ} (h : check p den a (10^18))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : |center p t| ≤ (a:ℝ)/10^18 := by
  have hden : (0:ℝ) < den := by norm_num [den]
  rw [center,abs_div,abs_of_pos hden,div_le_iff₀ hden]
  simpa only [Int.cast_pow,Int.cast_ofNat] using power_bound h (by decide) ht

private lemma center_deriv (p : List ℤ) : deriv (center p) = center (diff p) :=
  funext fun t => ((power_deriv p t).div_const (den:ℝ)).deriv

private lemma signed {p : List ℤ} (h : passes p) : Jet (center p) (2/10^18) 1160 := by
  simp only [passes,Bool.and_eq_true] at h
  have hd (q : List ℤ) (t : ℝ) : DifferentiableAt ℝ (center q) t :=
    ((power_deriv q t).div_const (den:ℝ)).differentiableAt
  refine ⟨by norm_num,by norm_num,⟨⟨?_,fun t _ => hd p t,?_⟩,
    fun _ _ => Filter.Eventually.of_forall (hd p),?_,?_⟩⟩
  · intro t ht; exact (value h.1.1 ht).trans (by norm_num)
  · intro t ht; rw [center_deriv]; exact (value h.1.2 ht).trans (by norm_num)
  · rw [center_deriv]; exact fun t _ => hd _ t
  · intro t ht; rw [center_deriv,center_deriv]; exact (value h.2 ht).trans (by norm_num)

def Matches (f : ℝ → ℝ) (p : List ℤ) : Prop :=
  ∃ e : ℕ → ℝ, (∑ i ∈ range 1161, |e i|) ≤ 1/10^18 ∧
    ∀ t, f t = center p t + ∑ i ∈ range 1161, e i * t^i

lemma Matches.bound {f : ℝ → ℝ} {p : List ℤ} (h : Matches f p) (hp : passes p) :
    Jet f (3/10^18) 1160 := by
  obtain ⟨e,he,hf⟩ := h
  have err (i : ℕ) (hi : i ∈ range 1161) : Jet (fun t => e i * t^i) |e i| 1160 := by
    have hk : (i:ℝ) ≤ 1160 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    exact ((Jet.power i).scale (e i)).mono (by rw [mul_one]) hk
  rw [funext hf]
  exact ((signed hp).add (Jet.sum (by norm_num) err)).mono (by linarith only [he]) le_rfl

private lemma widen {f : ℝ → ℝ} {a b c : ℝ} (h : Jet f (3/10^18) 1160)
    (ha : 3/10^18 ≤ a) (hb : 3/10^18*1160 ≤ b) (hc : 3/10^18*1160^2 ≤ c) : Two f a b c :=
  ⟨⟨fun t ht => (h.two.val t ht).trans ha,h.two.diff,fun t ht => (h.two.slope t ht).trans hb⟩,
    h.two.near,h.two.diff₂,fun t ht => (h.two.slope₂ t ht).trans hc⟩

theorem inputs_of_rows
    (h₁ : Matches (N1 46 6.5 proposal.L 30 proposal.H) price)
    (h₂ : Matches (N2 46 6.5 proposal.L 30 proposal.H proposal.C) partialX)
    (h₃ : Matches (N3 46 6.5 30 proposal.C proposal.B) balance)
    (hc : proposal.Cones .initial 46 6.5 0.75) : AngularInputs 46 6.5 .initial := by
  refine inputs_of_polynomials (widen (h₁.bound charges.1) ?_ ?_ ?_)
    (widen (c := 1) (h₂.bound charges.2.1) ?_ ?_ ?_).toOne
    (widen (c := 1) (h₃.bound charges.2.2) ?_ ?_ ?_).toOne hc <;> norm_num

end SphericalCovering.AngularLoss.AngularRoot.Cell.Ticks
end
