module

public import ExteriorConeSourceDeviation

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Real Set Slab Laurent.Z SignedControl Restriction Contraction

/-- The remaining comparison is independent of the half-box coordinates and
of the Bernstein net. It takes place on the original Chebyshev interval. -/
def Matches (d : Bank) (s : Strip) (b : SweepTables) : Prop :=
  ∀ {n : ℕ} {K : ℝ}, s.Covers n K → ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → ∀ (a : Bank.Decodes d 80 319 u) {T x : ℝ},
    T ∈ Icc (0:ℝ) 1 → v+v⁻¹ = 2*((2*T-1:ℝ):ℂ) → x ∈ Icc (-2.25:ℝ) 3.25 →
    x ≠ axis n K T → ∀ {z}, Reads b u v (xCoord s (√K)) z → ∀ side,
    SourceError s side z (√K) (1/n) T x
      (Contraction.eval (degree s) T
        (Contraction.U (degree s) (L s n K) (√K) (1/n) (C16.H s n K) a.G a.M a.Q a.Y))
      (Contraction.eval (degree s) T (Column (degree s) (√K) (C16.C s n K) a.Q))
      (Contraction.eval (degree s) T
        (Auxiliary (degree s) (√K) (1/n) (C16.C s n K) (C16.B s n K) a.M a.Q a.Y))
      a.M (a.Q 1 0) (fun t => L s n K*a.G t)

variable {s : Strip} {side : Bool} {m : Matrix} {b : SweepTables} {d : Bank} {e : Errors}
    {dR dt dT dx : ℕ} {head : Net dR dt dT dx} {f : Fees} {n : ℕ} {K T x : ℝ}

lemma sweep_point (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ axis n K T) :
    Backward.Sweep.Point (√K) (1/n) T x (low s*(40/41)) := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  refine ⟨by cases s <;> norm_num [low], lower_D (coords hs).1
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hs.1⟩, ?_, hx, ?_⟩
  · rw [SignedOutputs.axis_eq hs]
    exact ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
      (le_abs_self _).trans (Hermite.domain_of_covers hs hT hx).center⟩
  · rwa [SignedOutputs.axis_eq hs]

lemma Matches.encloses {rm rn ry : Seed.Rows} (src : Matches d s b)
    (weights : Seed.Weights d rm rn ry) (valid : Valid b) (lim : SweepLimit s b)
    (r : Restricted s side b m head f) (bu : Budget s side f e) :
    Encloses d s side e head := by
  intro n K hs u hu he a T x hT hx _ hne p hp
  have hx' := middle_domain hx
  have H := sweep_point hs hT hx' hne
  have hr := (coords hs).1
  have hR : √K ∈ Icc (0:ℝ) (high s) := by
    refine ⟨sqrt_nonneg _, ?_⟩
    have hh := (abs_le.mp hr).2
    cases s <;> norm_num [high,xCoord] at hh ⊢ <;> linarith
  have ht : |82*(1/(n:ℝ))-1| ≤ 1 := by
    rw [hp.normalized.2.1]
    exact unit_bound _
  have hτ : 1/(n:ℝ) ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  obtain ⟨v,hv,hc⟩ := cheb_circle (show |2*T-1| ≤ 1 from unit_bound ⟨T,hT⟩)
  have hv' : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ) := by simpa [cheb] using (hc 1).symm
  obtain ⟨z,hz⟩ := valid.reads hu hv (xCoord s (√K))
  have env := weights.envelope a hu he ht H.ha hx' H.hne
  have g : OnChart s side m u v (√K) (1/n) T x p := ⟨hp,r.matrix,hu,hv,he,hv'⟩
  rw [a.groupedOutputs_eq_contraction]
  exact source_deviation r lim bu valid hz g H hr hR hT hτ env
    (src hs hu hv he a hT hv' hx' hne hz side)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
