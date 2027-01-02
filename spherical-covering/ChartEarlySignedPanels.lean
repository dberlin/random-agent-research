module

public import ChartEarlySignedFamily

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open ChartGaussian ChartGaussian.Direct.Rect ChartAssembly ChartConcentration Set DirectRows
noncomputable section

variable {r u ε ρ : ℝ} {a : Initial 41 r}

def Regular (u : ℝ) (s : Sheet) : Prop :=
  Moments.Certified (fun f => Moments.RegularChecks f (input s) u) ∧
  Moments.Certified (Raised.AtZero u s.zero s.den)

def Caps (r u : ℝ) : Prop := ∀ {ε χ D P l cap ρ : ℝ}, 0 ≤ χ → 0 < ε → Feasible 41 D P ρ →
    P ≤ 2 * max (cut 41 χ ε (1-(u-1)/40)) (cut 41 χ ε (2*(1-Real.cos r^2)-(1-(u-1)/40))) ^ 2 →
    l ≤ D → 1 < l → 0 ≤ cap → (7/8)^2 ≤ (l-1)*cap^2 → ε ≤ cap

def Radii (a : Initial 41 r) (u ρ χ : ℝ) : Prop := ∀ x R : ℚ,
  Sharp.Adaptive.ok x R = true → (x:ℝ) ≤ ρ → Radius a u ρ χ R

def Charts (a : Initial 41 r) (u : ℝ) : Prop := ∀ ρ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 →
  Radii a u ρ (√(ρ^2/39)) → ∃ R, Radius a u ρ (√(ρ^2/39)) R ∧ RowCheck 41 r u ρ (√(ρ^2/39)) R

lemma opening (a : Initial 41 r) (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.057) : Charts a u := by
  intro ρ hρ hρ' hr
  obtain ⟨w,hm,hw,hx,hy⟩ := Strip.contains coverY (by simpa using hρ) hρ'
  have pr := List.all_eq_true.mp (List.all_eq_true.mp DirectRows.passes w hm)
  refine ⟨w.R,hr _ _ (w.check hw).2 hx,?_⟩
  rw [RowCheck,ite_eq_left (by decide)]
  exact Or.inr fun _ he => Direct.Fallback.Cells.of_graph (DirectRows.cells h hK hu hw pr hx hy he)

lemma extended (a : Initial 41 r) (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.307) (hc : Caps r u) {s : Sheet} (hs : Regular u s)
    {ws : List Strip} (hp : panel s ws = true) : Charts a u := by
  simp only [panel,Bool.and_eq_true,decide_eq_true_eq] at hp
  intro ρ hρ hρ' hr
  obtain ⟨w,hm,hw,hx,hy⟩ := Strip.contains hp.1.1 (by simpa using hρ) hρ'
  have pr := List.all_eq_true.mp (List.all_eq_true.mp hp.2 w hm)
  refine ⟨w.R,hr _ _ (w.check hw).2 hx,?_⟩
  rw [RowCheck,ite_eq_left (by decide)]
  right
  intro ε he
  apply Direct.Fallback.Cells.of_graph
  refine ⟨ε,le_rfl,?_⟩
  dsimp only
  intro j D P _ hf hP
  have hD : (↑(0:ℚ):ℝ) ≤ D := le_trans (by norm_num) hf.2.2.1
  have hD' : D ≤ 2 := by linarith only [hf.1,hf.2.1]
  obtain ⟨b,hb',hb,hl,hd⟩ := Band.contains coverD hD hD'
  have hcap : ε ≤ b.cap := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc',hz⟩ := of_decide_eq_true hb
    rcases hz with hz|⟨ht,ht'⟩
    · exact he.2.trans (Rat.cast_le.mpr ((w.check hw).1.2.2.2.trans hz))
    · replace ht' := Rat.cast_le (K := ℝ) |>.mpr ht'
      push_cast at ht'
      apply hc (χ := √(ρ^2/39)) (by positivity) he.1 hf _ hl
        (by exact_mod_cast ht) (Rat.cast_nonneg.mpr hc') ht'
      simpa only [show ((41:ℕ):ℝ)-1 = 40 by norm_num] using hP
  have hε : ε ≤ limit b w := by rw [limit,Rat.cast_min]; exact le_min he.2 hcap
  have hn := Sharp.openNodes (ρ := ρ) (ε := ε) hK hu.1 (by linarith only [hu.2])
  refine ⟨box s b w u,⟨passes s b w u hb hw (pr b hb'),hs.1,hn.1,hn.2,
    Raised.ledger h hs.2 hp.1.2 (input s),hε,?_⟩,fits hb hl hd hf hy _ _⟩
  have h₀ : 0 ≤ (w.x:ℝ) := Rat.cast_nonneg.mpr (w.check hw).1.1
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hx 2) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hy 2) (by norm_num)⟩

lemma assemble (a : Initial 41 r)
    (h : ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*a.gap),
      Charts a u ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 → Radii a u ρ χ) : Inputs 41 r := by
  refine ⟨a,?_⟩
  intro u hu _ ρ hρ hρ' χ _
  obtain ⟨hc,hr⟩ := h u (by simpa using hu)
  norm_num at hρ'
  dsimp only [χ]
  rw [show ((41:ℕ):ℝ)-2 = 39 by norm_num]
  exact hc ρ hρ hρ' (hr _ _ hρ hρ')

end
end SphericalCovering.ChartEarly.Signed.Family
