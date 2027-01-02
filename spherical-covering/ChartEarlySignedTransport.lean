module

public import ChartEarlySignedPackPrice

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Transport
open ChartGaussian ChartGaussian.Direct.Rect ChartMiddle.Cost ChartConcentration ChartAssembly
open DirectRows Set
noncomputable section

variable {r u : ℝ} {s : Family.Sheet} {v : Pack}

def box (d : Direct.Inputs 41) (b : Band) (w : Strip) : Direct.Box 41 :=
  ⟨d,Routing.table Routing.cubic,Routing.table Routing.quartic,
    fun i => (symm (b.c w.y i)).real,fun i => (symm (b.q w.y i)).real,
    limit b w,(w.x:ℝ)^2/39,(w.y:ℝ)^2/39⟩

/-- A priced moment law can be reused with another concentration bound
provided the new radius proof covers every strip in the original mesh. -/
def Law (r u : ℝ) := ∃ d : Direct.Inputs 41,
  Moments.Certified (fun f => Moments.RegularChecks f d.data u) ∧
  (∀ ε ρ, (∀ j ≤ 24, Direct.ScalarNode d.grid 41 u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ d.grid.m j)) ∧
  Moments.Certified (fun f => Moments.RaisedChecks f d u) ∧
  ∀ b ∈ bands, ∀ w ∈ Family.mesh, b.valid = true → w.valid = true → (box d b w).Passes

theorem previous (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    (hu : capParameter 41 r ≤ u) (hu' : u < 41) (hs : Family.Regular u s)
    (hp : Family.panel s Family.mesh = true) : Law r u := by
  simp only [Family.panel,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine ⟨Raised.inputs u (Family.input s) s.zero s.den,hs.1,fun _ _ => Sharp.openNodes hK hu hu',
    Raised.ledger h hs.2 hp.1.2 (Family.input s),?_⟩
  intro b hb w hw hv hw'
  exact Family.passes s b w u hv hw' (List.all_eq_true.mp (List.all_eq_true.mp hp.2 w hw) b hb)

theorem shifted (h : Raised.Trunk19) (hv : v.Verified) (hK : (v.K:ℝ) ≤ capParameter 41 r)
    (hu : capParameter 41 r ≤ u) (hu' : u < 41) (hs : Family.Regular u s)
    (hp : v.priced s = true) : Law r u := by
  simp only [Pack.priced,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine ⟨v.inputs u (Family.input s) s.zero s.den,hs.1,
    fun _ _ => RaisedPanel.openNodes v.K v.lower hK hu hu',
    Pack.ledger h hv hs.2 hp.1 (Family.input s),?_⟩
  intro b hb w hw hb' hw'
  exact v.passes s b w u hb' hw' (List.all_eq_true.mp (List.all_eq_true.mp hp.2 w hw) b hb)

theorem row (a : Initial 41 r) (hlaw : Law r u) (hc : Family.Caps r u)
    (ρ χ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ^2 ≤ 39) (hχ₀ : 0 ≤ χ) (hχ : χ^2 = ρ^2/39)
    (hr : ∀ w ∈ Family.mesh, (w.x:ℝ) ≤ ρ → Radius a u ρ χ w.R) :
    ∃ R, Radius a u ρ χ R ∧ RowCheck 41 r u ρ χ R := by
  obtain ⟨d,hs,hn,hz,pass⟩ := hlaw
  obtain ⟨w,hm,hw,hx,hy⟩ := Strip.contains Family.cover (by simpa using hρ) hρ'
  refine ⟨w.R,hr w hm hx,?_⟩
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
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc',hcut⟩ := of_decide_eq_true hb
    rcases hcut with ht|⟨ht,ht'⟩
    · exact he.2.trans (Rat.cast_le.mpr ((w.check hw).1.2.2.2.trans ht))
    · replace ht' := Rat.cast_le (K := ℝ) |>.mpr ht'
      push_cast at ht'
      apply hc hχ₀ he.1 hf _ hl (by exact_mod_cast ht) (Rat.cast_nonneg.mpr hc') ht'
      simpa only [show ((41:ℕ):ℝ)-1 = 40 by norm_num] using hP
  have hε : ε ≤ limit b w := by rw [limit,Rat.cast_min]; exact le_min he.2 hcap
  obtain ⟨ht,hg⟩ := hn ε ρ
  refine ⟨box d b w,⟨pass b hb' w hm hb hw,hs,ht,hg,hz,hε,?_⟩,fits hb hl hd hf hy _ _⟩
  have h₀ : 0 ≤ (w.x:ℝ) := Rat.cast_nonneg.mpr (w.check hw).1.1
  rw [hχ]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hx 2) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hy 2) (by norm_num)⟩

end
end SphericalCovering.ChartEarly.Signed.Transport
