module

public import ChartEarlySignedBands

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.DirectRows
open ChartGaussian ChartMiddle.Cost
open Set
noncomputable section

variable {b : Band} {w : Strip} {u r ε ρ : ℝ}

def data := (Window.row.choice Window.sample).input 6 Window.row.δ

def box (u : ℝ) (b : Band) (w : Strip) : Direct.Box 41 :=
  ⟨Raised.inputs u data Sharp.zero Sharp.den,Routing.table Routing.cubic,Routing.table Routing.quartic,
    fun i => (symm (b.c w.y i)).real,fun i => (symm (b.q w.y i)).real,
    limit b w,(w.x:ℝ)^2/39,(w.y:ℝ)^2/39⟩

private lemma nonneg {k : ℕ} {t : Table k} {G : Terms → Box} {f : Envelope.Row k → ℚ}
    (h : Routing.total t G (fun i => symm (f i)) ≤ price t f) : 0 ≤ (price t f:ℝ) := by
  apply Rat.cast_nonneg.mpr
  apply le_trans _ h
  unfold Routing.total
  apply div_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

private lemma second (u : ℝ) (b : Band) (w : Strip) (x : ℚ) :
    (box u b w).second ((x:ℝ)^2/39) = lead x := by
  unfold lead
  push_cast
  rfl

set_option maxHeartbeats 800000 in
lemma passes_box (u : ℝ) (hb : b.valid = true) (hw : w.valid = true) (h : pass b w = true) :
    (box u b w).Passes := by
  obtain ⟨hx,hy,hr,_⟩ := (w.check hw).1
  have hcap := (of_decide_eq_true hb).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : 0 ≤ (limit b w:ℝ) := Rat.cast_nonneg.mpr (le_min hr hcap)
  obtain ⟨hc,hq⟩ := b.nonneg hb (hx.trans hy)
  have hc' := bound checked3 _ hc
  have hq' := bound checked4 _ hq
  have a := max_le (nonneg hc') ((Routing.cubic_bound _).trans (Rat.cast_le.mpr hc'))
  have d := max_le (nonneg hq') ((Routing.quartic_bound Sharp.zero Sharp.den _).trans (Rat.cast_le.mpr hq'))
  have hp := Rat.cast_lt (K := ℝ) |>.mpr (of_decide_eq_true h)
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_min,
    ← second u b w,← second u b w] at hp
  exact ⟨le_rfl,rfl,lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left a hR)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))) hp⟩

lemma scalar (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.057) (hb : b.valid = true) (hw : w.valid = true)
    (hp : pass b w = true) (hx : (w.x:ℝ) ≤ ρ) (hy : ρ ≤ w.y) (he : ε ≤ limit b w) :
    (box u b w).Scalar u r ε ρ (√(ρ^2/39)) := by
  have hu' : u ∈ Icc (2401/400:ℝ) 6.057 := ⟨hK.trans hu.1,hu.2⟩
  have hn := Sharp.openNodes (ρ := ρ) (ε := ε) hK hu.1 (by linarith only [hu.2])
  have hz : Moments.Certified (Raised.AtZero u Sharp.zero Sharp.den) := Sharp.zero_at hu'
  have h₀ : 0 ≤ (w.x:ℝ) := Rat.cast_nonneg.mpr ((w.check hw).1).1
  refine ⟨passes_box u hb hw hp,Window.ledger_checks Window.accepted hu' Window.sample,hn.1,hn.2,
    Raised.ledger h hz (by decide +kernel) data,he,?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hx 2) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (h₀.trans hx) hy 2) (by norm_num)⟩

end
end SphericalCovering.ChartEarly.Signed.DirectRows
