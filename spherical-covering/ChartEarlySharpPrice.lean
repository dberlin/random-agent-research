module

public import ChartEarlyConcentrationPrice

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp
open Real Set ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall Concentration Concentration.End Concentration.Jet

/-! Cancel the variation in the regular price against the concentration
term in `1/K` before taking suprema. The numerator and denominator have
identical homogeneous parts in the Schläfli derivative. -/

def left : ℚ := 2001/16000

def shift := (left-center 365 19)/radius 365 (center 365 19)

def firstAnchor : Starts := move 365 74 (center 365 19)
  (Jet.run 365 74 18 (load Odd.q18 Odd.n18) 1) shift

lemma first_chain : Chain 45 (panel 365 74 left firstAnchor) := by
  have hn : Root 365 := ⟨by decide,by decide⟩
  have ha : Active 365 45 := ⟨by decide,by decide⟩
  have prev := run_chain (k := 1) hn ha Odd.stage18 (by decide)
  exact advance hn ha prev (by decide +kernel) (by decide +kernel) (z := shift)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ _ => ⟨le_rfl,le_rfl⟩)

def lower (d : JetBall) (lo : ℕ) := decide (lo*(scale:ℤ) ≤ (d.mid-d.err)*10^35)
def upper (d : JetBall) (hi : ℕ) := decide ((d.mid+d.err)*10^35 ≤ hi*(scale:ℤ))

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

lemma values :
    (upper (firstAnchor false 41) 1644363100 && lower (firstAnchor true 41) 2884662100000 &&
     lower (oddEndpoint 41 false 39) 61740790000 && upper (oddEndpoint 41 true 39) 89041310000000 &&
     lower (oddEndpoint 41 false 41) 1637041390 && upper (oddEndpoint 41 true 41) 2874053370000) = true := by
  decide +kernel

lemma lower_at {x : ℝ} {d : JetBall} {v : ℕ} (h : d.Has x) (hv : lower d v = true) :
    (v:ℝ) ≤ x*10^35 := by
  have a := (has_iff.mp h).1
  change ((↑d.mid:ℝ)-d.err)/scale ≤ _ at a
  rw [div_le_iff₀ pos] at a
  have b := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hv)
  push_cast at b
  apply le_of_mul_le_mul_right _ pos; linarith only [a,b]

lemma upper_at {x : ℝ} {d : JetBall} {v : ℕ} (h : d.Has x) (hv : upper d v = true) :
    x*10^35 ≤ (v:ℝ) := by
  have a := (has_iff.mp h).2
  change _ ≤ ((↑d.mid:ℝ)+d.err)/scale at a
  rw [le_div_iff₀ pos] at a
  have b := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hv)
  push_cast at b
  apply le_of_mul_le_mul_right _ pos; linarith only [a,b]

noncomputable section

def interval := Icc (left:ℝ) (End.target 41:ℝ)

def price (n : ℕ) (a : ℝ) := X n true a / X n false a

variable {n : ℕ} {a : ℝ}

private lemma interval_bounds (ha : a ∈ interval) : 0 < a ∧ a < 1 := by
  norm_num [interval,left,End.target] at ha
  constructor <;> linarith only [ha.1,ha.2]

lemma good (hn : 1 < n) (ha : a ∈ Ioo (0:ℝ) 1) : Valid n a := by
  obtain ⟨hl,hu⟩ := ha
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  refine ⟨sub_pos.mpr hu,?_⟩
  unfold Mass.B
  have := sub_pos.mpr hp
  positivity

lemma domain (hn : 1 < n) (ha : a ∈ Ioo (0:ℝ) 1) : Mass.B n a ∈ Ioo (0:ℝ) n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  refine ⟨(good hn ha).2,?_⟩
  unfold Mass.B
  linarith only [mul_pos (sub_pos.mpr hn') (sub_pos.mpr ha.2)]

lemma ratio (hn : 1 < n) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < X n false a ∧ price n a = regularPrice n (Mass.B n a) := by
  have h := domain hn ha
  have h₁ : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have he : (Mass.B n a-1)/((n:ℝ)-1) = a := by rw [Mass.B,add_sub_cancel_left,mul_div_cancel_left₀ _ h₁.ne']
  have h₀ : 0 < rawMass n false a := by
    have h := density_mass_pos (regular_integrable hn h.1 h.2)
    change 0 < rawMass n false ((Mass.B n a-1)/((n:ℝ)-1)) at h
    rwa [he] at h
  have hf : 0 < factor n a := by have := (good hn ha).1; unfold factor; positivity
  refine ⟨by simpa [X,link] using mul_pos hf h₀,?_⟩
  change _ = (n:ℝ)+rawMass n true ((Mass.B n a-1)/((n:ℝ)-1)) /rawMass n false ((Mass.B n a-1)/((n:ℝ)-1))
  rw [he]
  simp only [price,X,link,ite_true,Bool.false_eq_true,ite_false,add_zero]
  field_simp
  ring

lemma rising (hn : 3 ≤ n) : MonotoneOn (price n) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hd : 1 < n := by omega
  rw [(ratio hd hx).2,(ratio hd hy).2]
  exact (regularPrice_strictMonoOn hn).monotoneOn (domain hd hx) (domain hd hy)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr
      (by exact_mod_cast (show 1 ≤ n by omega)))))

lemma falling (hn : 1 < n) : AntitoneOn (X (n+2) false) (Ioo 0 1) := by
  have hv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := X_deriv (good (by omega : 1 < n+2) hx) false
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hi : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
  rw [(hv x hi).deriv]
  have h₁ := (ratio hn hi).1
  have h₂ := (ratio (by omega : 1 < n+2) hi).1
  have h₃ := (good (by omega : 1 < n+2) hi).2
  have h₄ := (good (by omega : 1 < n+1) hi).2
  rw [neg_mul,neg_div]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans (by positivity))

lemma endpoints :
    X 41 false left * 10^35 ≤ 1644363100 ∧ 1754.27 ≤ price 41 left ∧
    61740790000 ≤ X 39 false (End.target 41)*10^35 ∧ price 39 (End.target 41) ≤ 1442.18 ∧
    price 41 (End.target 41) ≤ 1755.639 := by
  have h := values
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have f := at_center first_chain (show Active 45 41 from ⟨by decide,by decide⟩)
  have g {m : ℕ} := at_center (m := m) (odd_chain (n := 41) (by decide +kernel))
  have x := upper_at (f false) h₁
  have y := lower_at (f true) h₂
  have a := lower_at (g (show Active 45 39 from ⟨by decide,by decide⟩) false) h₃
  have b := upper_at (g (show Active 45 39 from ⟨by decide,by decide⟩) true) h₄
  have c := lower_at (g (show Active 45 41 from ⟨by decide,by decide⟩) false) h₅
  have d := upper_at (g (show Active 45 41 from ⟨by decide,by decide⟩) true) h₆
  simp only [Nat.cast_ofNat] at x y a b c d
  have hl : (left:ℝ) ∈ interval := by norm_num [interval,left,End.target]
  refine ⟨x,?_,a,?_,?_⟩
  · rw [price,le_div_iff₀ (ratio (by decide : 1 < 41) (interval_bounds hl)).1]; linarith only [x,y]
  · rw [price,div_le_iff₀ (show 0 < X 39 false (End.target 41) by linarith only [a])]
    linarith only [a,b]
  · rw [price,div_le_iff₀ (show 0 < X 41 false (End.target 41) by linarith only [c])]
    linarith only [c,d]

def speed (m : ℕ) (x : ℝ) :=
  ((m:ℝ)+2)*(m+1) / (4*π*Mass.B (m+2) x*Mass.B (m+1) x) *
    (X m false x / X (m+2) false x) * (price (m+2) x - price m x)

lemma speed_deriv (hn : 1 < n) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (price (n+2)) (speed n a) a := by
  have h : Valid (n+2) a := good (by omega) ha
  have hf := (ratio (by omega : 1 < n+2) ha).1
  have hg := (ratio hn ha).1
  have hb := h.2
  have hb' := h.prev.2
  have hd := (X_deriv h true).div (X_deriv h false) hf.ne'
  convert hd using 1
  · rfl
  unfold speed price
  field_simp
  ring

def velocity (x : ℝ) :=
  1640 / (4*π*Mass.B 41 x*Mass.B 40 x) * (X 39 false x / X 41 false x) * (price 41 x - price 39 x)

lemma price_deriv (ha : a ∈ interval) : HasDerivAt (price 41) (velocity a) a := by
  have hd := speed_deriv (by decide : 1 < 39) (interval_bounds ha)
  norm_num [velocity,speed] at hd ⊢
  exact hd

lemma velocity_low (ha : a ∈ interval) : 43200 ≤ velocity a := by
  have hl : (left:ℝ) ∈ interval := by norm_num [interval,left,End.target]
  have hr : (End.target 41:ℝ) ∈ interval := by norm_num [interval,left,End.target]
  have ht : a ≤ 4003/32000 := ha.2.trans (by norm_num [End.target])
  have hb := (good (by decide : 1 < 41) (interval_bounds ha)).2
  have hb' := (good (by decide : 1 < 40) (interval_bounds ha)).2
  have hB : Mass.B 41 a ≤ 6.004 := by norm_num [Mass.B]; linarith only [ht]
  have hB' : Mass.B 40 a ≤ 5.879 := by norm_num [Mass.B]; linarith only [ht]
  have hπ : π ≤ 3.142 := by linarith only [Real.pi_lt_d4]
  have hd : 3.696 ≤ 1640/(4*π*Mass.B 41 a*Mass.B 40 a) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hπ hB hb.le (by norm_num))
      hB' hb'.le (by norm_num)) (by norm_num : (0:ℝ) ≤ 4)
    linarith only [this]
  obtain ⟨hx,hp,hy,hq,_⟩ := endpoints
  have hx' := falling (by decide : 1 < 39) (interval_bounds hl) (interval_bounds ha) ha.1
  have hy' := falling (by decide : 1 < 37) (interval_bounds ha) (interval_bounds hr) ha.2
  have hm : 37.54 ≤ X 39 false a / X 41 false a := by
    rw [le_div_iff₀ (ratio (by decide : 1 < 41) (interval_bounds ha)).1]
    change X 41 false a ≤ X 41 false left at hx'
    change X 39 false (End.target 41) ≤ X 39 false a at hy'
    linarith only [hx,hy,hx',hy']
  have hs : 312.09 ≤ price 41 a - price 39 a := by
    have h₁ := hp.trans (rising (by decide : 3 ≤ 41) (interval_bounds hl) (interval_bounds ha) ha.1)
    have h₂ := (rising (by decide : 3 ≤ 39) (interval_bounds ha) (interval_bounds hr) ha.2).trans hq
    linarith only [h₁,h₂]
  exact le_trans (by norm_num : (43200:ℝ) ≤ 3.696*37.54*312.09)
    (mul_le_mul (mul_le_mul hd hm (by norm_num) (by positivity)) hs (by norm_num)
      (mul_nonneg (by positivity) (by linarith only [hm])))

/-- A line rather than a point interval for the normalized regular price.
At the left endpoint this recovers 1.35 units in the price budget. -/
theorem price_bound {K : ℝ} (hK : K ∈ Icc (2401/400:ℝ) (4803/800)) :
    regularPrice 41 K ≤ 1755.639 + 1080*(K-4803/800) := by
  let a := (K-1)/40
  have ha : a ∈ interval := by
    norm_num [a,interval,left,End.target]; constructor <;> linarith only [hK.1,hK.2]
  have h (x) (hx : x ∈ interval) := (price_deriv hx).sub ((hasDerivAt_id' x).const_mul 43200)
  have mono : MonotoneOn (fun x => price 41 x - 43200*x) interval := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change 0 ≤ deriv (price 41 - fun y => 43200*y) x
    rw [(h x (interior_subset hx)).deriv,mul_one]
    exact sub_nonneg.mpr (velocity_low (interior_subset hx))
  have hu := mono ha (show (End.target 41:ℝ) ∈ interval by norm_num [interval,left,End.target]) ha.2
  have he := (ratio (by decide : 1 < 41) (interval_bounds ha)).2
  rw [show Mass.B 41 a = K by norm_num [a,Mass.B]; ring] at he
  rw [← he]
  have hp := endpoints.2.2.2.2
  change price 41 a-43200*a ≤ _ at hu
  rw [show (End.target 41:ℝ) = 4003/32000 by norm_num [End.target]] at hu hp
  unfold a at *
  linarith only [hu,hp]

end
end SphericalCovering.ChartEarly.Sharp
