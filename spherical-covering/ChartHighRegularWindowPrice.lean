module

public import ChartHighAnchorModel
public import ChartJetPrice
public import ChartMiddleRegularMass

@[expose] public section
namespace SphericalCovering.ChartHighRegularWindow
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartHighQuotient ChartHighAnchor
open ChartEarly.Concentration.Jet (Anchors encloses encloses_sound advance)

/-- Compact dyadics in the same units as the stage-21 checkpoint. -/
structure Seed where
  q : Anchors
  p : Anchors

def Seed.starts (s : Seed) : Starts := ChartHighAnchor.load s.q s.p

def included (n : ℕ) (f : ℕ → JetBall) (xs : Anchors) :=
  (List.range (n/2+1)).all fun i =>
    let m := 2*i+n%2
    encloses (f m) (ChartHighAnchor.decode xs m)

variable {n m N i t J d : ℕ} {c z : ℚ} {s : Starts} {r : Seed}

lemma included_sound {f : ℕ → JetBall} {xs : Anchors}
    (h : included n f xs = true) (hm : Active n m) :
    Covers (f m).span (ChartHighAnchor.decode xs m).span := by
  have he := List.all_eq_true.mp h (m/2) (List.mem_range.mpr (by unfold Active at hm; omega))
  rw [show 2*(m/2)+n%2 = m by unfold Active at hm; omega] at he
  exact encloses_sound he

/-- Start a local panel at any order after the checked shift. An order
change at the same centre is a zero step, hence has no truncation error. -/
lemma resize (d : ℕ) (hN : Root N) (ha : Active N n) (hc : 0 ≤ c) (hu : c ≤ 34/100)
    (h : Chain n (panel N J c s)) : Chain n (panel N d c s) := by
  have hr := panel_ready (J := d) (s := s) hN hc hu
  have hh (m) (hm : Active n m) : Active N m := ⟨hm.1.trans ha.1,hm.2.trans ha.2⟩
  refine Chain.step h _ ⟨hr.radius,fun m hm => hr.valid _ (hh m hm),
    fun j m hm => hr.rows j _ (hh m hm)⟩ 0 (by norm_num) (by simp [panel]) ?_
  intro j m _
  rw [ChartMiddle.Regular.eval_zero,panel_zero]
  exact ⟨le_rfl,le_rfl⟩

lemma move_to {b : ℚ} (d : ℕ) (hN : Root N) (ha : Active N n)
    (h : Chain n (panel N J c s)) (hb : 0 ≤ b) (hu : b ≤ 34/100)
    (hz : 0 ≤ z) (hz' : z ≤ 27/100) (he : b = c + radius N c*z)
    (q : included n (move N J c s z false) r.q = true)
    (p : included n (move N J c s z true) r.p = true) :
    Chain n (panel N d b r.starts) := by
  apply resize d hN ha hb hu (J := J)
  apply advance hN ha h hb hu hz hz' he
  intro j m hm
  cases j
  · exact included_sound q hm
  · exact included_sound p hm

lemma advance_trunk (hN : Root N) (ha : Active N n) (ht : t+1 ≤ 25)
    (h : Chain n (panel N J (center N t) s))
    (q : included n (move N J (center N t) s (17/64) false) r.q = true)
    (p : included n (move N J (center N t) s (17/64) true) r.p = true) :
    Chain n (panel N J (center N (t+1)) r.starts) := by
  obtain ⟨hl,hu⟩ := center_bounds hN ht
  exact move_to (r := r) J hN ha h hl hu (by norm_num) (by norm_num) (center_succ _ _) q p

lemma branch (d : ℕ) (hN : Root N) (ha : Active N n) (hi : 12 ≤ i) (hi' : i ≤ 85)
    (hs : source i = t) (hc : target i = c) (h : Chain n (panel N J (center N t) s))
    (q : included n (move N J (center N t) s (step N i) false) r.q = true)
    (p : included n (move N J (center N t) s (step N i) true) r.p = true) :
    Chain n (panel N d c r.starts) := by
  obtain ⟨hl,hu⟩ := target_bounds hi hi'
  obtain ⟨hz,hz'⟩ := step_bound hN hi'
  have he := target_eq hN i
  rw [hs,hc] at he
  rw [hc] at hl hu
  exact move_to (r := r) d hN ha h (by linarith only [hl]) hu hz hz'.le he q p

def path (h : Chain n (panel (parityRoot n) d c s)) : PricePath n d c :=
  ⟨s,n,⟨le_rfl,rfl⟩,h⟩

def fitsRow (N d m : ℕ) (c w : ℚ) (s : Starts) (j : Bool) (u : Model) :=
  enclosesModel (ChartHighAnchor.evaluate (column N d c (s j) m) (w/Grid.radius N c) d) u

lemma fitsRow_sound {w : ℚ} {j : Bool} {u : Model} (h : fitsRow N d m c w s j u = true) :
    u.Fits (ChartQuotient.rowBall ((panel N d c s).d j m) d ((w:ℝ)/(radius N c:ℝ))) := by
  have e := ChartHighAnchor.certified (a := column N d c (s j) m) (z := w/radius N c) (J := d)
    (m := u) h
  rw [Rat.cast_div] at e
  exact e

lemma price_fits {w : ℚ} {j : Bool} {u : Model} (h : Chain n (panel (parityRoot n) d c s))
    (hu : fitsRow (parityRoot n) d n c w s j u = true) :
    u.Fits ((JetBall.price (path h) w).row j) := fitsRow_sound hu

end SphericalCovering.ChartHighRegularWindow
