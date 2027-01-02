module

public import ChartEarlySignedAnchorData

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Raised
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartEarly.Concentration.Jet (Anchors encloses encloses_sound advance)
open ChartEarly.Sharp (knot knot_cut)
open ChartHighAnchor (decode)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- The high-dimension proof already carries these 21 positive rows. Its
negative column is left completely unconstrained by the compression. -/
def Trunk19 : Prop := ∃ s : Starts, Chain 101 (panel 365 224 (center 365 19) s) ∧
  ChartHighAnchor.check 21 (s false) (trunk 19) = true

def Ready (i : ℕ) : Prop := ∃ s : Starts, Chain 41 (panel 365 104 (center 365 i) s) ∧
  s false = decode (trunk i)

def corr (j : ℕ) := (knot j).2/((knot j).1+(knot j).2)
def z (j : ℕ) := (corr j-center 365 (startIndex j))/radius 365 (center 365 (startIndex j))

def propagated (i : ℕ) (t : ℚ) :=
  move 365 104 (center 365 i) (fun _ => decode (trunk i)) t false

def test (i : ℕ) := ChartHighAnchor.check 21 (propagated i (17/64)) (trunk (i+1))

def mass (j m : ℕ) := decode (proposals j) (m-33)

def checkKnot (j : ℕ) :=
  decide (19 ≤ startIndex j ∧ startIndex j ≤ 25 ∧ 0 ≤ z j ∧ z j ≤ 27/100) &&
  [33,35,37,39,41].all fun m => encloses (propagated (startIndex j) (z j) m) (mass j m)

def Checked : Prop :=
  (∀ i, 19 ≤ i → i < 25 → test i = true) ∧
    (∀ j, 1 ≤ j → j ≤ 19 → checkKnot j = true)

private theorem covers {f : ℕ → JetBall} {a : Anchors} {m : ℕ}
    (h : ChartHighAnchor.check 21 f a = true) (hm : Active 41 m) :
    Covers (f m).span (decode a m).span := by
  have hh := List.all_eq_true.mp h (m/2) (List.mem_range.mpr (by unfold Active at hm; omega))
  rw [show 2*(m/2)+1 = m by unfold Active at hm; omega] at hh
  exact encloses_sound hh

private theorem first (h : Trunk19) : Ready 19 := by
  obtain ⟨s,hs,hw⟩ := h
  have act (m : ℕ) (hm : Active 41 m) : Active 101 m := ⟨hm.1.trans (by decide),hm.2⟩
  have narrow {p : Panel} (hp : p.Ready 101) : p.Ready 41 :=
    ⟨hp.radius,fun m hm => hp.valid m (act m hm),fun j m hm => hp.rows j m (act m hm)⟩
  have shrink {p : Panel} (hp : Chain 101 p) : Chain 41 p := by
    induction hp with
    | start p hr hc hi => exact .start p (narrow hr) hc (fun j m hm => hi j m (act m hm))
    | step _ p hr y hy hc hp ih => exact .step ih p (narrow hr) y hy hc (fun j m hm => hp j m (act m hm))
  let b : Starts := fun j => if j then s true else decode (trunk 19)
  have hN : Root 365 := ⟨by decide,by decide⟩
  have hc := center_bounds hN (show 19 ≤ 25 by decide)
  have hr := panel_ready (J := 104) (s := b) hN hc.1 hc.2
  have act' (m : ℕ) (hm : Active 41 m) : Active 365 m := ⟨hm.1.trans (by decide),hm.2⟩
  refine ⟨b,.step (shrink hs) _ ⟨hr.radius,fun m hm => hr.valid m (act' m hm),
    fun j m hm => hr.rows j m (act' m hm)⟩ 0 (by norm_num) (by simp [panel]) ?_,rfl⟩
  intro j m hm
  rw [panel_zero]
  have he : (panel 365 224 (center 365 19) s).eval j m 0 = (s j m).span := by
    simp [Panel.eval,Data.eval,Finset.sum_range_succ',tail,panel_zero,
      ChartGaussian.TestData.Enclosure.lower,not_le.mpr (zero_lt_one : (0:ℝ) < 1)]
  rw [he]
  cases j
  · exact covers hw hm
  · exact ⟨le_rfl,le_rfl⟩

private theorem ready (h : Trunk19) (ok : Checked) {i : ℕ} (hi : 19 ≤ i) (hu : i ≤ 25) : Ready i := by
  induction i,hi using Nat.le_induction with
  | base => exact first h
  | succ i hi ih =>
    obtain ⟨s,hs,he⟩ := ih (by omega)
    have hN : Root 365 := ⟨by decide,by decide⟩
    have hd := center_bounds hN hu
    let v := move 365 104 (center 365 i) s (17/64)
    let b : Starts := fun j => if j then v true else decode (trunk (i+1))
    refine ⟨b,advance hN ⟨by decide,by decide⟩ hs hd.1 hd.2 (by norm_num) (by norm_num)
      (center_succ _ _) ?_,rfl⟩
    intro j m hm
    cases j
    · have eq : v false = propagated i (17/64) := by
        unfold v propagated move
        rw [he]
      change Covers (v false m).span (decode (trunk (i+1)) m).span
      rw [eq]
      exact covers (f := propagated i (17/64)) (a := trunk (i+1)) (ok.1 i hi hu) hm
    · exact ⟨le_rfl,le_rfl⟩

/-- Each nonterminal knot has its own center. The five positive chamber
masses used by the eighth moment have been rounded to the common grid. -/
theorem panel_at (h : Trunk19) (ok : Checked) {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 19) :
    ∃ s : Starts, Chain 41 (panel 365 104 (corr j) s) ∧
      ∀ m, Active 41 m → 33 ≤ m → s false m = mass j m := by
  have ht := ok.2 j hj hu
  simp only [checkKnot,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hi,hi',hz,hz'⟩,ht⟩ := ht
  obtain ⟨s,hs,he⟩ := ready h ok hi hi'
  have hN : Root 365 := ⟨by decide,by decide⟩
  have hr := radius_pos hN (center_bounds hN hi').1
  have hc : corr j = center 365 (startIndex j)+radius 365 (center 365 (startIndex j))*z j := by
    rw [z,mul_div_cancel₀ _ hr.ne',add_sub_cancel]
  have hd : 0 ≤ corr j := by rw [hc]; exact add_nonneg (center_bounds hN hi').1 (mul_nonneg hr.le hz)
  let v := move 365 104 (center 365 (startIndex j)) s (z j)
  let b : Starts := fun t m => if t = false ∧ 33 ≤ m then mass j m else v t m
  refine ⟨b,advance hN ⟨by decide,by decide⟩ hs hd (knot_cut hj hu) hz hz' hc ?_,
    fun m _ hm => ite_eq_left ⟨rfl,hm⟩⟩
  intro t m hm
  by_cases ha : t = false ∧ 33 ≤ m
  · obtain ⟨rfl,ha⟩ := ha
    have eq : v false = propagated (startIndex j) (z j) := by
      unfold v propagated move
      rw [he]
    simp only [b,ite_eq_left (show false = false ∧ 33 ≤ m from ⟨rfl,ha⟩)]
    change Covers (v false m).span (mass j m).span
    rw [eq]
    exact encloses_sound (List.all_eq_true.mp ht m (by simp; unfold Active at hm; omega))
  · simp only [b,ite_eq_right ha]; exact ⟨le_rfl,le_rfl⟩

end SphericalCovering.ChartEarly.Signed.Raised
