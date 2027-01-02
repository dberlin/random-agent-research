module

public import ChartEarlyConcentrationJet

@[expose] public section
namespace SphericalCovering.ChartHighAnchor
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartEarly.Concentration.Jet

/- The last odd mass is roughly 2⁻²⁹⁰. Checkpoint at 448 fractional bits,
keeping the underlying 2304-bit jet arithmetic and its outward roundings. -/
def decode (xs : Anchors) (m : ℕ) : JetBall :=
  let p := xs[m/2]?.getD (0,0)
  ⟨p.1 * 2^1856,p.2 * 2^1856⟩

def load (xs ys : Anchors) : Starts := fun j => if j then decode ys else decode xs

def check (count : ℕ) (f : ℕ → JetBall) (xs : Anchors) :=
  (List.range count).all fun i => encloses (f (2*i+1)) (decode xs (2*i+1))

variable {J D i m : ℕ} {s : Starts} {xs ys : Anchors}

lemma check_sound {j : Bool} (h : check 51 (s j) xs = true) (hm : Active 101 m) :
    Covers (s j m).span (decode xs m).span := by
  have hi := List.all_eq_true.mp h (m/2) (List.mem_range.mpr (by unfold Active at hm; omega))
  rw [show 2*(m/2)+1 = m by unfold Active at hm; omega] at hi
  exact encloses_sound hi

lemma stage0 (J : ℕ) : Chain 101 (panel 365 J (center 365 0) start) := by
  rw [center_zero]
  exact beginChain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩

lemma checkpoint (h : Chain 101 (panel 365 J (center 365 i) s)) (hi : i+1 ≤ 25)
    (left : check 51 (move 365 J (center 365 i) s (17/64) false) xs = true)
    (right : check 51 (move 365 J (center 365 i) s (17/64) true) ys = true) :
    Chain 101 (panel 365 J (center 365 (i+1)) (load xs ys)) := by
  have hN : Root 365 := ⟨by decide,by decide⟩
  have hd := center_bounds hN hi
  apply advance hN ⟨by decide,by decide⟩ h hd.1 hd.2 (by norm_num) (by norm_num) (center_succ 365 i)
  intro j m hm
  cases j
  · exact check_sound (s := move 365 J (center 365 i) s (17/64)) (j := false) left hm
  · exact check_sound (s := move 365 J (center 365 i) s (17/64)) (j := true) right hm

/-- Change to the shorter price order only after the last propagation. -/
lemma finish (D : ℕ) (h : Chain 101 (panel 365 J (center 365 21) s))
    (left : check 51 (move 365 J (center 365 21) s (step 365 43) false) xs = true)
    (right : check 51 (move 365 J (center 365 21) s (step 365 43) true) ys = true) :
    Chain 101 (panel 365 D (43/250) (load xs ys)) := by
  have hN : Root 365 := ⟨by decide,by decide⟩
  have hs : source 43 = 21 := by decide +kernel
  have hz := step_bound hN (by decide : 43 ≤ 85)
  have he := target_eq hN 43
  rw [hs,show target 43 = 43/250 by decide +kernel] at he
  have hr := panel_ready (J := D) (s := load xs ys) hN (by norm_num : (0:ℚ) ≤ 43/250) (by norm_num)
  have h' (m) (hm : Active 101 m) : Active 365 m := ⟨hm.1.trans (by decide),hm.2⟩
  refine Chain.step h _ ⟨hr.radius,fun m hm => hr.valid _ (h' m hm),
    fun j m hm => hr.rows j _ (h' m hm)⟩ (step 365 43) (step_small hN (by decide)) ?_ ?_
  · change ((43/250:ℚ):ℝ) = (center 365 21:ℝ)+(radius 365 (center 365 21):ℝ)*(step 365 43:ℝ)
    rw [he,Rat.cast_add,Rat.cast_mul]
  intro j m hm
  rw [panel_zero]
  let a := column 365 J (center 365 21) (s j) m
  have hv := shift_covers (J := J) (d := a.decode) (M := a.max)
    (fun k _ => data_map a.jet a.max k) rfl hz.1 hz.2.le
  have hw : Covers (move 365 J (center 365 21) s (step 365 43) j m).span (load xs ys j m).span := by
    cases j
    · exact check_sound (s := move 365 J (center 365 21) s (step 365 43)) (j := false) left hm
    · exact check_sound (s := move 365 J (center 365 21) s (step 365 43)) (j := true) right hm
  exact ⟨hw.1.trans hv.1,hv.2.trans hw.2⟩

end SphericalCovering.ChartHighAnchor
