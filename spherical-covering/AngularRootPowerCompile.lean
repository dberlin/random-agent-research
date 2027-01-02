module

public import AngularRootPowerStream
public import AngularRootPowerTable

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open ChartGaussian.Moments.Mass.Taylor
open JetBall (fraction has_fraction has_zero)

/-- The constant coefficient in T and the shift by one power of T. -/
def singleStream (p : Stream) (a : ℕ) := if a = 0 then p else Stream.constant JetBall.zero

def byTStream (p : ℕ → Stream) (a : ℕ) := if 1 ≤ a then p (a-1) else Stream.constant JetBall.zero

private lemma single_has {s : Stream} {p : Column} (h : s.Has p) (a : ℕ) :
    (singleStream s a).Has (OffAxis.single p a) := by
  intro l
  simp only [singleStream,OffAxis.single]
  split
  · exact h l
  exact has_zero

private lemma byT_has {s : ℕ → Stream} {p : OffAxis.Grid} (h : ∀ a, (s a).Has (p a)) (a : ℕ) :
    (byTStream s a).Has (OffAxis.byT p a) := by
  intro l
  simp only [byTStream,OffAxis.byT]
  split
  · exact h _ l
  exact has_zero

/-- Both numerators share the entire C10 contribution. Multiplication by
`x` pads a single y coefficient and scales it by 3.5; only the axis term
changes the T index. -/
def Astream (a : ℕ) : Stream :=
  let c := exitPowers cRow 1 0
  let x := ((c a).pad 1).mul (fraction 7 2)
  let r := (byTStream c a).mul step
  (x.add r.neg).mul root

lemma Astream_has (a : ℕ) : (Astream a).Has (OffAxis.Agrid a) := by
  have hc := exitPowers_has cRow (u := 1) (v := 0) (by decide)
  have hx : (fraction 7 2).Has 3.5 := by
    convert has_fraction 7 (by decide : 0 < 2) using 1; norm_num
  exact ((((hc a).pad 1).mul hx).sub ((byT_has hc a).mul step_at)).mul root_at

/-- Beyond T-degree 31 return an exact zero, not a rounded product of zero. -/
def Ustream (a : ℕ) : Stream :=
  if a < 32 then
    let g := (singleStream exitGuide a).mul (fraction price scale)
    let h := byTStream (exitPowers hRow 1 0) a
    let y := (exitPowers hRow 0 1 a).mul ((fraction 45 46).mul root)
    let m := singleStream (exitMoment 0 0) a
    ((g.add (h.add y.neg).neg).add (Astream a).neg).add m.neg
  else Stream.constant JetBall.zero

def Vstream (a : ℕ) : Stream :=
  if a < 32 then
    let c := (exitPowers cRow 0 1 a).mul root
    let b := exitPowers bRow 0 0 a
    (c.add b.neg).add ((Astream a).mul (fraction 22 100))
  else Stream.constant JetBall.zero

theorem Ustream_has (a : ℕ) : (Ustream a).Has (OffAxis.Ugrid a) := by
  rw [Ustream]
  split
  · have hv : (fraction 45 46).Has (1-1/((46:ℕ):ℝ)) := by
      convert has_fraction 45 (by decide : 0 < 46) using 1; norm_num
    have hg := (single_has exitGuide_has a).mul (has_fraction price (by decide : 0 < scale))
    have hh := byT_has (exitPowers_has hRow (u := 1) (v := 0) (by decide)) a
    have hy := (exitPowers_has hRow (u := 0) (v := 1) (by decide) a).mul (hv.mul root_at)
    have hm := single_has (exitMoment_has (d := 0) (j := 0) (by decide) (by decide)) a
    exact ((hg.sub (hh.sub hy)).sub (Astream_has a)).sub hm
  next ha =>
    intro l
    rw [OffAxis.U_support a l (.inl (Nat.le_of_not_lt ha))]
    exact has_zero

theorem Vstream_has (a : ℕ) : (Vstream a).Has (OffAxis.Vgrid a) := by
  rw [Vstream]
  split
  · have ht : (fraction 22 100).Has theta := by
      convert has_fraction 22 (by decide : 0 < 100) using 1; norm_num [theta]
    have hc := (exitPowers_has cRow (u := 0) (v := 1) (by decide) a).mul root_at
    have hb := exitPowers_has bRow (u := 0) (v := 0) (by decide) a
    exact (hc.sub hb).add ((Astream_has a).mul ht)
  next ha =>
    intro l
    rw [OffAxis.V_support a l (.inl (Nat.le_of_not_lt ha))]
    exact has_zero

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
