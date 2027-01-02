module

public import ChartJetBall
public import ChartPrimitive
public import ChartSeries

@[expose] public section
namespace SphericalCovering.ChartHighSine
open ChartGaussian.Moments.Mass.Taylor ChartConcentration Real Set

/-- For even dimension the sine-power recurrence needs only `1-c` and
successive powers of `1-c²`. The second accumulator stores the next
boundary term, so neither a square root nor an inverse trig enclosure is
needed, including at the full-cap endpoint `c = -1`. -/
private def even (C : JetBall) : ℕ → JetBall × JetBall
  | 0 => (JetBall.one.add C.neg,C)
  | k+1 =>
    let z := even C k
    let b := z.2.mul (JetBall.one.add (C.mul C).neg)
    let m := 2*k+2
    (((z.1.times m).add b.neg).byNat (m+1),b)

private lemma even_has {c : ℝ} {C : JetBall} (hc : c ∈ Icc (-1:ℝ) 1) (h : C.Has c) (k : ℕ) :
    (even C k).1.Has (exitI (2*k+2) c) ∧ (even C k).2.Has (sin (arccos c)^(2*k)*c) := by
  induction k with
  | zero =>
    have ht : exitI 2 c = 1-c := by
      simp [exitI,integral_sin,cos_arccos hc.1 hc.2]
    simpa only [even,mul_zero,zero_add,ht,pow_zero,one_mul,sub_eq_add_neg] using
      And.intro (JetBall.has_one.add h.neg) h
  | succ k ih =>
    have hs : sin (arccos c)^2 = 1-c^2 := by
      rw [sin_arccos,sq_sqrt (by nlinarith [hc.1,hc.2])]
    have hb := ih.2.mul (JetBall.has_one.add (h.mul h).neg)
    rw [show 1+ -(c*c) = sin (arccos c)^2 by rw [hs,sq]; ring,
      mul_right_comm,← pow_add] at hb
    have ha := ((ih.1.times (2*k+2)).add hb.neg).byNat (by omega : 0 < 2*k+2+1)
    have he := ChartPrimitive.recurrence (by omega : 0 < 2*k+2) hc
    rw [show 2*(k+1) = 2*k+2 by omega,even]
    refine ⟨?_,hb⟩
    have eq : exitI (2*k+2+2) c = (exitI (2*k+2) c * ↑(2*k+2 : ℕ) +
        -(sin (arccos c)^(2*k+2)*c)) / ↑(2*k+2+1 : ℕ) := by
      rw [eq_div_iff (by positivity),Nat.cast_add (2*k+2) 1,Nat.cast_one]
      linarith only [he]
    rw [eq]; exact ha

/-- Positive-interval division using only two directed integer products. -/
private def divides (a b q : JetBall) : Bool :=
  decide (0 < b.mid - b.err ∧ 0 ≤ q.mid - q.err ∧
    (q.mid - q.err)*(b.mid + b.err) ≤ (a.mid - a.err)*JetBall.scale ∧
    (a.mid + a.err)*JetBall.scale ≤ (q.mid + q.err)*(b.mid - b.err))

private lemma quotient {a b q : JetBall} {x y : ℝ} (ha : a.Has x) (hb : b.Has y)
    (hd : divides a b q = true) : q.Has (x/y) := by
  obtain ⟨hp,hq,h₁,h₂⟩ := of_decide_eq_true hd
  have hs := JetBall.pos
  have hp' : 0 < (b.mid : ℝ) - b.err := by exact_mod_cast hp
  have hq' : 0 ≤ (q.mid : ℝ) - q.err := by exact_mod_cast hq
  have h₁' : ((q.mid : ℝ) - q.err)*(b.mid + (b.err : ℝ)) ≤
      (a.mid - (a.err : ℝ))*JetBall.scale := by exact_mod_cast h₁
  have h₂' : (a.mid + (a.err : ℝ))*JetBall.scale ≤
      ((q.mid : ℝ) + q.err)*(b.mid - (b.err : ℝ)) := by exact_mod_cast h₂
  rw [JetBall.Has,abs_le] at ha hb ⊢
  have hyl : b.mid - (b.err : ℝ) ≤ JetBall.scale*y := by linarith only [hb.1]
  have hy := pos_of_mul_pos_right (hp'.trans_le hyl) hs.le
  have hyu : JetBall.scale*y ≤ b.mid + (b.err : ℝ) := by linarith only [hb.2]
  have hxl : a.mid - (a.err : ℝ) ≤ JetBall.scale*x := by linarith only [ha.1]
  have hxu : JetBall.scale*x ≤ a.mid + (a.err : ℝ) := by linarith only [ha.2]
  rw [← mul_div_assoc,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hy,div_le_iff₀ hy]
  constructor
  · apply le_of_mul_le_mul_right _ hs
    linarith only [h₁',mul_le_mul_of_nonneg_left hyu hq',mul_le_mul_of_nonneg_right hxl hs.le]
  · have hqp : 0 ≤ (q.mid : ℝ) + q.err := by linarith only [hq',Nat.cast_nonneg (α := ℝ) q.err]
    apply le_of_mul_le_mul_right _ hs
    linarith only [h₂',mul_le_mul_of_nonneg_left hyl hqp,mul_le_mul_of_nonneg_right hxu hs.le]

/-- A dyadic enclosure of radius `2⁻¹⁰⁰`, independent of the jet recurrence. -/
def t : JetBall := ⟨23016782148268636641124702 * 2^2204,2^2204⟩

private def center := JetBall.fraction 396873523682489548 1000000000000000000

set_option maxRecDepth 6000 in
private theorem checked : divides (even center 49).1 (even JetBall.one.neg 49).1 t = true := by
  decide +kernel

theorem t_has : t.Has (ChartSeries.T 101 (0.396873523682489548 : ℝ)) := by
  have hc : center.Has (0.396873523682489548 : ℝ) := by
    convert JetBall.has_fraction 396873523682489548 (by decide : 0 < 1000000000000000000) using 1
    · rfl
    · norm_num
  exact quotient (even_has (by norm_num [mem_Icc]) hc 49).1
    (even_has (by norm_num [mem_Icc]) JetBall.has_one.neg 49).1 checked

end SphericalCovering.ChartHighSine
