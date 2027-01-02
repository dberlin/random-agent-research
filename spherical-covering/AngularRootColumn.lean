module

public import AngularRootStream
public import ChartHighQuotientBall

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Real Exterior Exterior.C14 ChartGaussian.Moments.Mass.Taylor
open ChartHighQuotient (rat rat_at)
open Exterior.C16 (Gcoef)

/- Only the two starting values of each scaled series are enclosed
separately. All remaining coefficients share the integer recurrence. -/
def enclose (q e : ℚ) : JetBall :=
  let a := rat q
  let b := rat e
  ⟨a.mid, a.err + b.mid.natAbs + b.err⟩

lemma enclose_at {x : ℝ} {q e : ℚ} (h : |x-q| ≤ (e:ℝ)) : (enclose q e).Has x := by
  have h₁ := rat_at q
  have h₂ := (abs_le.mp (rat_at e)).2
  have he := mul_le_mul_of_nonneg_left h JetBall.pos.le
  rw [← abs_of_pos JetBall.pos,← abs_mul,abs_of_pos JetBall.pos,mul_sub] at he
  have ht := abs_add_le ((JetBall.scale:ℝ)*(x-q)) ((JetBall.scale:ℝ)*q-(rat q).mid)
  rw [mul_sub,sub_add_sub_cancel] at ht
  simp only [JetBall.Has,enclose,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs] at h₁ ⊢
  linarith only [ht,h₁,h₂,he,le_abs_self ((rat e).mid:ℝ)]

def starting (a : Affine) := enclose (a.center mass₀ mass₁) (a.error (1/2^200))

lemma starting_at (a : Affine) : (starting a).Has (a.eval 46) := enclose_at (seeds.affine a)

def root : JetBall := enclose (4096904222405608768048831890083356465831123819847947542353342 / 2^200) (1/2^200)
def step : JetBall := enclose (3543647071003825703645656301507997216599228466398395652018447 / 2^200) (1/2^200)

private lemma by_square {x : ℝ} {q : ℚ} (hx : 0 ≤ x) (hp : 0 ≤ (q:ℝ)+1/2^200)
    (h₁ : ((q:ℝ)-1/2^200)^2 ≤ x^2) (h₂ : x^2 ≤ ((q:ℝ)+1/2^200)^2) :
    (enclose q (1/2^200)).Has x := by
  apply enclose_at
  push_cast
  rw [abs_le]
  constructor <;> linarith only [le_of_sq_le_sq h₁ hx,le_of_sq_le_sq h₂ hp]

lemma root_at : root.Has (√6.5) := by
  apply by_square (sqrt_nonneg _)
  · norm_num
  all_goals rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 6.5)]; norm_num

lemma step_at : step.Has (speed 46 6.5) := by
  have hp : 0 ≤ speed 46 6.5 := by unfold speed axis regularA; norm_num; positivity
  apply by_square hp
  · norm_num
  all_goals rw [speed_sq]; norm_num

def start (p : ℕ → JetBall) (dx : Bool) (l : ℕ) :=
  if dx then (p (l+1)).times (l+1) else p l

def packet (d j s : ℕ) (dx : Bool) (p : ℕ → JetBall) :=
  (Stream.run (d+dx.toNat) (j+dx.toNat) 128 0 (start p dx 0) ((start p dx 1).mul step)).pad s

lemma packet_at {d j : ℕ} (hd : d ≤ 31) (hj : j ≤ 31) {p : Column} {a : ℕ → JetBall}
    (hp : Steps d j p) (ha : ∀ l, (a l).Has (p l)) (s : ℕ) (dx : Bool) :
    (packet d j s dx a).Has (column 46 6.5 p s dx) := by
  have h (l : ℕ) : (start a dx l).Has (if dx then ((l:ℝ)+1)*p (l+1) else p l) := by
    cases dx
    · exact ha _
    simpa only [start,↓reduceIte,Nat.cast_add,Nat.cast_one,mul_comm] using (ha (l+1)).times (l+1)
  have h₀ : (start a dx 0).Has (scaled p dx 0) := by simpa only [scaled,pow_zero,mul_one] using h 0
  have h₁ : ((start a dx 1).mul step).Has (scaled p dx 1) := by
    simpa only [scaled,pow_one] using (h 1).mul step_at
  have h' (m : ℕ) (hm : 128 ≤ m) := Stream.column_has
    (by cases dx <;> simp <;> omega : d+dx.toNat ≤ 32)
    (by cases dx <;> simp <;> omega : j+dx.toNat ≤ 32) (hp.scaled dx) _ _ h₀ h₁ s m hm
  cases dx
  · exact h' 1122 (by decide)
  · exact h' 1121 (by decide)

def momentPacket (d j s : ℕ) (dx : Bool) :=
  packet d j s dx (fun l => starting (coefficient (invDim 46) d j l))

lemma moment_at {d j : ℕ} (hd : d ≤ 31) (hj : j ≤ 31) (s : ℕ) (dx : Bool) :
    (momentPacket d j s dx).Has (column 46 6.5 (coef 46 (d+j) j) s dx) := by
  apply packet_at hd hj (moment_steps _ _)
  intro l
  rw [← coefficient_eval (by norm_num : 3 < ((46:ℕ):ℝ))]
  exact starting_at _

def guidePacket (dx : Bool) := packet 0 0 0 dx (fun l => rat (Gcoef (invDim 46) l))

lemma guide_at (dx : Bool) : (guidePacket dx).Has (guide 46 6.5 dx) :=
  packet_at (by decide) (by decide) guide_steps (fun _ => rat_at _) 0 dx

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
