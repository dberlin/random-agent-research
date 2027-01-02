module

public import ChartHighAnchor
public import ChartHighQuotientBall

@[expose] public section
namespace SphericalCovering.ChartHighAnchor
open Polynomial Finset ChartQuotient ChartHighQuotient
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartEarly.Concentration.Jet (encloses encloses_sound)

/- Evaluate a coefficient's midpoint exactly at the jet scale. Carry the
spread separately, since `rowBall` adds its full weighted sum to the tail. -/
def midpoint (a : JetBall) : JetBall := ⟨a.mid,0⟩
def width (a : JetBall) : JetBall := ⟨a.err,0⟩

private lemma midpoint_at (a : JetBall) : (midpoint a).Has (mid a.span) := by
  have he : mid a.span = (a.mid:ℝ)/scale := by unfold ChartQuotient.mid span; dsimp only; ring
  rw [he,JetBall.Has,mul_div_cancel₀ _ pos.ne']
  simp only [midpoint,sub_self,abs_zero,Nat.cast_zero,le_refl]

private lemma width_at (a : JetBall) : (width a).Has (spread a.span) := by
  have he : spread a.span = (a.err:ℝ)/scale := by
    simp only [spread,span,← sub_div,abs_div,abs_of_pos pos]
    rw [show (a.mid:ℝ)+a.err-(a.mid-a.err) = (a.err:ℝ)+a.err by ring]
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [he,JetBall.Has,mul_div_cancel₀ _ pos.ne']
  simp only [width,Int.cast_natCast,sub_self,abs_zero,Nat.cast_zero,le_refl]

def tape (a : Column) (z : ℚ) (n : ℕ) : Tape :=
  (List.range n).map fun i => (midpoint (get a.jet i).1).mul (rat (z^i))

def widths (a : Column) (z : ℚ) : ℕ → JetBall
  | 0 => zero
  | n+1 => (widths a z n).add ((width (get a.jet n).1).mul (rat (|z|^n)))

def remainder (a : Column) (z : ℚ) (J : ℕ) : JetBall :=
  (JetBall.mk a.max 0).mul (rat (|z|^(J+1)/(1-|z|)))

def evaluate (a : Column) (z : ℚ) (J : ℕ) : Model :=
  ⟨tape a z (J+1),(widths a z (J+1)).add (remainder a z J)⟩

private lemma tracks_sum (n : ℕ) (u : ℕ → JetBall) (f : ℕ → ℝ) (h : ∀ i, (u i).Has (f i)) :
    Tracks ((List.range n).map u) (∑ i ∈ range n, C (f i)*X^i) := by
  induction n generalizing u f with
  | zero => simp only [List.range_zero,List.map_nil,range_zero,sum_empty]; exact .nil
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Finset.sum_range_succ',pow_zero,mul_one]
    simp only [pow_succ',mul_left_comm (C _) X,← mul_sum]
    rw [add_comm]
    exact .cons (h 0) (ih (fun i => u (i+1)) (fun i => f (i+1)) (fun i => h (i+1)))

private lemma widths_at (a : Column) (z : ℚ) (n : ℕ) :
    (widths a z n).Has (∑ i ∈ range n, spread (a.decode.x i)*|(z:ℝ)|^i) := by
  induction n with
  | zero => rw [widths,range_zero,sum_empty]; exact has_zero
  | succ n ih =>
    rw [widths,Finset.sum_range_succ]
    apply ih.add
    have h := rat_at (|z|^n)
    push_cast at h
    exact (width_at _).mul h

lemma evaluate_fits (a : Column) (z : ℚ) (J : ℕ) :
    (evaluate a z J).Fits (rowBall a.decode J z) := by
  constructor
  · simp only [evaluate,tape,rowBall]
    apply tracks_sum
    intro i
    have h := rat_at (z^i)
    push_cast at h
    exact (midpoint_at _).mul h
  simp only [evaluate,rowBall]
  apply (widths_at a z (J+1)).add
  have hm : (JetBall.mk a.max 0).Has a.decode.M := by
    rw [JetBall.Has]
    simp only [Column.decode,data,mul_div_cancel₀ _ pos.ne',Int.cast_natCast,sub_self,abs_zero,
      Nat.cast_zero,le_refl]
  have h := rat_at (|z|^(J+1)/(1-|z|))
  push_cast at h
  rw [tail,mul_div_assoc]
  exact hm.mul h

/-- An inclusion at every coefficient, including trailing zeros, together
with a separate inclusion for the propagated error. -/
def includes : Tape → Tape → Bool
  | [], [] => true
  | a::l, b::r => encloses a b && includes l r
  | _, _ => false

def enclosesModel (a b : Model) := includes a.poly b.poly && encloses a.err b.err

private lemma widen {a b : JetBall} {x : ℝ} (h : a.Has x) (w : encloses a b = true) : b.Has x := by
  have e := encloses_sound w
  exact has_iff.mpr ⟨e.1.trans (has_iff.mp h).1,(has_iff.mp h).2.trans e.2⟩

private lemma wider {l r : Tape} {P : ℝ[X]} (h : Tracks l P) (w : includes l r = true) : Tracks r P := by
  induction h generalizing r with
  | nil => cases r with
    | nil => exact .nil
    | cons => contradiction
  | cons ha _ ih => cases r with
    | nil => contradiction
    | cons =>
      rw [includes,Bool.and_eq_true] at w
      exact .cons (widen ha w.1) (ih w.2)

lemma certified {a : Column} {z : ℚ} {J : ℕ} {m : Model}
    (h : enclosesModel (evaluate a z J) m = true) : m.Fits (rowBall a.decode J z) := by
  rw [enclosesModel,Bool.and_eq_true] at h
  have he := evaluate_fits a z J
  exact ⟨wider he.poly h.1,widen he.err h.2⟩

/-- Coefficients are rounded down to the checkpoint grid. -/
def literal (coeffs : List ℤ) (error : ℕ) : Model :=
  ⟨coeffs.map (fun u => ⟨u * 2^1856,2 * 2^1856⟩),⟨0,error * 2^1856⟩⟩

def shrink : ℚ := (1/500)/Grid.radius 365 (43/250)

lemma row_fits {starts : Starts} {J : ℕ} {j : Bool} {m : Model}
    (h : enclosesModel (evaluate (column 365 J (43/250) (starts j) 101) shrink J) m = true) :
    m.Fits (rowBall ((panel 365 J (43/250) starts).d j 101) J
      (((1/500:ℚ):ℝ)/(Grid.radius 365 (43/250):ℝ))) := by
  have e := certified h
  rw [shrink,Rat.cast_div] at e
  exact e

end SphericalCovering.ChartHighAnchor
