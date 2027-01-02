module

public import ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real Ops Finset

variable {s : Strip} {n stride w : ℕ} {K : ℝ} {x y : ℂ}

/-! Collect the fast coordinate before touching any large, strided word.
The slow-coordinate state is the pair of adjacent numerators
`2 (41 y)^j T_j(yCoord)`. Its three-term update uses only shifts and small
integer multiples. All columns share the same state and denominator. -/

namespace Field

def collect (f : ℕ → Ops.Data stride w) : ℕ → Ops.Data stride w
  | 0 => 0
  | i+1 => collect f i + f i

def row (s : Strip) (j k : ℕ) : Ops.Data stride w :=
  collect (fun i => ((xMode i).data.scale (Binary.scaled (literal s i j k))).shift
    (nr s-1-i) 0) (nr s)

def slope : Strip → ℤ
  | .first | .second => 30
  | .third => 35

def step (s : Strip) (a b : Ops.Data stride w) : Ops.Data stride w :=
  let c := slope s
  (b.shift 0 2 + b).scale c - (b.shift 0 1).scale (82-2*c) - (a.shift 0 2).scale 1681

def columns (s : Strip) (j : ℕ) (a b : Ops.Data stride w) : ℕ → ℕ → Ops.Data stride w
  | 0 => fun _ => 0
  | l+1 =>
    let tail := columns s (j+1) b (step s a b) l
    fun k => (a * (row s j k).scale (41^l)).shift 0 l + tail k

end Field
open Laurent.Field

/-- All stored columns, in header order, with no rational normalization
inside either sum. The factor 4 accounts for both symmetric modes. -/
def field (s : Strip) : ℕ → Laurent stride w :=
  let cols := columns s 0 ((1 : Ops.Data stride w).scale 2) (yParam s).data (nt s)
  let den := 4*Binary.scale*41^(nt s-1)
  fun k => ⟨cols k,nr s-1,nt s-1,den⟩

def L (s : Strip) : Laurent stride w := field s 0
def H (s : Strip) (k : ℕ) : Laurent stride w := field s (1+k)
def C (s : Strip) (k : ℕ) : Laurent stride w := field s (2+degree s+k)
def B (s : Strip) (k : ℕ) : Laurent stride w := field s (3+2*degree s+k)
def bias : Laurent stride w := rat (Binary.scaled 2399999999999999995) Binary.scale

private def Raw (x y : ℂ) (a : Ops.Data stride w) (z : ℂ) : Prop :=
  ∃ p, Models a p ∧ Plane.atXY x y p = z

namespace Raw
variable {a b : Ops.Data stride w} {z u : ℂ}

private lemma add (ha : Raw x y a z) (hb : Raw x y b u) : Raw x y (a+b) (z+u) := by
  obtain ⟨_,hp,he⟩ := ha
  obtain ⟨_,hq,hf⟩ := hb
  exact ⟨_,hp.add hq,by rw [map_add,he,hf]⟩

private lemma sub (ha : Raw x y a z) (hb : Raw x y b u) : Raw x y (a-b) (z-u) := by
  obtain ⟨_,hp,he⟩ := ha
  obtain ⟨_,hq,hf⟩ := hb
  exact ⟨_,hp.sub hq,by rw [map_sub,he,hf]⟩

private lemma mul (ha : Raw x y a z) (hb : Raw x y b u) : Raw x y (a*b) (z*u) := by
  obtain ⟨_,hp,he⟩ := ha
  obtain ⟨_,hq,hf⟩ := hb
  exact ⟨_,hp.mul hq,by rw [map_mul,he,hf]⟩

private lemma scale (ha : Raw x y a z) (c : ℤ) : Raw x y (a.scale c) (c*z) := by
  obtain ⟨_,hp,he⟩ := ha
  exact ⟨_,hp.scale c,by rw [map_mul,map_intCast,he]⟩

private lemma shift (ha : Raw x y a z) (i j : ℕ) : Raw x y (a.shift i j) (z*x^i*y^j) := by
  obtain ⟨_,hp,he⟩ := ha
  refine ⟨_,hp.shift i j,?_⟩
  rw [map_mul,map_mul,he,map_pow,map_pow]
  simp [Plane.atXY]

private lemma sum {f : ℕ → Ops.Data stride w} {v : ℕ → ℂ} {l : ℕ}
    (h : ∀ i < l, Raw x y (f i) (v i)) : Raw x y (collect f l) (∑ i ∈ range l, v i) := by
  induction l with
  | zero => rw [sum_range_zero]; exact ⟨_,Models.zero,map_zero _⟩
  | succ l ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h l (by omega))
end Raw

noncomputable section
private def term (s : Strip) (K : ℝ) (k j : ℕ) : ℂ :=
  ∑ i ∈ range (nr s), ((weight s i j k : ℝ) : ℂ) * (cheb (xCoord s (√K)) i : ℂ)

private def mode (s : Strip) (n : ℕ) (y : ℂ) (j : ℕ) : ℂ :=
  2*(41*y)^j*(cheb (yCoord s (1/n)) j : ℂ)

private def factor (s : Strip) (x y : ℂ) :=
  (4 : ℂ)*Binary.scale*x^(nr s-1)*(41*y)^(nt s-1)

namespace Grid
variable (g : Grid s n K x y)
include g

private lemma raw_row {j k : ℕ} (hj : j < nt s) (hk : k < width s) :
    Raw x y (row s j k : Ops.Data stride w) (term s K k j * (2*Binary.scale*x^(nr s-1))) := by
  rw [term,sum_mul]
  apply Raw.sum
  intro i hi
  have h : Raw x y (xMode i : Laurent stride w).data
      ((cheb (xCoord s (√K)) i : ℂ)*2*x^i) := by
    simpa only [Raw,xMode,Nat.cast_ofNat,pow_zero,mul_one] using
      (g.eval_xMode (stride := stride) (w := w) i).2
  convert (h.scale (Binary.scaled (literal s i j k))).shift (nr s-1-i) 0 using 1
  rw [weight_dyadic hi hj hk]
  push_cast
  have hs : (Binary.scale : ℂ) ≠ 0 := by unfold Binary.scale; norm_num
  have he : x^i*x^(nr s-1-i) = x^(nr s-1) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← he]
  field_simp

private lemma raw_step {a b : Ops.Data stride w} {j : ℕ}
    (ha : Raw x y a (mode s n y j)) (hb : Raw x y b (mode s n y (j+1))) :
    Raw x y (step s a b) (mode s n y (j+2)) := by
  let c := slope s
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (by rw [g.hy]; norm_num)
  have he : (c : ℂ)*(y^2+1)-(82-2*c)*y = 82*y*(yCoord s (1/n) : ℂ) := by
    have e := congrArg (· * y) g.y_eq
    rw [add_mul,inv_mul_cancel₀ hy] at e
    push_cast at e
    cases s <;> norm_num [c,Laurent.Field.slope,yCoord] <;>
      first | linear_combination 30 * e | linear_combination 35 * e
  unfold step
  convert ((((hb.shift 0 2).add hb).scale c).sub ((hb.shift 0 1).scale (82-2*c))).sub
    ((ha.shift 0 2).scale 1681) using 1
  simp only [mode,cheb,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Int.cast_sub,Int.cast_mul,Int.cast_ofNat,pow_zero,pow_one,mul_one,pow_add]
  linear_combination -2*(41*y)^j*(41*y)*(cheb (yCoord s (1/n)) (j+1) : ℂ) * he

private lemma raw_columns {a b : Ops.Data stride w} {j l k : ℕ}
    (hj : j+l = nt s) (hk : k < width s)
    (ha : Raw x y a (mode s n y j)) (hb : Raw x y b (mode s n y (j+1))) :
    Raw x y (columns s j a b l k) (∑ r ∈ range l,
      term s K k (j+r) * (cheb (yCoord s (1/n)) (j+r) : ℂ) * factor s x y) := by
  induction l generalizing j a b with
  | zero => rw [sum_range_zero]; exact ⟨_,Models.zero,map_zero _⟩
  | succ l ih =>
    rw [sum_range_succ',add_comm (G := ℂ)]
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ r, j+r+1 = j+1+r from fun r => by omega]
    refine Raw.add ?_ (ih (j := j+1) (by omega) hb (g.raw_step ha hb))
    convert (ha.mul ((g.raw_row (stride := stride) (w := w) (j := j) (by omega) hk).scale
      (41^l))).shift 0 l using 1
    rw [mode,factor,show nt s-1 = j+l by omega,pow_add, mul_pow (41:ℂ) y l]
    push_cast
    ring

theorem eval_field {k : ℕ} (hk : k < width s) :
    Eval x y (field s k : Laurent stride w) (C16.field s (√K) (1/n) k) := by
  have h₀ : Raw x y ((1 : Ops.Data stride w).scale 2) (mode s n y 0) := by
    refine ⟨_,Models.one.scale 2,?_⟩
    rw [map_mul,map_intCast,map_one]
    simp [mode,cheb]
  have h₁ : Raw x y (yParam s : Laurent stride w).data (mode s n y 1) := by
    obtain ⟨_,p,hp,he⟩ := g.eval_yParam (stride := stride) (w := w)
    refine ⟨p,hp,he.trans ?_⟩
    cases s <;> norm_num [yParam,mode,cheb] <;> ring
  refine ⟨show 0 < 4*Binary.scale*41^(nt s-1) by unfold Binary.scale; positivity,?_⟩
  have h := g.raw_columns (l := nt s) (by simp) hk h₀ h₁
  change Raw x y (columns s 0 _ _ (nt s) k) _
  convert h using 1
  simp only [C16.field,term,Nat.zero_add,Complex.ofReal_sum,Complex.ofReal_mul,← sum_mul]
  rw [sum_comm]
  simp only [← sum_mul,field,factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  ring

theorem eval_L : Eval x y (L s : Laurent stride w) (C16.L s n K) :=
  g.eval_field (by unfold width; omega)

theorem eval_H {k : ℕ} (hk : k ≤ degree s) : Eval x y (H s k : Laurent stride w) (C16.H s n K k) :=
  g.eval_field (by unfold width; omega)

theorem eval_C {k : ℕ} (hk : k ≤ degree s) : Eval x y (C s k : Laurent stride w) (C16.C s n K k) :=
  g.eval_field (by unfold width; omega)

theorem eval_B {k : ℕ} (hk : k ≤ degree s) : Eval x y (B s k : Laurent stride w) (C16.B s n K k) :=
  g.eval_field (by unfold width; omega)
end Grid

lemma eval_bias (x y : ℂ) : Eval x y (bias : Laurent stride w) ((C16.bias : ℝ) : ℂ) := by
  rw [C16.bias,Binary.dyadic bias_rounded.1]
  push_cast
  exact eval_rat x y _ (by unfold Binary.scale; positivity)

end
end SphericalCovering.AngularLoss.Exterior.C16.Laurent
