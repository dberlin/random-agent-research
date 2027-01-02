module

public import ExteriorC16Compiler
public import ExteriorC16Substitution

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Pilot
open Substitution Arithmetic Finset
open Poly (lit)

/-! At the lower left projective mode of strip I the radius is 1 and
the inverse dimension is 0. Positive Taylor orders vanish and only j=0
survives the binomial expansion. Do both reductions *before* forming
the coefficient tensor. -/

def signedSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => signedSum f i + f i

def edgeField (k : ℕ) : ℚ :=
  let s := Strip.first
  let a := signedSum (fun i => signedSum (fun j =>
    Binary.scaled (literal s i j k) * (-1)^i * (-1)^j) (nt s)) (nr s)
  (a:ℚ) / Binary.scale

def edgeSeed (c : Corner) : ℕ → ℚ
  | 0 => root c.1 + err c.2.1
  | 1 => root c.1 + err c.2.2
  | i+2 => edgeSeed c i

def edgePoly (c : Corner) : Poly :=
  lit (edgeField 0) -
    (Poly.T * ps (fun i => lit (edgeField (1+i)) * (Poly.T^i * lit (edgeSeed c (i+1)))) 11 -
      ps (fun i => lit (edgeField (1+i)) * Poly.T^i) 11) -
    lit (edgeSeed c 0) * guideP .first bias

def box : Compiler.Box := ⟨1,283/200,0,1/30⟩

private lemma sum_cast (f : ℕ → ℤ) (n : ℕ) :
    (signedSum f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih => rw [signedSum,Int.cast_add,ih,sum_range_succ]

private lemma cheb_neg (i : ℕ) : cheb (-1) i = (-1:ℝ)^i := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [cheb]
  | more i h h' => rw [cheb,h',h,pow_succ,pow_succ];ring

lemma edgeField_eq (T : ℝ) {k : ℕ} (hk : k < width .first) :
    (fieldP .first k).eval 1 0 T = (edgeField k:ℝ) := by
  rw [field_eval]
  simp only [C16.field,edgeField,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    sum_cast,sum_div]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [weight_dyadic (mem_range.mp hi) (mem_range.mp hj) hk]
  norm_num [xCoord,yCoord,cheb_neg]
  ring

variable (T : ℝ) (c : Corner)

@[local simp] private lemma eval_zero : Poly.eval 1 0 T 0 = 0 := by
  change Poly.eval 1 0 T (lit (0:ℕ)) = 0
  simp

@[local simp] private lemma eval_one : Poly.eval 1 0 T 1 = 1 := by
  change Poly.eval 1 0 T (lit (1:ℕ)) = 1
  simp

private lemma eval_ps (g : ℕ → Poly) (n : ℕ) :
    (ps g n).eval 1 0 T = ∑ i ∈ range n, (g i).eval 1 0 T := by
  induction n with
  | zero => simp [ps]
  | succ i ih => rw [ps,Poly.eval_add,ih,sum_range_succ]

private lemma only_zero (g : ℕ → Poly) (n : ℕ) (h : ∀ i, i ≠ 0 → (g i).eval 1 0 T = 0) :
    (ps g (n+1)).eval 1 0 T = (g 0).eval 1 0 T := by
  rw [eval_ps,sum_eq_single 0]
  · exact fun i _ => h i
  simp

@[local simp] private lemma eval_f (i : ℕ) : (f i).eval 1 0 T = 1 := by simp [f]

@[local simp] private lemma eval_block (a n : ℕ) : (block a n).eval 1 0 T = 1 := by
  induction n <;> simp_all [block]

private lemma eval_seed (n : ℕ) : (seedP c n).eval 1 0 T = (edgeSeed c n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [seedP,edgeSeed,baseP]
  | more n h _ => simp [seedP,edgeSeed,h]

private lemma series_at (g : ℕ → Poly) :
    (ps (fun l => mono false l * g l) 182).eval 1 0 T = (g 0).eval 1 0 T := by
  rw [only_zero T _ 181]
  · simp [mono,divisor]
  intro i hi
  simp [mono,zero_pow hi]

private lemma eval_moment (m j : ℕ) :
    (momentP false c m j).eval 1 0 T = (initialP c (m-j) j).eval 1 0 T := by
  rw [momentP,Poly.eval_mul,eval_block,one_mul,series_at,coefP]

private lemma eval_mixed (i a b : ℕ) :
    (mixedP false c i a b).eval 1 0 T = T^i * (initialP c (i+a) b).eval 1 0 T := by
  rw [mixedP,only_zero T]
  · simp [eval_moment]
  intro j hj
  simp [zero_pow hj]

private lemma eval_expand (a b : ℕ) :
    (expandP false c (degree .first) (HP .first) a b).eval 1 0 T =
      ∑ i ∈ range 11, (edgeField (1+i):ℝ) * (T^i * (initialP c (i+a) b).eval 1 0 T) := by
  rw [expandP,eval_ps]
  refine sum_congr rfl fun i hi => ?_
  have hk : 1+i < width .first := by
    have h := mem_range.mp hi
    norm_num [degree,width] at h ⊢
    omega
  rw [Poly.eval_mul,HP,edgeField_eq T hk,eval_mixed]

/-- The complete 182-term numerator at the lower-left mode, including
the seed uncertainty, equals the short series on the entire T line. -/
theorem reduce :
    quotient (numerator₁ .first c) 1 0 T = (edgePoly c).eval 1 0 T := by
  have hg : (GP false).eval 1 0 T = 1 := by
    rw [GP,Poly.eval_mul,eval_block,one_mul,series_at,gc,eval_one]
  have hd : denominator.eval 1 0 0 = 1 := by simp [denominator,divisor]
  rw [quotient,hd,div_one,numerator₁,Poly.eval_sub,Poly.eval_sub,Poly.eval_mul,
    edgeField_eq T (k := 0) (by decide),hg,Poly.eval_sub,Poly.eval_mul,eval_expand,
    Poly.eval_mul,eval_expand,Poly.eval_mul,Poly.eval_mul,eval_moment]
  simp [edgePoly,eval_ps,initialP,eval_seed]

def seedCorner : Corner := (false,false,false)

def verifyEdge (p : Poly) (op : Compiler.Series → Compiler.Series) (e : ℤ) :=
  let a := (Compiler.aligned box p 1 0 0).1
  Compiler.verify box p 1 0 0 op e (10^15) (List.range (a.dr+1)) (List.range (a.dt+1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    verifyEdge (edgePoly seedCorner) id 29970 = true ∧
    verifyEdge (edgePoly seedCorner) diff 799200 = true ∧
    verifyEdge (edgePoly seedCorner) (diff ∘ diff) 69930000 = true := by decide +kernel

theorem first_corner :
    Slope.Two (quotient (numerator₁ .first seedCorner) 1 0)
      (29970/10^15) (799200/10^15) (69930000/10^15) := by
  have h := Compiler.two (b := box) (r := 1) (t := 0) (d := 1) (p := edgePoly seedCorner)
    (dr := 0) (dt := 0) (e := 29970) (g := 799200) (h := 69930000) (f := 10^15)
    (by norm_num [box]) (by norm_num [box]) (by rw [eval_one];norm_num) (by decide)
    (Compiler.pass_of_verify checked.1) (Compiler.pass_of_verify checked.2.1)
    (Compiler.pass_of_verify checked.2.2)
  rw [funext (fun t => reduce t seedCorner)]
  simpa only [eval_one,div_one,Int.cast_ofNat,Int.cast_pow] using h

end SphericalCovering.AngularLoss.Exterior.C16.Pilot
