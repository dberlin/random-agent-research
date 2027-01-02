module

public import ExteriorConeLeftPrice
public import ExteriorConeLeftAux
public import ExteriorConeConvex

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set

variable {s : Strip} {n : ℕ} {K T x d Bm Bp Cm Cp Cd l m U : ℝ} {φ : Fields}

/-- The two scalar cone checks at a fixed polynomial argument. -/
def corner (s : Strip) (n : ℕ) (K T d Bm Bp Cm Cp Cd : ℝ) (φ : Fields) (l m u : ℝ) :=
  Oriented s (leftPrice s n K T d φ l m u) (weight s n K l) (1+n*regularA n K*m)
    (leftPlus s n K Bm Cp Cd φ l m u) (leftMinus s n K Bp Cm φ l m u)

lemma leftPrice_continuous : Continuous (leftPrice s n K T d φ l m) := by
  have := φ.hC
  have := φ.hH
  unfold leftPrice tiltPenalty
  split_ifs <;> fun_prop

private lemma corner_box {u : ℝ} (hl : l ∈ Icc 0 U) (hm : m ∈ Icc 0 U)
    (hc : ∀ l ∈ ({0,U} : Set ℝ), ∀ m ∈ ({0,U} : Set ℝ),
      corner s n K T d Bm Bp Cm Cp Cd φ l m u) :
    corner s n K T d Bm Bp Cm Cp Cd φ l m u := by
  have hP : BoxAffine (fun a b => leftPrice s n K T d φ a b u) := by
    constructor <;> intros <;> simp only [leftPrice] <;> split_ifs <;> ring
  have hW : BoxAffine (fun a _ => weight s n K a) := by
    constructor <;> intros <;> unfold weight <;> ring
  have hV : BoxAffine (fun _ b => 1+n*regularA n K*b) := by
    constructor <;> intros <;> ring
  have hp : BoxAffine (fun a b => leftPlus s n K Bm Cp Cd φ a b u) := by
    constructor <;> intros <;> unfold leftPlus <;> split_ifs <;> ring
  have hm' : BoxAffine (fun a b => leftMinus s n K Bp Cm φ a b u) := by
    constructor <;> intros <;> unfold leftMinus <;> split_ifs <;> ring
  have h₀ : (0:ℝ) ∈ ({0,U} : Set ℝ) := by simp
  have hU : U ∈ ({0,U} : Set ℝ) := by simp
  exact Oriented.corners hP hW hV hp hm' (hc 0 h₀ 0 h₀) (hc 0 h₀ U hU)
    (hc U hU 0 h₀) (hc U hU U hU) hl hm

/-- The four endpoint checks imply both tilted mean bounds on the entire box. -/
theorem mean_corner (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band n) (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    (hz : 0 < angularN n x / angularM n x) (hl : l ∈ Icc 0 U) (hm : m ∈ Icc 0 U)
    (hc : ∀ u ∈ Icc (0:ℝ) 1, ∀ l ∈ ({0,U} : Set ℝ), ∀ m ∈ ({0,U} : Set ℝ),
      corner s n K T d Bm Bp Cm Cp Cd φ l m u) :
    let S := rayS n K T x
    Oriented s (zMean n x (fun y => leftPrice s n K T d φ l m (S y)))
      (weight s n K l) (1+n*regularA n K*m)
      (zMean n x (fun y => leftPlus s n K Bm Cp Cd φ l m (S y)))
      (zMean n x (fun y => leftMinus s n K Bp Cm φ l m (S y))) := by
  simpa only [zMean_const hz] using Oriented.zMean_rayS hs hT hx hf hz
    (W := fun _ => weight s n K l) (V := fun _ => 1+n*regularA n K*m)
    leftPrice_continuous continuous_const continuous_const leftPlus_continuous
    leftMinus_continuous (fun u hu => corner_box hl hm (hc u hu))

end SphericalCovering.AngularLoss.Exterior.C16.Cone
