module

public import FaceCornerInterval
public import FaceCornerDerivative

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band
open Real

def lowerRoot (x : ℚ) := (Nat.sqrt ((x.num.toNat * 1000000000000)/x.den) : ℚ)/1000000

def root (a : Band) : Band := ⟨lowerRoot a.lo, lowerRoot a.hi+0.000001⟩

def rootCheck (a : Band) := decide (0 < a.root.lo ∧ a.root.lo^2 ≤ a.lo ∧ 0 ≤ a.root.hi ∧ a.hi ≤ a.root.hi^2)

def arc (x : ℚ) := x+x^3/6+0.124*(max 0 x)^5

def acos (a : Band) : Band := ⟨1.57079-arc a.hi,1.57080+arc (-a.lo)⟩

def arcCheck (a : Band) := decide (|a.lo| ≤ 0.663 ∧ |a.hi| ≤ 0.663)

def deficit (a : Band) := pt 1-a.sqr

def rateRange (x z : Band) := z.acos/x.deficit.root

def slopeRange (x X z Z : Band) := rateRange x z*x*X/x.deficit-Z/(x.deficit.root*z.deficit.root)

def rateCheck (x z : Band) := z.arcCheck && x.deficit.rootCheck

def slopeCheck (x z : Band) := rateCheck x z && z.deficit.rootCheck && decide (0 < x.deficit.lo) &&
  decide (0 < (x.deficit.root*z.deficit.root).lo)

variable {a b c d : Band} {x X z Z : ℝ}

lemma root_pos (h : a.rootCheck = true) : 0 < a.root.lo := (of_decide_eq_true h).1

lemma Holds.root (h : a.Holds x) (hc : a.rootCheck = true) : a.root.Holds (√x) := by
  simp only [rootCheck,decide_eq_true_eq] at hc
  have h₁ : (a.root.lo:ℝ)^2 ≤ a.lo := by exact_mod_cast hc.2.1
  have h₂ : (a.hi:ℝ) ≤ (a.root.hi:ℝ)^2 := by exact_mod_cast hc.2.2.2
  have h₃ : (0:ℝ) ≤ a.root.hi := by exact_mod_cast hc.2.2.1
  exact ⟨Real.le_sqrt_of_sq_le (h₁.trans h.1),Real.sqrt_le_iff.mpr ⟨h₃,h.2.trans h₂⟩⟩

lemma Holds.acos (h : a.Holds x) (hc : a.arcCheck = true) : a.acos.Holds (arccos x) := by
  simp only [arcCheck,decide_eq_true_eq] at hc
  have h₁ : |(a.lo:ℝ)| ≤ 0.663 := by
    have he := (Rat.cast_le (K := ℝ)).mpr hc.1
    push_cast at he
    exact he
  have h₂ : |(a.hi:ℝ)| ≤ 0.663 := by
    have he := (Rat.cast_le (K := ℝ)).mpr hc.2
    push_cast at he
    exact he
  have hh := arccos_range h.1 h.2 h₁ h₂
  unfold upperArc at hh
  dsimp only [Holds,Band.acos,arc]
  push_cast
  exact hh

lemma Holds.deficit (h : a.Holds x) : a.deficit.Holds (1-x^2) := by
  simpa only [Band.deficit,Rat.cast_one] using (holds_pt 1).sub h.sq

lemma Holds.rate (hx : a.Holds x) (hz : b.Holds z) (hc : rateCheck a b = true) :
    (rateRange a b).Holds (coRate x z) := by
  rw [rateCheck,Bool.and_eq_true] at hc
  exact (hz.acos hc.1).div (hx.deficit.root hc.2) (root_pos hc.2)

lemma Holds.slope (hx : a.Holds x) (hX : b.Holds X) (hz : c.Holds z) (hZ : d.Holds Z)
    (hc : slopeCheck a c = true) : (slopeRange a b c d).Holds (coSlope x X z Z) := by
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ht := hx.rate hz hc.1.1.1
  have hr := hc.1.1.1
  rw [rateCheck,Bool.and_eq_true] at hr
  have h₁ := hr.2
  exact (((ht.mul hx).mul hX).div hx.deficit hc.1.2).sub
    (hZ.div ((hx.deficit.root h₁).mul (hz.deficit.root hc.1.1.2)) hc.2)

end PachSelection.Orthant.Disphenoid.Band
