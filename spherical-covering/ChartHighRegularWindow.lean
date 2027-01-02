module

public import ChartMiddleCoupledRows

@[expose] public section
namespace SphericalCovering.ChartHighRegularWindow
open ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor ChartMiddle
open ChartMiddle.Cost ChartHighQuotient ChartQuotient
open ChartMiddle.Regular (At Shape)

structure Bounds where
  E : Bool → Box
  L : Bool → Box
  cubes : Bool → Pattern → Box

structure Bounds.Enclosed (b : Bounds) (n : ℕ) (u : ℝ) (F : Base) : Prop where
  orbit : ∀ (j : Bool) (w : Fin 4 ↪ Fin n),
    At (b.E j) (eValue (regular F u j) w) ∧ At (b.L j) (lValue (regular F u j) w)
  raw : ∀ (j : Bool) (v : Fin n → ℕ) (p : Pattern), p.SortedGE → Shape v p → p.sum = 6 →
    At (b.cubes j p) (regular F u j v)

def Bounds.Inputs (b : Bounds) (n : ℕ) (lo hi : ℝ) :=
  ∀ u ∈ Set.Icc lo hi, Certified (b.Enclosed n u)

/-- A single table of scaled Gaussian moments. `center` and `width` refer to
correlation, so the corresponding parameter interval has radius `(n-1)*width`. -/
structure Window where
  n : ℕ
  center : ℚ
  width : ℚ
  dyad : ℕ → Bool → Pattern → Coupled.Dyad
  bounds : Bounds

namespace Window
open Coupled

variable (s : Window)

def bank : Bank := fun m j p => (s.dyad m j p).model
noncomputable def table : Table := fun m j p => (s.dyad m j p).ball

def affine := Model.affine (rat s.center) (rat s.width)
noncomputable def offBall := Ball.affine s.center s.width

lemma table_fits : Coupled.Fits s.bank s.table := fun m j p => (s.dyad m j p).fits
lemma off_fits : s.affine.Fits s.offBall := Model.affine_at (rat_at _) (rat_at _)

/-- Split the kernel replay by parity chamber and distance to the top. -/
def pivots (j : Bool) (t : ℕ) :=
  let m := s.n-t-1
  (Regular.patterns (6-t)).all fun p =>
    if Active s.n (m+1) p ∧ p.SortedGE then
      p.dedup.all fun e =>
        Compute.close (Compute.num s.bank s.affine m j p e) (Compute.den s.affine m)
          (s.bank (m+1) j p)
    else true

def test (a b : Model) (I : Box) :=
  ChartHighQuotient.check a b (rat ((I.lo+I.hi)/2)) (rat I.lo) (rat I.hi)

def ratios (j : Bool) :=
  let d := s.bank s.n j []
  test (Compute.E s.bank s.n j) d (s.bounds.E j) &&
  test (Compute.L s.bank s.n j) d (s.bounds.L j) &&
  (Regular.patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then test (s.bank s.n j p) d (s.bounds.cubes j p) else true

structure Verified : Prop where
  pivots : ∀ j, (List.range 6).all (s.pivots j) = true
  ratios : ∀ j, s.ratios j = true

noncomputable def atZ (z : ℝ) := (s.center:ℝ)+s.width*z

def Ledger : Prop := ∀ z : ℝ, |z| ≤ 1 →
  Certified fun F => ∃ c : ℝ, Seed s.n s.table F z (s.atZ z) c

def covers (lo hi : ℚ) := decide (6 ≤ s.n ∧ 0 < s.width ∧ 0 ≤ s.center-s.width ∧
    s.center+s.width < 1 ∧ 1+(s.n-1:ℚ)*(s.center-s.width) ≤ lo ∧
    hi ≤ 1+(s.n-1:ℚ)*(s.center+s.width))

variable {s}

lemma Verified.checked (h : s.Verified) : Checked s.n s.table s.offBall := by
  apply Compute.checked s.table_fits s.off_fits
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  apply List.all_eq_true.mpr
  intro p hp
  split
  · rename_i he
    apply List.all_eq_true.mpr
    intro j _
    have hh := List.all_eq_true.mp (h.pivots j) _ ht
    have hh' := List.all_eq_true.mp hh _ hp
    rw [ite_eq_left he] at hh'
    exact hh'
  · rfl

private lemma test_sound {a b : Model} {A B : Ball} {I : Box}
    (ha : a.Fits A) (hb : b.Fits B) (ht : test a b I = true) :
    (Ratio.mk A B).Checks I.real (-1) 1 :=
  checks ha hb (rat_at ((I.lo+I.hi)/2)) (rat_at I.lo) (rat_at I.hi) ht

lemma Verified.positive (h : s.Verified) (j : Bool) :
    0 < (s.table s.n j []).lower ((-1+1)/2) ((1- -1)/2) := by
  have e := h.ratios j
  simp only [Window.ratios,Bool.and_eq_true] at e
  have hh := e.1.1
  simp only [test,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hp : 0 < (s.bank s.n j []).lower.span.lo :=
    div_pos (sub_pos.mpr (by exact_mod_cast hh.1.1)) JetBall.pos
  exact hp.trans_le (JetBall.has_iff.mp (s.table_fits s.n j []).lower).1

lemma Verified.enclosed {z a u c : ℝ} {F : Base} (hv : s.Verified)
    (h : Context s.table s.offBall F s.n a u z c) : s.bounds.Enclosed s.n u F := by
  constructor
  · intro j w
    have hh := hv.ratios j
    simp only [Window.ratios,Bool.and_eq_true] at hh
    obtain ⟨he,hl⟩ := h.orbit j w
    exact ⟨(test_sound (Compute.E_fits s.table_fits _ j) (s.table_fits ..) hh.1.1).mem h.unit he,
      (test_sound (Compute.L_fits s.table_fits _ j) (s.table_fits ..) hh.1.2).mem h.unit hl⟩
  intro j v p hp hs ht
  have hh := hv.ratios j
  simp only [Window.ratios,Bool.and_eq_true] at hh
  have hc := List.all_eq_true.mp hh.2 p (Regular.patterns_mem hs.positive ht.le)
  rw [ite_eq_left ⟨ht,hp⟩] at hc
  exact (test_sound (s.table_fits _ j p) (s.table_fits ..) hc).mem h.unit (h.raw j hs hp (Or.inr ht))

theorem inputs {lo hi : ℚ} (hv : s.Verified) (hs : s.Ledger) (hc : s.covers lo hi = true) :
    s.bounds.Inputs s.n lo hi := by
  intro u hu
  obtain ⟨hn,hw,hl,hr,hlo,hhi⟩ := of_decide_eq_true hc
  have hd : 0 < (s.n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s.n by omega))
  have hwr : 0 < (s.width:ℝ) := Rat.cast_pos.mpr hw
  have h₀ := (Rat.cast_mono (K := ℝ) hlo).trans hu.1
  have h₁ := hu.2.trans (Rat.cast_mono (K := ℝ) hhi)
  have hl' := Rat.cast_nonneg (K := ℝ) |>.mpr hl
  have hr' := Rat.cast_lt (K := ℝ) |>.mpr hr
  push_cast at h₀ h₁ hl' hr'
  let z := ((u-1)/((s.n:ℝ)-1)-s.center)/s.width
  have he : s.atZ z = (u-1)/((s.n:ℝ)-1) := by
    unfold atZ z
    rw [mul_div_cancel₀ _ hwr.ne',add_sub_cancel]
  have hleft : (s.center:ℝ)-s.width ≤ (u-1)/((s.n:ℝ)-1) := by
    rw [le_div_iff₀ hd]; linarith only [h₀]
  have hright : (u-1)/((s.n:ℝ)-1) ≤ s.center+s.width := by
    rw [div_le_iff₀ hd]; linarith only [h₁]
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_le,le_div_iff₀ hwr,div_le_iff₀ hwr]
    constructor <;> linarith only [hleft,hright]
  obtain ⟨es,hev,hf⟩ := hs z hz
  refine ⟨es,hev,fun F hF => ?_⟩
  obtain ⟨c,hseed⟩ := hf F hF
  refine hv.enclosed (a := s.atZ z) (z := z) (c := c)
    ⟨hv.checked,hn,hz,Ball.affine_has _ _ _,?_,?_,hseed,?_,hv.positive⟩
  · rw [he]; exact hl'.trans hleft
  · rw [he]; exact hright.trans_lt hr'
  rw [he,mul_div_cancel₀ _ hd.ne',add_sub_cancel]

end Window
end SphericalCovering.ChartHighRegularWindow
