module

public import ChartEarlySignedScale

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Window
open ChartMiddle ChartMiddle.Cost ChartMiddle.Coupled ChartHighQuotient ChartQuotient
open ChartGaussian ChartGaussian.Moments ChartGaussian.Inversion ChartGaussian.TestData
open ChartGaussian.Moments.Mass.Taylor
open ChartHighRegular (coord ledger)
open ChartMiddle.Regular (sub scale product)

/-- Certified quotients of coupled numerators and denominators. The numerator
is centered before its absolute error is taken. -/
def test (a b : Model) (I : Box) :=
  check a b (rat ((I.lo+I.hi)/2)) (rat I.lo) (rat I.hi)

def tests (j : Bool) :=
  let d := bank 41 j []
  test (Compute.E bank 41 j) d (E j) && test (Compute.L bank 41 j) d (L j) &&
  (Regular.patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then test (bank 41 j p) d (cubes j p) else true

set_option maxHeartbeats 8000000 in
private lemma verified (j : Bool) : tests j = true := by cases j <;> decide +kernel

private lemma test_sound {a b : Model} {A B : Ball} {I : Box}
    (ha : a.Fits A) (hb : b.Fits B) (ht : test a b I = true) :
    (Ratio.mk A B).Checks I.real (-1) 1 :=
  checks ha hb (rat_at ((I.lo+I.hi)/2)) (rat_at I.lo) (rat_at I.hi) ht

private lemma positive (j : Bool) : 0 < (table 41 j []).lower ((-1+1)/2) ((1- -1)/2) := by
  have h := verified j
  simp only [tests,Bool.and_eq_true] at h
  have hh := h.1.1
  simp only [test,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hp : 0 < (bank 41 j []).lower.span.lo :=
    div_pos (sub_pos.mpr (by exact_mod_cast hh.1.1)) JetBall.pos
  exact hp.trans_le (JetBall.has_iff.mp (fits 41 j []).lower).1

def lead (f : Bool → Box) := sub (product Regular.P (f true)) (scale (1/2) (f false))
def cubic (p : Pattern) := sub (product Regular.Q (cubes true p)) (scale (1/6) (cubes false p))

def row : Cost.Data := ⟨59/50,101/1000,57/40,14/10000,148000000000,5,lead E,lead L,cubic⟩

noncomputable section
variable {u a z c : ℝ} {F : Base}

private lemma orbit (h : Coupled.Context table aBall F 41 a u z c) (j : Bool)
    (w : Fin 4 ↪ Fin 41) :
    Regular.At (E j) (eValue (regular F u j) w) ∧ Regular.At (L j) (lValue (regular F u j) w) := by
  have hh := verified j
  simp only [tests,Bool.and_eq_true] at hh
  obtain ⟨he,hl⟩ := h.orbit j w
  exact ⟨(test_sound (Compute.E_fits fits 41 j) (fits ..) hh.1.1).mem h.unit he,
    (test_sound (Compute.L_fits fits 41 j) (fits ..) hh.1.2).mem h.unit hl⟩

private lemma raw (h : Coupled.Context table aBall F 41 a u z c) (j : Bool)
    {v : Fin 41 → ℕ} {p : Pattern} (hp : p.SortedGE) (hs : Regular.Shape v p) (ht : p.sum = 6) :
    Regular.At (cubes j p) (regular F u j v) := by
  have hh := verified j
  simp only [tests,Bool.and_eq_true] at hh
  have hc := List.all_eq_true.mp hh.2 p (Regular.patterns_mem hs.positive ht.le)
  rw [ite_eq_left ⟨ht,hp⟩] at hc
  exact (test_sound (fits 41 j p) (fits ..) hc).mem h.unit (h.raw j hs hp (Or.inr ht))

private lemma sum_six {n : ℕ} {A : Label 3 n} {p : Pattern}
    (he : (List.ofFn (powers A)).Perm (p ++ List.replicate (n-p.length) 0)) : p.sum = 6 := by
  simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using he.sum_eq.symm

private lemma blocks (h : Coupled.Context table aBall F 41 a u z c) (σ : Setoid (Slot 3)) :
    (Cost.select 41 cubic σ).Contains (tangentQ (5/2) * block (n := 41) (regular F u true) σ -
      block (n := 41) (regular F u false) σ / 6) := by
  unfold block
  split
  · next hσ =>
    let A := hσ.choose
    obtain ⟨p,hs,hp,he⟩ := Regular.to_pattern (powers A)
    have hsum := sum_six he
    have hz := Regular.shape_of_perm hp he
    have ha : Setoid.ker A = σ := hσ.choose_spec
    have eq := select_compatible 41 cubic A p hs hp he
    rw [ha] at eq
    rw [eq]
    have hh := (Regular.tangent_at.2.product (raw h true hs hz hsum)).sub
      ((raw h false hs hz hsum).scale (a := 1/6) (by norm_num))
    push_cast at hh
    rw [show ∀ x : ℝ, 1/6*x = x/6 from fun x => by ring] at hh
    exact hh
  · next hσ =>
    have he : ¬ ∃ p, represents 41 σ p := by
      rintro ⟨p,A,hA,_⟩; exact hσ ⟨A,hA⟩
    simp [Cost.select,he,Enclosure.Contains]

private lemma regular_checks (h : Coupled.Context table aBall F 41 a u z c) (w : Fin 4 ↪ Fin 41) :
    RegularChecks F ((row.choice w).input 6 row.δ) u := by
  obtain ⟨he,hl⟩ := orbit h true w
  obtain ⟨he',hl'⟩ := orbit h false w
  have h₁ := (Regular.tangent_at.1.product he).sub (he'.scale (a := 1/2) (by norm_num))
  have h₂ := (Regular.tangent_at.1.product hl).sub (hl'.scale (a := 1/2) (by norm_num))
  push_cast at h₁ h₂
  rw [show ∀ x : ℝ, 1/2*x = x/2 from fun x => by ring] at h₁ h₂
  exact ⟨h₁,h₂,blocks h⟩

private lemma coord_eq (z : ℝ) :
    coord window width z = (centerQ:ℝ) + (slopeQ:ℝ)*z := by
  have hr : 0 < (Grid.radius 365 centerQ:ℝ) :=
    Rat.cast_pos.mpr (Grid.radius_pos ⟨by decide,by decide⟩ (by decide +kernel))
  simp only [coord,window,JetBall.panel,width,Rat.cast_div]
  rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

/-- One eight-entry mass ledger suffices at every parameter, including
all drift values of the first cap cell in dimension 41. -/
theorem ledger_checks (ok : Accepted) (hu : u ∈ Set.Icc (2401/400:ℝ) 6.057) (w : Fin 4 ↪ Fin 41) :
    Certified (fun F => RegularChecks F ((row.choice w).input 6 row.δ) u) := by
  let z := (u-6.03)/0.028
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_le,le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hu.1,hu.2]
  have ht : |(width:ℝ)| < 1 := by norm_num [width,Grid.radius,centerQ,slopeQ]
  refine ledger (n := 41) (b := fun m j => table m j []) chain ⟨le_rfl,rfl⟩ hz ht ?_
    (by positivity : (0:ℝ) < 2^90) (Ball.scalar_has z _) ?_ ?_
  · intro m j
    exact div_nonneg (Nat.cast_nonneg _) JetBall.pos.le
  · intro m hm h₁ h₂ j x hx
    exact base_has hz (m := m) (by simp; omega) j hx
  · intro F hf
    rw [coord_eq] at hf
    have he : u = 1+((41:ℕ)-1:ℝ)*((centerQ:ℝ)+(slopeQ:ℝ)*z) := by
      norm_num [z,centerQ,slopeQ]; ring
    have h₀ : 0 ≤ (centerQ:ℝ)+(slopeQ:ℝ)*z := by
      norm_num [centerQ,slopeQ]; linarith only [(abs_le.mp hz).1]
    have h₁ : (centerQ:ℝ)+(slopeQ:ℝ)*z < 1 := by
      norm_num [centerQ,slopeQ]; linarith only [(abs_le.mp hz).2]
    exact regular_checks (a := (centerQ:ℝ)+(slopeQ:ℝ)*z)
      (c := 2^90*Mass.factor 41 ((centerQ:ℝ)+(slopeQ:ℝ)*z)) (z := z)
      ⟨moments ok,by decide,hz,Ball.affine_has _ _ _,h₀,h₁,hf,he,positive⟩ w

end
end SphericalCovering.ChartEarly.Signed.Window
