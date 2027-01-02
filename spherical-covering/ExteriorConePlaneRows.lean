module

public import ExteriorConeProjectionOps
public import ExteriorConeHomogeneous

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Cone

variable {s w : ℕ}

def liftT (m : ℕ) (F : ℕ → Laurent s w) (j : ℕ) := if j ≤ m then F j else 0
def liftR (F : ℕ → Laurent s w) : ℕ → Laurent s w
  | 0 => 0
  | j+1 => F j
def unitT (j : ℕ) : Laurent s w := if j = 0 then 1 else 0
def tau : Laurent s w := affine 1 0 1 2 164
def arg : Laurent s w := affine 0 1 11 4 8
def weight : Laurent s w := rat 49 20 * tau
def index (m : ℕ) : Laurent s w := rat m 1

def pPlane (M : Laurent s w) (Q Y : ℕ → ℕ → Laurent s w) : ℕ → ℕ → Laurent s w
  | 0, j => if j = 0 then M else 0
  | m+1, j => liftT m (Q (m+1)) j + weight * liftR (Y (m+1)) j

noncomputable def pPlaneCoeff (τ : ℝ) (μ : ℝ → ℝ) (q y : ℕ → ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, j => if j = 0 then μ else fun _ => 0
  | m+1, j => fun z => padT m (fun i => q (m+1) i z) j +
      (2.45*τ) * padR (fun i => y (m+1) i z) j

def qPlane (P Q : ℕ → ℕ → Laurent s w) (m j : ℕ) : Laurent s w :=
  (1 + index m * tau) * (1 - tau * (arg * arg)) * Q (m+2) j -
    (1 - tau) * (liftT m (P m) j - weight * arg * liftR (P m) j) -
    index m * (tau * liftT m (liftT (m-1) (Q m)) j +
      weight * weight * liftR (liftR (Q m)) j -
      rat 2 1 * tau * weight * arg * liftT m (liftR (Q m)) j) -
    (weight * liftR unitT j - tau * arg * unitT j)

def yPlane (P Q Y : ℕ → ℕ → Laurent s w) (k j : ℕ) : Laurent s w :=
  (1 + (index k - 1) * tau) * (Y (k+1) j + arg * Q (k+1) j) -
    index k * weight * liftR (P (k-1)) j - unitT j

variable {u : ℂ} {τ : ℝ} {M : Laurent s w} {μ : ℝ → ℝ}
  {P Q Y : ℕ → ℕ → Laurent s w} {p q y : ℕ → ℕ → ℝ → ℝ}

private lemma repT {F : ℕ → Laurent s w} {f : ℕ → ℝ → ℝ}
    (m : ℕ) (h : ∀ j, Rep u (F j) (f j)) (j : ℕ) :
    Rep u (liftT m F j) (fun z => padT m (fun i => f i z) j) := by
  by_cases hj : j ≤ m
  · simpa only [liftT,padT,ite_eq_left hj] using h j
  · simp only [liftT,padT,ite_eq_right hj]; exact (Scalar.zero u).rep

private lemma repR {F : ℕ → Laurent s w} {f : ℕ → ℝ → ℝ}
    (h : ∀ j, Rep u (F j) (f j)) (j : ℕ) :
    Rep u (liftR F j) (fun z => padR (fun i => f i z) j) := by
  cases j with
  | zero => exact (Scalar.zero u).rep
  | succ j => exact h j

private lemma repUnit (u : ℂ) (j : ℕ) : Rep u (unitT j : Laurent s w) (fun _ => pureT j) := by
  by_cases hj : j = 0
  · simp only [unitT,pureT,ite_eq_left hj]; exact (Scalar.one u).rep
  · simp only [unitT,pureT,ite_eq_right hj]; exact (Scalar.zero u).rep

private lemma scalarIndex (u : ℂ) (m : ℕ) : Scalar u (index m : Laurent s w) (fun _ => m) := by
  simpa [index] using Scalar.rat (s := s) (w := w) u m (d := 1) (by decide)

variable (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
include hu he

private lemma scalarWeight : Scalar u (weight : Laurent s w) (fun _ => 2.45*τ) := by
  have h : Scalar u (rat 49 20 : Laurent s w) (fun _ => 2.45) := by
    convert Scalar.rat (s := s) (w := w) u 49 (d := 20) (by decide) using 1
    funext; norm_num
  exact h.mul (Scalar.tauParam hu he)

lemma pPlane_rep (hM : Rep u M μ) (hQ : ∀ i j, Rep u (Q i j) (q i j))
    (hY : ∀ i j, Rep u (Y i j) (y i j)) (m j : ℕ) :
    Rep u (pPlane M Q Y m j) (pPlaneCoeff τ μ q y m j) := by
  cases m with
  | zero =>
    by_cases hj : j = 0
    · simpa only [pPlane,pPlaneCoeff,ite_eq_left hj] using hM
    · simp only [pPlane,pPlaneCoeff,ite_eq_right hj]; exact (Scalar.zero u).rep
  | succ m =>
    exact (repT m (hQ (m+1)) j).add ((scalarWeight hu he).mul_rep (repR (hY (m+1)) j)) hu

lemma qPlane_rep (hP : ∀ i j, Rep u (P i j) (p i j)) (hQ : ∀ i j, Rep u (Q i j) (q i j))
    (m j : ℕ) : Rep u (qPlane P Q m j) (fun z =>
      qRowCoeff τ (2.45*τ) z (fun i j => p i j z) (fun i j => q i j z) m j) := by
  have ht := Scalar.tauParam (s := s) (w := w) hu he
  have hz := Scalar.zParam (s := s) (w := w) u
  have hw := scalarWeight (s := s) (w := w) hu he
  have hm := scalarIndex (s := s) (w := w) u m
  have ho := Scalar.one (s := s) (w := w) u
  have h₂ : Scalar u (rat 2 1 : Laurent s w) (fun _ => 2) := by
    simpa using Scalar.rat (s := s) (w := w) u 2 (d := 1) (by decide)
  have a := ((ho.add (hm.mul ht) hu).mul (ho.sub (ht.mul (hz.mul hz)) hu)).mul_rep (hQ (m+2) j)
  have b := (ho.sub ht hu).mul_rep ((repT m (hP m) j).sub ((hw.mul hz).mul_rep (repR (hP m) j)) hu)
  have c₁ := ht.mul_rep (repT m (repT (m-1) (hQ m)) j)
  have c₂ := (hw.mul hw).mul_rep (repR (repR (hQ m)) j)
  have c₃ := (((h₂.mul ht).mul hw).mul hz).mul_rep (repT m (repR (hQ m)) j)
  have c := hm.mul_rep ((c₁.add c₂ hu).sub c₃ hu)
  have d := (hw.mul_rep (repR (repUnit (s := s) (w := w) u) j)).sub
    ((ht.mul hz).mul_rep (repUnit u j)) hu
  simp only [qRowCoeff,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_two]
  exact ((a.sub b hu).sub c hu).sub d hu

lemma yPlane_rep (hP : ∀ i j, Rep u (P i j) (p i j)) (hQ : ∀ i j, Rep u (Q i j) (q i j))
    (hY : ∀ i j, Rep u (Y i j) (y i j)) (k j : ℕ) : Rep u (yPlane P Q Y k j) (fun z =>
      yRowCoeff τ (2.45*τ) z (fun i j => p i j z) (fun i j => q i j z) (fun i j => y i j z) k j) := by
  have ht := Scalar.tauParam (s := s) (w := w) hu he
  have hk := scalarIndex (s := s) (w := w) u k
  have ho := Scalar.one (s := s) (w := w) u
  have a := (ho.add ((hk.sub ho hu).mul ht) hu).mul_rep
    ((hY (k+1) j).add ((Scalar.zParam u).mul_rep (hQ (k+1) j)) hu)
  have b := (hk.mul (scalarWeight hu he)).mul_rep (repR (hP (k-1)) j)
  exact (a.sub b hu).sub (repUnit u j) hu

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
