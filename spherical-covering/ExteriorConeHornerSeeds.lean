module

public import ExteriorConeHorner
public import ExteriorConeHermite

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Horner
open Set Diagonal

variable {s : Strip} {n m j : ℕ} {K T x : ℝ}
local notation "I" => Icc (-2.25:ℝ) 3.25

def toHermite (p : ℝ × ℝ × ℝ) : Hermite := ⟨p.1, p.2.1, p.2.2⟩

def M (n : ℕ) (a x : ℝ) := toHermite (eval a x (C14.coef n 0 0) 362)

def N (n : ℕ) (a x : ℝ) := toHermite (eval a x (C14.coef n 1 0) 362)

def G (n : ℕ) (a x : ℝ) := toHermite (eval a x (fun i => (Gcoef (C14.invDim n) i : ℝ)) 362)

def Close (p q : Hermite) : Prop :=
  |p.v-q.v| ≤ 1/10^24 ∧ |p.b-q.b| ≤ 1/10^24 ∧ |p.d-q.d| ≤ 1/10^24

private lemma axis_mem (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) : axis n K T ∈ I := by
  obtain ⟨hb,hb'⟩ := Axis.speed_bounds hs
  exact ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
    (mul_le_of_le_one_right hb hT.2).trans (hb'.trans (by cases s <;> norm_num [Axis.cut]))⟩

/-- Read the value and first difference at the repeated node, but the
second difference at the evaluation point, without a separation factor. -/
private lemma of_uniform {a : ℝ} {f p : ℝ → ℝ} (ha : a ∈ I) (hx : x ∈ I)
    (h : ∀ y ∈ I, |f y - p y| ≤ 1/10^24 ∧ |diffAt a f y - diffAt a p y| ≤ 1/10^24 ∧
      |diffAt a (diffAt a f) y - diffAt a (diffAt a p) y| ≤ 1/10^24) :
    Close (hermite a x f) (hermite a x p) := by
  refine ⟨(h a ha).1, ?_, (h x hx).2.2⟩
  simpa only [hermite, diffAt, ↓reduceIte] using (h a ha).2.1

theorem moment_error (hs : s.Covers n K) (hm : m ≤ 25) (hj : j ≤ m)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) (hne : x ≠ axis n K T) :
    Close (hermite (axis n K T) x (fun y => moment n y m j))
      (toHermite (eval (axis n K T) x (C14.coef n m j) 362)) := by
  rw [series_eq hne]
  exact of_uniform (f := fun y => moment n y m j) (p := C14.series n m j 362)
    (axis_mem hs hT) hx (fun _ hy => MomentModel.uniform hs hm hj hT hy)

theorem M_error (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I)
    (hne : x ≠ axis n K T) :
    Close (hermite (axis n K T) x (angularM n)) (M n (axis n K T) x) := by
  rw [← funext (Diagonal.base n)]
  exact moment_error hs (by decide : 0 ≤ 25) le_rfl hT hx hne

theorem N_error (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I)
    (hne : x ≠ axis n K T) :
    Close (hermite (axis n K T) x (angularN n)) (N n (axis n K T) x) := by
  rw [← funext (Diagonal.retained n)]
  exact moment_error hs (by decide : 1 ≤ 25) (Nat.zero_le 1) hT hx hne

theorem G_error (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I)
    (hne : x ≠ axis n K T) :
    Close (hermite (axis n K T) x (angularG₀ n)) (G n (axis n K T) x) := by
  rw [G,Gseries_eq hne]
  exact of_uniform (f := angularG₀ n) (p := Gseries n 362)
    (axis_mem hs hT) hx (fun _ hy => GuideModel.uniform hs hT hy)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Horner
