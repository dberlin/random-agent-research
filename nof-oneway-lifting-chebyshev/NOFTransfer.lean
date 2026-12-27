module

public import NOFPoly

@[expose] public section
noncomputable section
open Finset
namespace NOF

structure Measure (Z : Type) [Fintype Z] where
  p : Z → ℝ
  pos : ∀ z, 0 ≤ p z

namespace Measure
variable {Z Y : Type} [Fintype Z] [Fintype Y]

def E (d : Measure Z) (f : Z → ℝ) := ∑ z, d.p z * f z

def base (d : Law Z) : Measure Z := ⟨d.p,d.pos⟩

def tilt (d : Law Z) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) : Measure Z :=
  ⟨fun z => d.p z * w z,fun z => mul_nonneg (d.pos z) (hw z)⟩

theorem tilted (d : Law Z) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (f : Z → ℝ) :
    (tilt d w hw).E f = d.E (fun z => w z * f z) := by simp only [E,tilt,Law.E,mul_assoc]

theorem mono (d : Measure Z) {f g : Z → ℝ} (h : ∀ z, f z ≤ g z) : d.E f ≤ d.E g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (d.pos z)

theorem scale (d : Measure Z) (a : ℝ) (f : Z → ℝ) :
    d.E (fun z => a * f z) = a * d.E f := by simp only [E,mul_sum,mul_left_comm]

theorem add (d : Measure Z) (f g : Z → ℝ) :
    d.E (fun z => f z + g z) = d.E f + d.E g := by simp only [E,mul_add,sum_add_distrib]

theorem const (d : Measure Z) (a : ℝ) :
    d.E (fun _ => a) = a * d.E (fun _ => 1) := by simpa using d.scale a (fun _ => 1)

theorem sumE (d : Measure Z) (f : Z → Y → ℝ) :
    d.E (fun z => ∑ y, f z y) = ∑ y, d.E fun z => f z y := by
  simp only [E,mul_sum]; rw [sum_comm]

end Measure

variable {k L : ℕ} {A Y : Type} [Fintype A] [Fintype Y]
variable {d e : Measure (Board k A)} {D V : ℝ}
variable {C : Y → Board k A → ℝ} {u v : Board k A → ℝ}

def Mix (C : Y → Board k A → ℝ) (u : Board k A → ℝ) :=
  ∃ w : Y → ℝ, (∀ y, 0 ≤ w y) ∧ (∑ y, w y) ≤ 1 ∧ ∀ z, u z = ∑ y, w y * C y z

def Stable (d e : Measure (Board k A)) (D : ℝ) (u : Board k A → ℝ) :=
  ∀ T : Board k A → ℝ, Cylinder T → |e.E (fun z => T z * u z) - d.E (fun z => T z * u z)| ≤ D

theorem Stable.drop (h : Stable d e D u) : |e.E u - d.E u| ≤ D := by
  simpa using h (fun _ => 1) cylinder_one

theorem Stable.step (h : Stable d e D u) (hd : 0 ≤ D) (hc : ∀ y, Cylinder (C y)) (hv : Mix C v) :
    Stable d e D (fun z => v z * u z) := by
  obtain ⟨w,hw,ht,he⟩ := hv
  intro T hT
  have eq (m : Measure (Board k A)) : m.E (fun z => T z * (v z * u z)) =
      ∑ y, w y * m.E (fun z => T z * C y z * u z) := by
    simp only [he, sum_mul, mul_sum, Measure.sumE, ← Measure.scale]
    apply sum_congr rfl; intro i _; congr 1; funext z; ring
  rw [eq,eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_of_le_one_left hd ht)
  rw [sum_mul]
  apply sum_le_sum; intro y _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw y)]
  exact mul_le_mul_of_nonneg_left (h _ (hT.mul (hc y))) (hw y)

theorem Stable.powers (h : Stable d e D u) (hd : 0 ≤ D) (hc : ∀ y, Cylinder (C y)) (hv : Mix C v)
    (n : ℕ) : Stable d e D (fun z => v z ^ n * u z) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp only [pow_succ',mul_assoc]; exact ih.step hd hc hv

theorem Stable.polynomial (h : Stable d e D (fun _ => 1)) (hd : 0 ≤ D)
    (hc : ∀ y, Cylinder (C y)) (hu : Mix C u) (hv : Mix C v) {n : ℕ} {b : ℝ} {F : ℝ → ℝ → ℝ}
    (p : Rep n b F) :
    |e.E (fun z => F (u z) (v z)) - d.E (fun z => F (u z) (v z))| ≤ b * D := by
  induction p with
  | atom i j => simpa using (((h.powers hd hc hv j).powers hd hc hu i).drop)
  | add _ _ ih ig =>
    simp only [Measure.add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih ig)
  | scale t _ ih =>
    simp only [Measure.scale,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg t)
  | mono _ _ ha ih => exact ih.trans (mul_le_mul_of_nonneg_right ha hd)

structure Parameters (V D : ℝ) (L : ℕ) : Prop where
  one : 1 ≤ V
  nn : 0 ≤ D
  small : D ≤ 1/80
  bracket : (1 + 4 * β^(4*L) + 1/32)/2 * D + 132 * delta L ^ 2 * (1 + D/2) ≤ 1/(12*V)

theorem error_once (m : Measure (Board k A)) (L : ℕ)
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (ha : ∀ z, u z + v z ≤ 1) :
    abs (m.E (fun z => Q L (u z) (v z)) - m.E (fun z => |u z - v z|)) ≤
      1/32 * m.E (fun z => u z + v z) + 132 * delta L ^ 2 * m.E (fun _ => 1) := by
  have hx (z) := abs_le.mp (Q_shift L (hu z) (hv z) (ha z) (by norm_num : (0:ℝ)<1/32))
  norm_num at hx
  rw [abs_le]
  constructor
  · have h := m.mono (f := fun z => |u z - v z|) (g := fun z => Q L (u z) (v z) +
        (1/32 * (u z + v z) + 132 * delta L ^ 2)) (fun z => by linarith [(hx z).1])
    rw [Measure.add,Measure.add,Measure.scale,Measure.const] at h
    linarith
  · have h := m.mono (f := fun z => Q L (u z) (v z)) (g := fun z => |u z - v z| +
        (1/32 * (u z + v z) + 132 * delta L ^ 2)) (fun z => by linarith [(hx z).2])
    rw [Measure.add,Measure.add,Measure.scale,Measure.const] at h
    linarith

theorem mean_max (m : Measure (Board k A)) (u v : Board k A → ℝ) :
    2 * m.E (fun z => max (u z) (v z)) = m.E (fun z => u z + v z) + m.E (fun z => |u z - v z|) := by
  rw [← Measure.scale,← Measure.add]
  congr 1; funext z; rw [max_def]; split
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

/-- The error linear in the selected mass appears with precisely the
coefficient subtracted in the dual shift. -/
theorem transfer_max (p : Parameters V D L) (h : Stable d e D (fun _ => 1))
    (hd : d.E (fun _ => 1) = 1) (hc : ∀ y, Cylinder (C y))
    (mu : Mix C u) (mv : Mix C v) (ma : Mix C (fun z => u z + v z))
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (ha : ∀ z, u z + v z ≤ 1) :
    e.E (fun z => max (u z) (v z)) ≤ d.E (fun z => max (u z) (v z)) +
      1/32 * d.E (fun z => u z + v z) + 1/(12*V) := by
  obtain ⟨G,hg,eq⟩ := Q_rep L
  have hq := le_of_abs_le (h.polynomial p.nn hc mu mv hg)
  simp only [eq _ _ (hu _) (hv _)] at hq
  have hmass := le_of_abs_le h.drop
  rw [hd] at hmass
  have he := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 132 * delta L ^ 2)
  have hr := le_of_abs_le (h.step p.nn hc ma).drop
  simp only [mul_one] at hr
  have h₁ := (abs_le.mp (error_once e L hu hv ha)).1
  have h₂ := (abs_le.mp (error_once d L hu hv ha)).2
  rw [hd] at h₂
  linarith only [h₁,h₂,he,hr,hq,p.bracket,mean_max d u v,mean_max e u v]

end NOF
