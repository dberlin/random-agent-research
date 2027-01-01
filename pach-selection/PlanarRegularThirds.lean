module

public import PlanarArcs
public import PlanarThirds

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set

/-- Three consecutive intervals of one full turn. The middle interval is
allowed to have length greater than `π`. -/
def ThreeAt (μ : Measure Plane) (p : Plane) (a b c : ℝ) :=
  1/3 ≤ μ.real (sector p a b) ∧ 1/3 ≤ μ.real (sector p b c) ∧
    1/3 ≤ μ.real (sector p c (a+2*π))

structure Fan (μ ν : Measure Plane) (p : Plane) (a b c : ℝ) : Prop where
  ab : a ≤ b
  bc : b ≤ c
  ca : c ≤ a+2*π
  left : ThreeAt μ p a b c
  right : ThreeAt ν p (a+π) (b+π) (c+π)

variable {μ ν : Measure Plane} {p : Plane} {a b c : ℝ}

lemma ThreeAt.shift (h : ThreeAt μ p a b c) (k : ℤ) :
    ThreeAt μ p (a+k*(2*π)) (b+k*(2*π)) (c+k*(2*π)) := by
  rw [ThreeAt,add_right_comm a (k*(2*π)),sector_period,sector_period,sector_period]
  exact h

lemma Fan.shift (h : Fan μ ν p a b c) (k : ℤ) :
    Fan μ ν p (a+k*(2*π)) (b+k*(2*π)) (c+k*(2*π)) := by
  refine ⟨by linarith only [h.ab],by linarith only [h.bc],by linarith only [h.ca],h.left.shift k,?_⟩
  rw [add_right_comm a,add_right_comm b,add_right_comm c]
  exact h.right.shift k

def threeLift (a b c : ℝ) (i : ℤ) :=
  (if i%3 = 0 then a else if i%3 = 1 then b else c) + ((i/3:ℤ):ℝ)*(2*π)

lemma threeLift_period (a b c : ℝ) (i : ℤ) : threeLift a b c (i+3) = threeLift a b c i+2*π := by
  unfold threeLift
  rw [show (i+3)%3 = i%3 by omega,show (i+3)/3 = i/3+1 by omega]
  push_cast; ring

lemma Fan.thirds (h : Fan μ ν p a b c) : Thirds μ ν p (threeLift a b c) := by
  let θ := threeLift a b c
  have h₀ (i : ℤ) : θ i ≤ θ (i+1) ∧ 1/3 ≤ μ.real (sector p (θ i) (θ (i+1))) ∧
      1/3 ≤ ν.real (sector p (θ i+π) (θ (i+1)+π)) := by
    have hh := h.shift (i/3)
    have hrep : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
    unfold θ threeLift
    rcases hrep with e | e | e
    · rw [e,show (i+1)%3 = 1 by omega,show (i+1)/3 = i/3 by omega]
      norm_num
      exact ⟨h.ab,hh.left.1,hh.right.1⟩
    · rw [e,show (i+1)%3 = 2 by omega,show (i+1)/3 = i/3 by omega]
      norm_num
      exact ⟨h.bc,hh.left.2.1,hh.right.2.1⟩
    · rw [e,show (i+1)%3 = 0 by omega,show (i+1)/3 = i/3+1 by omega]
      simp only [ite_true,ite_eq_right (by decide : (2:ℤ) ≠ 0),ite_eq_right (by decide : (2:ℤ) ≠ 1)]
      rw [show a+((i/3+1:ℤ):ℝ)*(2*π) = a+((i/3:ℤ):ℝ)*(2*π)+2*π by push_cast; ring,
        add_right_comm (a+((i/3:ℤ):ℝ)*(2*π)) (2*π)]
      exact ⟨hh.ca,hh.left.2.2,hh.right.2.2⟩
  exact ⟨threeLift_period a b c,fun i => (h₀ i).1,fun i => (h₀ i).2.1,fun i => (h₀ i).2.2⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma CutData.fan (H : RegularLaw μ) (K : RegularLaw ν) {θ h t u v : ℝ}
    (d : CutData μ ν θ h t u v) : Fan μ ν (point θ h t) θ (θ+u) (θ+2*π-v) := by
  have hturn : upper ν (θ+π+π) (-(-h)) - leftMass ν (θ+π+π) (-(-h)) (-(-t)) (π-v) = 1/3 := by
    rw [neg_neg,neg_neg,show θ+π+π = θ+2*π by ring]
    have he (x : Plane) : height (θ+2*π) x = height θ x := by simp [height]
    have he' (x : Plane) : height (θ+2*π+(π-v)) x = height (θ+(π-v)) x := by
      rw [add_right_comm]; simp [height]
    simp only [upper,leftMass,wedge,he,he']
    exact d.oppLast
  have hr := three_arcs K d.hu d.hv d.opp hturn
  rw [point_opposite,show θ+π+u = θ+u+π by ring,show θ+π+2*π-v = θ+2*π-v+π by ring] at hr
  exact ⟨by linarith only [d.hu.1],by linarith only [d.hu.2,d.hv.2],by linarith only [d.hv.1],
    three_arcs H d.hu d.hv d.first d.last,hr⟩

/-- A bounded choice of all three lifted angles, suitable for a compact
limit. Only the first two laws occur in this construction. -/
theorem regular_fan (H : RegularLaw μ) (K : RegularLaw ν) :
    ∃ p a b c, a ∈ Icc (0:ℝ) (2*π) ∧ Fan μ ν p a b c := by
  obtain ⟨θ,h,t,u,v,d⟩ := opposite_cuts H K
  obtain ⟨k,hk⟩ := lift_level 0 θ
  rw [zero_add] at hk
  exact ⟨_,_,_,_,⟨hk.1.le,hk.2⟩,(d.fan H K).shift k⟩

theorem regular_menu (H : RegularLaw μ) (K : RegularLaw ν) : ∃ p, MenuAt μ ν p := by
  obtain ⟨p,a,b,c,_,hf⟩ := regular_fan H K
  exact ⟨p,hf.thirds.menu⟩

end PachSelection.OppositeThirds
