module

public import FaceStarBoxes

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Disphenoid Disphenoid.Band Real

/-- The model parameters. Writing the first two angles as `acos (±sin θ)`
keeps the enclosures on the same certified inverse-trig branch. -/
structure Model where
  M : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def model (M w : ℝ) : Model :=
  let z := w*√((1-M)/((1+M)*(1-w^2)))
  ⟨M,w,arccos (-z),arccos z,arccos ((M-w^2)/(1-w^2))⟩

def Model.den (P : Model) := 1-2*P.w^2/(1+P.M)

def Model.q (P : Model) (x y z : ℝ) :=
  (x+y)^2/(2*(1-P.M))+(x-y)^2/(2*(1+P.M))+(z+P.w*(x-y)/(1+P.M))^2/P.den

structure Contains (D : Box) (P : Model) : Prop where
  M : D.m.Holds P.M
  w : D.w.Holds P.w
  a : D.a.Holds P.a
  b : D.b.Holds P.b
  c : D.c.Holds P.c

lemma bounds_contains {m w : Band} {x y : ℝ} (hm : m.Holds x) (hw : w.Holds y)
    (hc : chartCheck m w = true) : Contains (bounds m w) (model x y) := by
  simp only [chartCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hd,he⟩,hr⟩,ha⟩,hb⟩,hh⟩ := hc
  have h := holds_pt 1
  rw [Rat.cast_one] at h
  have hk := h.sub hw.sq
  have ht := hw.mul (((h.sub hm).div ((h.add hm).mul hk) he).root hr)
  exact ⟨hm,hw,ht.neg.acos ha,ht.acos hb,((hm.sub hw.sq).div hk hd).acos hh⟩

structure Good (D : Box) : Prop where
  d₁ : 0 < D.den₁.lo
  d₂ : 0 < D.den₂.lo
  plus : 0 < (pt 1+D.m).lo
  d₃ : 0 < D.den₃.lo
  a : 0 < D.a.lo
  b : 0 < D.b.lo
  c : 0 < D.c.lo

variable {D : Box} {P : Model}

lemma good_of_regular (h : D.regular = true) : Good D := by
  unfold Box.regular at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

lemma Contains.den (h : Contains D P) (hg : Good D) : D.den₃.Holds P.den := by
  have h₁ : (pt 1).Holds 1 := by norm_num [Holds,pt]
  have h₂ : (pt 2).Holds 2 := by norm_num [Holds,pt]
  exact h₁.sub ((h₂.mul h.w.sq).div (h₁.add h.M) hg.plus)

lemma Contains.q_bound (h : Contains D P) (hg : Good D) {X Y Z : Band} {x y z : ℝ}
    (hx : X.Holds x) (hy : Y.Holds y) (hz : Z.Holds z) : P.q x y z ≤ D.variance X Y Z := by
  have h₁ : (pt 1).Holds 1 := by norm_num [Holds,pt]
  have h₂ : (pt 2).Holds 2 := by norm_num [Holds,pt]
  have hp := h₁.add h.M
  have hu := (hx.add hy).sq.div (h₂.mul (h₁.sub h.M)) hg.d₁
  have hv := (hx.sub hy).sq.div (h₂.mul hp) hg.d₂
  have hw := (hz.add ((h.w.mul (hx.sub hy)).div hp hg.plus)).sq.div (h.den hg) hg.d₃
  exact ((hu.add hv).add hw).2

end PachSelection.Orthant.Star
