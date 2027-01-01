module

public import FaceMatchingBox
public import FaceMatchingCells

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Finset Real Disphenoid

variable {s a A b B c C u v t : ℝ}

abbrev Node (s a A b B c C v : ℝ) :=
  Box s (clip a A v) (clip A a v) (clip b B v) (clip B b v) (clip c C v) (clip C c v)

lemma Box.node (p : Box s a A b B c C) (hv : 0 ≤ v) (hv' : v ≤ 0.510) : Node s a A b B c C v := by
  have hg (x y : ℝ) : |clip x y v-clip y x v| ≤ 0.510 := by
    have h₁ : -v ≤ max (-v) (min v (x-y)) := le_max_left _ _
    have h₂ : max (-v) (min v (x-y)) ≤ v := max_le (by linarith) (min_le_left _ _)
    have he := clip_sum (a := x) (A := y) hv
    unfold clip at he ⊢
    rw [abs_le]; constructor <;> linarith only [he,h₁,h₂,hv']
  have hs₁ := clip_sum (a := a) (A := A) hv
  have hs₂ := clip_sum (a := b) (A := B) hv
  have hs₃ := clip_sum (a := c) (A := C) hv
  exact ⟨p.lower,p.upper,by linarith only [p.sum,hs₁,hs₂,hs₃],
    clip_cap hv p.ea p.eA,clip_cap hv p.eA p.ea,clip_cap hv p.eb p.eB,clip_cap hv p.eB p.eb,
    clip_cap hv p.ec p.eC,clip_cap hv p.eC p.ec,hg a A,hg b B,hg c C⟩

lemma Box.interpolate (p : Box s a A b B c C) (hu : 0 ≤ u) (hv : v ≤ 0.510) (huv : u ≤ v)
    (pa : Piece u v |a-A|) (pb : Piece u v |b-B|) (pc : Piece u v |c-C|)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Box s (interpolated a A v u t) (interpolated A a v u t) (interpolated b B v u t)
      (interpolated B b v u t) (interpolated c C v u t) (interpolated C c v u t) := by
  have cap {x y : ℝ} (hx : x ≤ 6.16*s) (hy : y ≤ 6.16*s) : interpolated x y v u t ≤ 6.16*s := by
    unfold interpolated mix
    linarith only [mul_le_mul_of_nonneg_left (clip_cap hu hx hy) ht.1.le,
      mul_le_mul_of_nonneg_left (clip_cap (hu.trans huv) hx hy) (sub_nonneg.mpr ht.2.le)]
  have he (x y : ℝ) : interpolated x y v u t+interpolated y x v u t = x+y := by
    unfold interpolated mix
    linarith only [congrArg (fun z => z*t) (clip_sum (a := x) (A := y) hu),
      congrArg (fun z => z*(1-t)) (clip_sum (a := x) (A := y) (hu.trans huv))]
  have hm := (mix_between ht huv).2.trans hv
  exact ⟨p.lower,p.upper,by linarith only [p.sum,he a A,he b B,he c C],cap p.ea p.eA,cap p.eA p.ea,
    cap p.eb p.eB,cap p.eB p.eb,cap p.ec p.eC,cap p.eC p.ec,(interpolated_gap hu huv pa ht).trans hm,
    (interpolated_gap hu huv pb ht).trans hm,(interpolated_gap hu huv pc ht).trans hm⟩

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {i j k l : ι} {M P Q : ArrayOn ι}

lemma quad_swap (h : Quad I i j k l) : Quad I k l i j := by
  refine ⟨h.hlk.symm,h.hki.symm,h.hli.symm,by simp [h.hkj.symm,h.hlj.symm,h.hij.symm],?_⟩
  rw [h.eq]; ext; simp; tauto

omit [DecidableEq ι] in
lemma Edges.rotate (h : Edges M i j k l a A b B c C) : Edges M i k l j b B c C a A :=
  ⟨h.symm,h.diag,h.ik,(h.symm l j).trans h.jl,h.il,(h.symm k j).trans h.jk,h.ij,h.kl⟩

def DeltaTest : Prop := ∀ s a A b B c C : ℝ, Box s a A b B c C → 0 < delta a A b B c C

lemma compare_factors (hd : DeltaTest) (ht : NegativeTest) (h : Quad I i j k l) (p : Box s a A b B c C)
    (e : Edges M i j k l a A b B c C) (hp : Positive I M) (ha : 0 < a-A)
    (hb : |b-B| ≤ a-A) (hc : |c-C| ≤ a-A) : factor I M k l ≤ factor I M i j := by
  have hδ := hd _ _ _ _ _ _ _ p
  rw [factor_arctan h e hp hδ,factor_arctan (quad_swap h) e.swap hp (hd _ _ _ _ _ _ _ p.swap),delta_swap]
  exact mul_le_mul_of_nonneg_left (box_rate ht p ha hb hc hδ).le (by positivity)

abbrev Clipped (M : ArrayOn ι) (i j k l : ι) (a A b B c C v : ℝ) :=
  Edges M i j k l (clip a A v) (clip A a v) (clip b B v) (clip B b v) (clip c C v) (clip C c v)

omit [DecidableEq ι] in
lemma interpolated_edges (p : Clipped P i j k l a A b B c C v)
    (q : Clipped Q i j k l a A b B c C u) (t : ℝ) :
    Edges (segment P Q t) i j k l (interpolated a A v u t) (interpolated A a v u t)
      (interpolated b B v u t) (interpolated B b v u t) (interpolated c C v u t) (interpolated C c v u t) := by
  constructor
  · intro x y; rw [segment,segment,p.symm x y,q.symm x y]
  · intro x; rw [segment,p.diag,q.diag]; ring
  · rw [segment,p.ij,q.ij,interpolated,mix]; ring
  · rw [segment,p.kl,q.kl,interpolated,mix]; ring
  · rw [segment,p.ik,q.ik,interpolated,mix]; ring
  · rw [segment,p.jl,q.jl,interpolated,mix]; ring
  · rw [segment,p.il,q.il,interpolated,mix]; ring
  · rw [segment,p.jk,q.jk,interpolated,mix]; ring

lemma clip_pair (hd : DeltaTest) (ht : NegativeTest) (h : Quad I i j k l) (p : Box s a A b B c C)
    (hu : 0 ≤ u) (hv : v ≤ 0.510) (huv : u < v) (pa : Piece u v |a-A|) (pb : Piece u v |b-B|)
    (pc : Piece u v |c-C|) (he : t ∈ Set.Ioo (0:ℝ) 1) (hp : Positive I M)
    (e : Edges M i j k l (interpolated a A v u t) (interpolated A a v u t)
      (interpolated b B v u t) (interpolated B b v u t) (interpolated c C v u t) (interpolated C c v u t)) :
    0 ≤ (clip a A v-clip a A u)*factor I M i j+(clip A a v-clip A a u)*factor I M k l := by
  have h₀ : 0 < mix v u t := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr he.2) (hu.trans_lt huv)) (mul_nonneg he.1.le hu)
  have h₁ := interpolated_gap hu huv.le pb he
  have h₂ := interpolated_gap hu huv.le pc he
  have hb := p.interpolate hu hv huv.le pa pb pc he
  apply clip_contribution hu huv.le pa t
  · intro hh
    exact compare_factors hd ht h hb e hp (h₀.trans_eq hh.symm) (h₁.trans_eq hh.symm) (h₂.trans_eq hh.symm)
  · intro hh
    exact compare_factors hd ht (quad_swap h) hb.swap e.swap hp (h₀.trans_eq hh.symm)
      (h₁.trans_eq hh.symm) ((abs_sub_comm _ _).trans_le (h₂.trans_eq hh.symm))

end PachSelection.Orthant.Matching
