module

public import FaceMatchingPositive

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Disphenoid Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {i j k l : ι} {P Q : ArrayOn ι}
variable {s a A b B c C u v : ℝ}

lemma clip_compare (hd : DeltaTest) (ht : NegativeTest) (h : Quad I i j k l) (p : Box s a A b B c C)
    (hu : 0 ≤ u) (hv : v ≤ 0.510) (huv : u < v) (pa : Piece u v |a-A|) (pb : Piece u v |b-B|)
    (pc : Piece u v |c-C|) (ep : Clipped P i j k l a A b B c C v) (eq : Clipped Q i j k l a A b B c C u) :
    probability I P ≤ probability I Q := by
  have hP := box_positive hd h (p.node (hu.trans huv.le) hv) ep
  have hQ := box_positive hd h (p.node hu (huv.le.trans hv)) eq
  have he (r : ι) : P r r = Q r r := (ep.diag r).trans (eq.diag r).symm
  obtain ⟨t,he',ht'⟩ := plackett_mvt (plackett ι) hP hQ (fun r _ => he r)
  have hp := positive_segment hP hQ he'
  have hm := interpolated_edges ep eq t
  have h₁ := clip_pair hd ht h p hu hv huv pa pb pc he' hp hm
  have h₂ := clip_pair hd ht h.rotate p.rotate hu hv huv pb pc pa he' hp hm.rotate
  have h₃ := clip_pair hd ht h.rotate.rotate p.rotate.rotate hu hv huv pc pa pb he' hp hm.rotate.rotate
  rw [factor_swap (hm.symm l j)] at h₂
  have hed := edgeSum_four h.hij h.hki h.hkj h.hl h.eq ep.symm eq.symm hm.symm he
  rw [ep.ij,ep.ik,ep.il,ep.jk,ep.jl,ep.kl,eq.ij,eq.ik,eq.il,eq.jk,eq.jl,eq.kl] at hed
  have hn : 0 ≤ π*(ratio I Q-ratio I P) := by linarith only [ht',hed,h₁,h₂,h₃]
  exact le_of_mul_le_mul_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn pi_pos))
    (by positivity : 0 < (2:ℝ)^I.card)

def matrixOn (i j k l : ι) (a A b B c C : ℝ) : ArrayOn ι := fun x y =>
  if x = y then 1 else if pair i j x y then -a else if pair k l x y then -A else
    if pair i k x y then -b else if pair j l x y then -B else if pair i l x y then -c else -C

lemma matrix_edges (h : Quad I i j k l) (a A b B c C : ℝ) :
    Edges (matrixOn i j k l a A b B c C) i j k l a A b B c C := by
  constructor
  · intro x y
    have hs (r t : ι) : pair r t x y ↔ pair r t y x := by unfold pair; tauto
    simp only [matrixOn,hs,eq_comm (a := x) (b := y)]
  all_goals simp [matrixOn,pair,h.hij,h.hki,h.hkj,h.hli,h.hlj,h.hlk,h.hij.symm,h.hki.symm,
    h.hkj.symm,h.hli.symm,h.hlj.symm,h.hlk.symm]

lemma clip_zero (a A : ℝ) : clip a A 0 = (a+A)/2 := by
  rw [clip,neg_zero,max_eq_left (min_le_left _ _),add_zero]

/-- Simultaneous clipping avoids any assumption that a maximizing matrix
is interior. A split at the three absolute gaps handles all ties. -/
theorem average (hd : DeltaTest) (ht : NegativeTest) (h : Quad I i j k l) (p : Box s a A b B c C)
    (e : Edges P i j k l a A b B c C) :
    probability I P ≤ probability I (model i j k l ((a+A)/2) ((b+B)/2) ((c+C)/2)) := by
  let Q := model i j k l ((a+A)/2) ((b+B)/2) ((c+C)/2)
  have eq : Clipped Q i j k l a A b B c C 0 := by
    simp only [Clipped,clip_zero,add_comm A a,add_comm B b,add_comm C c]
    have r := model_pattern h ((a+A)/2) ((b+B)/2) ((c+C)/2)
    exact ⟨r.symm,r.diag,r.ij,r.kl,r.ik,r.jl,r.il,r.jk⟩
  let M := max |a-A| (max |b-B| |c-C|)
  have hm : M ≤ 0.510 := max_le p.da (max_le p.db p.dc)
  have ep : Clipped P i j k l a A b B c C M := by
    have h₁ : |a-A| ≤ M := le_max_left _ _
    have h₂ : |b-B| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : |c-C| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    unfold Clipped
    rw [clip_fixed h₁,clip_fixed ((abs_sub_comm A a).trans_le h₁),clip_fixed h₂,
      clip_fixed ((abs_sub_comm B b).trans_le h₂),clip_fixed h₃,clip_fixed ((abs_sub_comm C c).trans_le h₃)]
    exact e
  by_cases hz : M = 0
  · rw [hz] at ep
    have hp := box_positive hd h (p.node le_rfl (by norm_num)) ep
    have hq := box_positive hd h (p.node le_rfl (by norm_num)) eq
    obtain ⟨t,_,hh⟩ := plackett_mvt (plackett ι) hp hq (fun r _ => (ep.diag r).trans (eq.diag r).symm)
    have hs' (x y) : segment P Q t x y = segment P Q t y x := by
      rw [segment,segment,ep.symm x y,eq.symm x y]
    have he := edgeSum_four h.hij h.hki h.hkj h.hl h.eq ep.symm eq.symm hs'
      (fun r => (ep.diag r).trans (eq.diag r).symm)
    rw [ep.ij,ep.ik,ep.il,ep.jk,ep.jl,ep.kl,eq.ij,eq.ik,eq.il,eq.jk,eq.jl,eq.kl] at he
    have hn : 0 ≤ π*(ratio I Q-ratio I P) := by linarith only [hh,he]
    exact le_of_mul_le_mul_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn pi_pos))
      (by positivity : 0 < (2:ℝ)^I.card)
  let path (t : ℝ) := if t = M then P else if t = 0 then Q else matrixOn i j k l
    (clip a A t) (clip A a t) (clip b B t) (clip B b t) (clip c C t) (clip C c t)
  have he (t : ℝ) : Clipped (path t) i j k l a A b B c C t := by
    unfold path
    split_ifs with hv hu
    · rw [hv]; exact ep
    · rw [hu]; exact eq
    exact matrix_edges h _ _ _ _ _ _
  have hh : probability I (path M) ≤ probability I (path 0) :=
    three_cells (a-A) (b-B) (c-C) (fun t => probability I (path t)) fun u v hu huv hv ha hb hc =>
      clip_compare hd ht h p hu (hv.trans hm) huv ha hb hc (he v) (he u)
  simpa only [path,ite_true,ite_eq_right (Ne.symm hz)] using hh

end PachSelection.Orthant.Matching
