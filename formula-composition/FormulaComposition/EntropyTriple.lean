module

public import FormulaComposition.EntropyDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι] {s : Finset Ω}
    {x y : Ω → Row ι} {c : Ω → Mask ι} {a b : Ω → Data ι} {u w v v' : Ω → Part ι}

private theorem over (h : Large ι) (hv : ∀ t ∈ s, Below (ones (a t)) (x t) (w t) (v t)) :
    cost s a v ≤ volume s ι / 10^37 := by
  have hc := cert_price s (fun t => ones (a t)) x v (n := 10^95)
    (by norm_num) (under_300 (by norm_num)) h (fun t ht => (hv t ht).1)
  have hk : Knows s a (fun t => ones (a t)) := fun _ _ _ _ he => congrArg ones he
  exact (cost_mono hk v).trans hc

private theorem conflict_bound (h : Predict s (join c u) (join a v) (join b v') x y
      Prod.snd Prod.snd Prod.snd) (hr : Rich s x y)
    (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b)
    (hu : cost s c u ≤ volume s ι / 10^34)
    (hv : cost s a v ≤ volume s ι / 10^34)
    (hw : cost s b v' ≤ volume s ι / 10^34)
    (hca : total s ≤ H s (join c a) + 2 * volume s ι / 10^30)
    (hcb : total s ≤ H s (join c b) + 2 * volume s ι / 10^30)
    (hd : ∀ t ∈ s, ¬Light (u t)) : False := by
  have h1 : Knows s (join (join c u) (join a v)) (join c a) := by
    intro t _ z _; simp [join]; grind
  have h2 : Knows s (join (join c u) (join b v')) (join c b) := by
    intro t _ z _; simp [join]; grind
  have hs := volume_pos ι hr.pos
  have hh := heavy_count hd
  have hh' := h.bound
  have ht := hr.size
  unfold deficit at hh'
  unfold Small cost at *
  have hle := h1.le
  have hle' := h2.le
  unfold volume at *
  simp only [join] at *
  linarith

/-- Balanced-triple obstruction. The bucket records polarity availability,
light sides, and whether each child covers a side, before conditioning.
No entropy bound on an unconditioned child is used after this step. -/
theorem balanced_triple (h : Band s x y c a b u w)
    (k : Band s y x (fun t => flip (c t)) (fun t => flip (a t)) (fun t => flip (b t)) w u)
    (hl : Large ι) (hr : Rich s x y) (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b) : False := by
  have hx := k.clean hl hr.swap (flip_small hc) (flip_small ha) (flip_small hb)
  have hu := k.heavy hl hr.swap (flip_small ha) (flip_small hb)
  have hca := pair_entropy h k hl hr hc ha hb
  have hcb := pair_entropy h.symm k.symm hl hr hc hb ha
  choose! v hv using fun t ht => (h.gate t ht).step.below (h.right t ht)
  choose! v' hv' using fun t ht => (h.gate t ht).symm.step.below (h.right t ht)
  have hm := finish_cost (v := v) (v' := v') (s := s) (fun t ht =>
    missing_few (h.gate t ht) (h.right t ht) (hx t ht) (hv t ht) (hv' t ht)) x
  let F (t : Ω) := finish (x t) (v t) (v' t)
  have hp : Predict s (join c u) (join a F) (join b v') x y Prod.snd Prod.snd Prod.snd :=
    ⟨hr.inj,fun t ht => (h.left t ht).1.accurate,
      fun t ht => complete_cover (hv t ht).1.accurate (hv' t ht).1.accurate⟩
  have hs := volume_nn s ι
  have hcu := cert_price s c x u (n := 10^220) (by norm_num) (under_300 (by norm_num)) hl
    (fun t ht => (h.left t ht).1)
  have hcv := over hl hv
  have hcv' := over hl hv'
  change cost s v F ≤ _ at hm
  exact conflict_bound hp hr hc ha hb (by linarith) (by linarith [cost_chain s a v F])
    (by linarith) hca hcb hu

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.balanced_triple
#print axioms FormulaComposition.Entropy.balanced_triple
