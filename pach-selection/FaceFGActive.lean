module

public import FaceFGInterior
public import FaceFGResidual
public import FaceFGTruncate

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Filter Real

structure Active (d : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ d t
  inside : ∀ t, t ∉ Icc (0:ℝ) 1 → d t = 0
  cont : ContinuousOn d (Ioo 0 1)
  chord : PositiveChord d
  point : ∃ t ∈ Ioo (0:ℝ) 1, 0 < d t
  int : Integrable d baseLaw

variable {d : ℝ → ℝ}

lemma Active.mass (h : Active d) : 0 < ∫ t, d t ∂baseLaw := by
  obtain ⟨t,ht,hp⟩ := h.point
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall h.nonneg) h.int).mpr
  let s := {x | 0 < d x} ∩ Ioo (0:ℝ) 1
  have ho : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hi := isOpen_Ioo.mem_nhds hx.2
    exact inter_mem ((h.cont.continuousAt hi) (Ioi_mem_nhds hx.1)) hi
  exact (ho.measure_pos volume ⟨t,hp,ht⟩).trans_le (measure_mono fun _ hx => ⟨hx.1.ne',hx.2⟩)

lemma Active.support (h : Active d) : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧
    ConcaveOn ℝ (Icc a b) d ∧ ∀ t, t ∉ Icc a b → d t = 0 := by
  let S := closure {t | 0 < d t}
  have hs : {t | 0 < d t} ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    by_contra hh
    exact (show 0 < d x from hx).ne' (h.inside _ hh)
  have hs' : S ⊆ Icc (0:ℝ) 1 := closure_minimal hs isClosed_Icc
  obtain ⟨t,ht,hp⟩ := h.point
  have ht' : t ∈ S := subset_closure hp
  have hc := h.chord.close h.nonneg h.cont hs
  have hne : S.Nonempty := ⟨t,ht'⟩
  have hlo : BddBelow S := ⟨0,fun _ hx => (hs' hx).1⟩
  have hhi : BddAbove S := ⟨1,fun _ hx => (hs' hx).2⟩
  have he := eq_Icc_csInf_csSup_of_connected_bdd_closed (hc.1.isConnected hne) hlo hhi isClosed_closure
  have hm : sInf S ≤ sSup S := (csInf_le hlo ht').trans (le_csSup hhi ht')
  have ha : sInf S ∈ S := isClosed_closure.csInf_mem hne hlo
  have hb : sSup S ∈ S := isClosed_closure.csSup_mem hne hhi
  have hzero (x : ℝ) (hx : x ∉ Icc (sInf S) (sSup S)) : d x = 0 := by
    have hh : x ∉ S := by rwa [show S = _ from he]
    exact le_antisymm (not_lt.mp fun h' => hh (subset_closure h')) (h.nonneg _)
  refine ⟨_,_,(hs' ha).1,(hs' hb).2,hm.lt_of_ne ?_,he ▸ hc,hzero⟩
  intro he'
  have hn : d =ᵐ[baseLaw] 0 := by
    have he₀ : ∀ᵐ t : ℝ ∂volume, t ≠ sSup S := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae he₀] with x hx
    exact hzero x (by rwa [he',Icc_self,mem_singleton_iff])
  have h₀ := integral_congr_ae hn
  simp only [Pi.zero_apply,integral_zero] at h₀
  exact h.mass.ne' h₀

lemma active_cap {w : Profile} (hw : w ∈ normalized) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : sliceLine a b c = w.val c/2) :
    Active (lower w a b) ∧ Active (upper w a b) := by
  have hp := profile_pos hw hc
  have hl : lower w a b c = w.val c/2 := by
    rw [lower_eq w ha hb (Ioo_subset_Icc_self hc),he,min_eq_right (half_le_self hp.le)]
  have hu : upper w a b c = w.val c/2 := by rw [upper,hl]; ring
  have hi := lower_int w (continuous_const (y := (1:ℝ))) a b
  have hj := upper_int w (continuous_const (y := (1:ℝ))) a b
  simp only [mul_one] at hi hj
  refine ⟨⟨lower_nonneg w _ _,fun _ => lower_zero w a b,lower_cont w _ _,?_,
    ⟨c,hc,(half_pos hp).trans_eq hl.symm⟩,hi⟩,⟨upper_nonneg w _ _,fun _ => upper_zero w a b,upper_cont w _ _,?_,
      ⟨c,hc,(half_pos hp).trans_eq hu.symm⟩,hj⟩⟩
  · intro x y u v hx hy hu' hv' he'
    have hx' : x ∈ Icc (0:ℝ) 1 := by_contra fun h => hx.ne' (lower_zero w a b h)
    have hy' : y ∈ Icc (0:ℝ) 1 := by_contra fun h => hy.ne' (lower_zero w a b h)
    exact (lower_concave w ha hb).2 hx' hy' hu' hv' he'
  intro x y u v hx hy hu' hv' he'
  exact upper_chord w ha hb hx hy hu' hv' he'

end PachSelection.Orthant.NeedleSelection
