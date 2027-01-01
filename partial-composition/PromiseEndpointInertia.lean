module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Filter Topology Module QuadraticMap
open scoped Classical
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] {Q : X → QuadraticForm ℝ E}

/-- A fixed strictly positive subspace persists locally, including the
zero-dimensional case. No continuously varying eigenbasis is needed. -/
lemma stable_subspace (joint : Continuous (fun p : X × E => Q p.1 p.2))
    (x : X) (V : Submodule ℝ E) (pos : ((Q x).restrict V).PosDef) :
    ∀ᶠ y in 𝓝 x, ((Q y).restrict V).PosDef := by
  let S := Metric.sphere (0:V) 1
  let W := {p : X × V | 0 < Q p.1 p.2.val}
  have op : IsOpen W := isOpen_lt continuous_const
    (joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have included : ({x} : Set X) ×ˢ S ⊆ W := by
    rintro ⟨y,z⟩ ⟨e,t⟩
    obtain rfl : y = x := e
    apply pos z
    intro h
    change z ∈ Metric.sphere (0:V) 1 at t
    rw [h,Metric.mem_sphere,dist_self] at t
    exact zero_ne_one t
  obtain ⟨U,T,u,_,inU,inT,ok⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:V) 1) op included
  filter_upwards [u.mem_nhds (inU (Set.mem_singleton x))] with y hy
  intro z nz
  have n := norm_pos_iff.mpr nz
  have unit : ‖z‖⁻¹ • z ∈ S := by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0:V) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),
      inv_mul_cancel₀ n.ne']
  have h : 0 < (Q y).restrict V (‖z‖⁻¹ • z) := ok (show (y,‖z‖⁻¹ • z) ∈ U ×ˢ T from ⟨hy,inT unit⟩)
  rw [QuadraticMap.map_smul,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

lemma index_lower (joint : Continuous (fun p : X × E => Q p.1 p.2)) (x : X) :
    ∀ᶠ y in 𝓝 x, sigPos (Q x) ≤ sigPos (Q y) := by
  obtain ⟨V,dim,pos⟩ := exists_finrank_eq_sigPos_and_posDef (Q x)
  filter_upwards [stable_subspace joint x V pos] with y hy
  exact dim.ge.trans (le_sigPos_of_posDef _ hy)

/-- A full-rank path cannot change inertia. If two strictly definite
subspaces at the opposite endpoints have dimensions summing to more
than the ambient dimension, a genuine radical vector must occur. -/
theorem signature_crossing [PreconnectedSpace X] (joint : Continuous (fun p : X × E => Q p.1 p.2))
    {x y : X} {U V : Submodule ℝ E} (start : ((Q x).restrict U).PosDef)
    (finish : ((-Q y).restrict V).PosDef) (over : finrank ℝ E < finrank ℝ U + finrank ℝ V) :
    ∃ t : X, ∃ z : E, z ≠ 0 ∧ ∀ w : E, Q t (z+w) = Q t w := by
  by_contra no
  have rank (t : X) : sigPos (Q t) + sigNeg (Q t) = finrank ℝ E := by
    have bot : (Q t).radical = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro z hz
      change z = 0
      exact Classical.byContradiction fun nz => no ⟨t,z,nz,(mem_radical_iff'.mp hz).2⟩
    have e := QuadraticForm.sigPos_add_sigNeg_add_radical (Q:=Q t)
    rwa [bot,finrank_bot,add_zero] at e
  have constant : IsLocallyConstant (fun t => sigPos (Q t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have neg : Continuous (fun p : X × E => (-Q p.1) p.2) := joint.neg
    filter_upwards [index_lower joint t,index_lower (Q:=fun z => -Q z) neg t] with s hp hn
    change sigPos (-(Q t)) ≤ sigPos (-(Q s)) at hn
    rw [sigPos_neg,sigPos_neg] at hn
    have a := rank t
    have b := rank s
    omega
  have eq := constant.apply_eq_of_preconnectedSpace x y
  change sigPos (Q x) = sigPos (Q y) at eq
  have first := le_sigPos_of_posDef (Q x) start
  have last := le_sigNeg_of_negDef (Q y) finish
  have total := rank y
  omega

end PartialComposition.Endpoint
