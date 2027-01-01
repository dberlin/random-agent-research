module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.PlanarBM
open MeasureTheory Set Real
open scoped Pointwise ENNReal

variable {A B C : Set ℝ} {a b : ℝ}

lemma length_shift (A : Set ℝ) (c : ℝ) (ha : 0 < a) :
    volume.real (c +ᵥ (a • A)) = a*volume.real A := by
  rw [Measure.real,measure_vadd,Measure.addHaar_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Module.finrank_self,pow_one,abs_of_pos ha]
  rfl

/-- Translate the first compactum to the left of the second. The two
pieces overlap at most at the common extremal sum. -/
lemma compact_line (hA : IsCompact A) (hB : IsCompact B) (hC : volume C ≠ ∞)
    (eA : A.Nonempty) (eB : B.Nonempty) (ha : 0 < a) (hb : 0 < b)
    (sub : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) : a*volume.real A+b*volume.real B ≤ volume.real C := by
  obtain ⟨x,hx,hmax⟩ := hA.exists_isMaxOn eA continuous_id.continuousOn
  obtain ⟨y,hy,hmin⟩ := hB.exists_isMinOn eB continuous_id.continuousOn
  let P := (b*y) +ᵥ (a • A)
  let Q := (a*x) +ᵥ (b • B)
  have hp : IsCompact P := (hA.smul a).vadd (b*y)
  have hq : IsCompact Q := (hB.smul b).vadd (a*x)
  have hs : P ∪ Q ⊆ C := by
    rintro _ (⟨_,⟨u,hu,rfl⟩,rfl⟩|⟨_,⟨v,hv,rfl⟩,rfl⟩)
    · change b*y+a*u ∈ C; rw [add_comm]; exact sub u hu y hy
    exact sub x hx v hv
  have hz : P ∩ Q ⊆ {a*x+b*y} := by
    rintro z ⟨⟨_,⟨u,hu,rfl⟩,he⟩,⟨_,⟨v,hv,rfl⟩,he'⟩⟩
    change b*y+a*u = z at he
    change a*x+b*v = z at he'
    have hu' : u ≤ x := hmax hu
    have hv' : y ≤ v := hmin hv
    have h₁ := mul_le_mul_of_nonneg_left hu' ha.le
    have h₂ := mul_le_mul_of_nonneg_left hv' hb.le
    exact mem_singleton_iff.mpr (by linarith only [he,he',h₁,h₂])
  have hn := measure_mono_null hz (measure_singleton (μ := volume) _)
  have hh := measureReal_union_add_inter (μ := volume) (s := P) hq.measurableSet
    hp.measure_lt_top.ne hq.measure_lt_top.ne
  have hzero : volume.real (P ∩ Q) = 0 := by rw [Measure.real,hn,ENNReal.toReal_zero]
  rw [hzero,add_zero,show volume.real P = _ from length_shift A (b*y) ha,
    show volume.real Q = _ from length_shift B (a*x) hb] at hh
  exact hh.symm.trans_le (measureReal_mono hs hC)

lemma approximate_line (hA : MeasurableSet A) (hf : volume A ≠ ∞) (h : A.Nonempty)
    {ε : ℝ} (he : 0 < ε) : ∃ K ⊆ A, IsCompact K ∧ K.Nonempty ∧ volume.real A < volume.real K+ε := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨K,hk,hc,hm⟩ := hA.exists_isCompact_lt_add hf (ENNReal.ofReal_pos.mpr he).ne'
  have hlt := (ENNReal.toReal_lt_toReal hf (ENNReal.add_ne_top.mpr
    ⟨hc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩)).mpr hm
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le] at hlt
  refine ⟨insert x K,insert_subset hx hk,hc.insert x,insert_nonempty _ _,?_⟩
  exact hlt.trans_le (add_le_add_left (measureReal_mono (subset_insert x K) (hc.insert x).measure_lt_top.ne) ε)

lemma line_sum (hA : MeasurableSet A) (hB : MeasurableSet B)
    (fA : volume A ≠ ∞) (fB : volume B ≠ ∞) (fC : volume C ≠ ∞) (eA : A.Nonempty) (eB : B.Nonempty)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (sub : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    a*volume.real A+b*volume.real B ≤ volume.real C := by
  by_contra! h
  let ε := a*volume.real A+b*volume.real B-volume.real C
  have he : 0 < ε := sub_pos.mpr h
  obtain ⟨K,hk,hK,ek,hk'⟩ := approximate_line hA fA eA he
  obtain ⟨L,hl,hL,el,hl'⟩ := approximate_line hB fB eB he
  have h₁ := compact_line hK hL fC ek el ha hb (fun x hx y hy => sub x (hk hx) y (hl hy))
  have h₂ := congrArg (· * ε) hab
  have h₃ : ε = a*volume.real A+b*volume.real B-volume.real C := rfl
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left hk' ha,mul_lt_mul_of_pos_left hl' hb]

end PachSelection.Orthant.PlanarBM
