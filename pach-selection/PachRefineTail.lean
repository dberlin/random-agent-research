module

public import PachRefineDecay

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Module MeasureTheory Set Finset
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {Q : Set W} {r : ℝ}

lemma initial_ratio (hq : IsCompact Q) (f : W →ₗ[ℝ] ℝ) (hr : 0 < r)
    (sq : 4*(∫ z in Q, (f z)^2) ≤ r^2*volume.real Q) :
    2*volume.real (capAt Q f r 1) ≤ volume.real (capAt Q f r 0) := by
  let T := {z ∈ Q | r^2 ≤ (f z)^2}
  have sub : T ⊆ Q := fun _ hz => hz.1
  have int : IntegrableOn (fun z => (f z)^2) Q volume :=
    (f.continuous_of_finiteDimensional.pow 2).continuousOn.integrableOn_compact hq
  have mark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z => sq_nonneg (f z)) int (r^2)
  change r^2*(volume.restrict Q).real {z | r^2 ≤ (f z)^2} ≤ _ at mark
  have ms : MeasurableSet {z | r^2 ≤ (f z)^2} :=
    measurableSet_le measurable_const (f.continuous_of_finiteDimensional.pow 2).measurable
  rw [measureReal_restrict_apply ms,inter_comm] at mark
  have small : 4*volume.real T ≤ volume.real Q := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    change r^2*volume.real T ≤ _ at mark
    linarith only [mark,sq]
  have upper : capAt Q f r 1 ⊆ T := by
    intro z hz
    have u := hz.2
    norm_num at u
    exact ⟨hz.1,pow_le_pow_left₀ hr.le u 2⟩
  have cover : Q ⊆ capAt Q f r 0 ∪ T := by
    intro z hz
    by_cases pos : -r ≤ f z
    · exact Or.inl ⟨hz,by simpa using pos⟩
    exact Or.inr ⟨hz,sq_le_sq.mpr (by rw [abs_of_pos hr]; exact le_trans (by linarith : r ≤ -f z) (neg_le_abs _))⟩
  have incl : capAt Q f r 0 ∪ T ⊆ Q := Set.union_subset (fun _ h => h.1) sub
  have fin : volume (capAt Q f r 0 ∪ T) ≠ ⊤ := ((measure_mono incl).trans_lt hq.measure_lt_top).ne
  have total := (measureReal_mono cover fin).trans (measureReal_union_le _ _)
  have uu := measureReal_mono (μ:=volume) upper ((measure_mono sub).trans_lt hq.measure_lt_top).ne
  linarith only [small,total,uu,measureReal_nonneg (μ:=volume) (s:=T)]

lemma two_tail (hd : 0 < finrank ℝ W) (hq : IsCompact Q) (cq : Convex ℝ Q)
    (f : W →ₗ[ℝ] ℝ) (hr : 0 < r)
    (sq : 4*(∫ z in Q, (f z)^2) ≤ r^2*volume.real Q) (n : ℕ) :
    2^n*volume.real {z ∈ Q | (2*n:ℝ)*r < |f z|} ≤ 2*volume.real Q := by
  have pos := cap_decay hd hq cq f hr.le (initial_ratio hq f hr sq) n
  have neg := cap_decay hd hq cq (-f) hr.le (initial_ratio hq (-f) hr (by simpa only
    [LinearMap.neg_apply,neg_sq] using sq)) n
  have inc : {z ∈ Q | (2*n:ℝ)*r < |f z|} ⊆ capAt Q f r n ∪ capAt Q (-f) r n := by
    intro z hz
    rcases lt_abs.mp hz.2 with h|h
    · exact Or.inl ⟨hz.1,by linarith only [h,hr]⟩
    exact Or.inr ⟨hz.1,by rw [LinearMap.neg_apply]; linarith only [h,hr]⟩
  have sub : capAt Q f r n ∪ capAt Q (-f) r n ⊆ Q := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have upper := (measureReal_mono (μ:=volume) inc ((measure_mono sub).trans_lt hq.measure_lt_top).ne).trans
    (measureReal_union_le _ _)
  linarith only [pos,neg,mul_le_mul_of_nonneg_left upper (show (0:ℝ) ≤ 2^n by positivity)]

def simultaneous {d : ℕ} (n : ℕ) (f : Fin d → W →ₗ[ℝ] ℝ) (r : Fin d → ℝ) :=
  {z | ∀ i, |f i z| ≤ (2*n:ℝ)*r i}

omit [MeasurableSpace W] [BorelSpace W] in
lemma simultaneous_closed {d : ℕ} (n : ℕ) (f : Fin d → W →ₗ[ℝ] ℝ) (r : Fin d → ℝ) :
    IsClosed (simultaneous n f r) := by
  rw [simultaneous,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (f i).continuous_of_finiteDimensional.abs continuous_const

lemma simultaneous_volume {d : ℕ} (hd : 0 < finrank ℝ W) (hq : IsCompact Q) (cq : Convex ℝ Q)
    (f : Fin d → W →ₗ[ℝ] ℝ) (r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    (sq : ∀ i, 4*(∫ z in Q, (f i z)^2) ≤ (r i)^2*volume.real Q) (n : ℕ) :
    2^n*volume.real (Q \ simultaneous n f r) ≤ (d:ℝ)*(2*volume.real Q) := by
  let T (i) := {z ∈ Q | (2*n:ℝ)*r i < |f i z|}
  have inc : Q \ simultaneous n f r ⊆ ⋃ i, T i := by
    intro z hz
    obtain ⟨i,h⟩ := not_forall.mp hz.2
    exact mem_iUnion.mpr ⟨i,hz.1,lt_of_not_ge h⟩
  have sub : (⋃ i, T i) ⊆ Q := iUnion_subset fun _ _ h => h.1
  have upper := (measureReal_mono (μ:=volume) inc ((measure_mono sub).trans_lt hq.measure_lt_top).ne).trans
    (measureReal_iUnion_fintype_le T)
  refine (mul_le_mul_of_nonneg_left upper (show (0:ℝ) ≤ 2^n by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ => two_tail hd hq cq (f i) (hr i) (sq i) n).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end PachSelection.Refine
