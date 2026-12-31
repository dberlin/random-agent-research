module

public import GuardSparse2Gram

@[expose] public section

/-! Compute the small off-pin sets by rational zero tests. No support of an
individual residual row is assumed small. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset GuardPanel ThresholdCounting.Guard7
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq ι]
variable {L E : ι → D → ℚ} (I : IndependentSet (realRows L)) (j : ι)

def rowDiffQ (F : ι → D → ℚ) (k : D) : ℚ :=
  F j k - ∑ i : I.val, solve L I.val (crossQ I j) i * F i k

theorem rowDiffQ_self : rowDiffQ I j L = residualQ I j := by
  funext k
  rw [rowDiffQ, residualQ, Pi.sub_apply, normalQ, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

def realCoeff (i : ι) : ℝ :=
  if h : i ∈ I.val then (solve L I.val (crossQ I j) ⟨i,h⟩ : ℝ) else 0

theorem coeff_sum (a : ι → ℝ) :
    ∑ i ∈ I.val, realCoeff I j i * a i =
      ∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * a i := by
  rw [← Finset.sum_coe_sort I.val (fun i => realCoeff I j i * a i)]
  exact sum_congr rfl fun i _ => by rw [realCoeff, dite_eq_left i.property]

theorem rowDiffQ_cast (F : ι → D → ℚ) (k : D) :
    (rowDiffQ I j F k : ℝ) = realRows F j k - ∑ i ∈ I.val, realCoeff I j i * realRows F i k := by
  rw [coeff_sum I j (fun i => realRows F i k)]
  simp only [rowDiffQ, realRows, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]

theorem dependent_row (h : residualQ I j = 0) :
    realRows L j = ∑ i ∈ I.val, realCoeff I j i • realRows L i := by
  funext k
  have hv := rowDiffQ_cast I j L k
  rw [rowDiffQ_self, h, Pi.zero_apply, Rat.cast_zero] at hv
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mp hv.symm

variable [DecidableEq D] {d : ℕ} (H : SparseDiff (realRows L) (realRows E) d)

/-- For a selected row or one outside the span, no local input is needed. -/
def scopeQ (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (j : ι) : Finset D :=
  if j ∉ I.val ∧ residualQ I j = 0 then
    univ.filter fun k => k ∉ H.pin I ∧ rowDiffQ I j E k ≠ 0
  else ∅

theorem scopeQ_card : (scopeQ H I j).card ≤ d := by
  rw [scopeQ]
  split
  next h =>
    obtain ⟨S,hS,hz⟩ := H.sparse I j (realCoeff I j) h.1 (dependent_row I j h.2)
    refine (card_le_card ?_).trans hS
    intro k hk
    obtain ⟨_,hp,hn⟩ := mem_filter.mp hk
    by_contra hs
    have he := (rowDiffQ_cast I j E k).trans (hz k hp hs)
    exact hn (by exact_mod_cast he)
  next => simp

theorem scopeQ_zero (hj : j ∉ I.val) (hw : residualQ I j = 0)
    (k : D) (hk : k ∉ H.pin I) (hs : k ∉ scopeQ H I j) :
    realRows E j k - ∑ i ∈ I.val, realCoeff I j i * realRows E i k = 0 := by
  have he : rowDiffQ I j E k = 0 := by
    by_contra hn
    exact hs (by rw [scopeQ, ite_eq_left ⟨hj,hw⟩]; exact mem_filter.mpr ⟨mem_univ _,hk,hn⟩)
  rw [← rowDiffQ_cast, he, Rat.cast_zero]

theorem local_offset (θ : ι → ℚ) (t : ℝ) (hj : j ∉ I.val) (hw : residualQ I j = 0)
    {x y : D → Bool} (hp : ∀ k ∈ H.pin I, x k = y k)
    (hs : ∀ k ∈ scopeQ H I j, x k = y k) (e : ι → ℕ) (weak : ι → Bool) :
    let b := fun z => perturb e weak (sparseOffsets (realRows E) (realVec θ) z) t
    (∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * b x i) - b x j =
      (∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * b y i) - b y j := by
  dsimp only
  rw [← coeff_sum I j, ← coeff_sum I j, offsets_combo, offsets_combo,
    diffRow_congr (realRows E) (realCoeff I j) I.val j (scopeQ_zero I j H hj hw) hp hs]

end
end ThresholdCounting.ProjectionGuard.Sparse2
