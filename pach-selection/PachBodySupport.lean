module

public import PachBodyChart
public import PachUpperRowOpt

@[expose] public section
noncomputable section
namespace PachSelection.BodyCone
open MeasureTheory Matrix Finset ConeRow
variable {k : ℕ} (B : Set (EuclideanSpace ℝ (Fin k))) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (i : Fin (k+1)) (p : EuclideanSpace ℝ (Fin k))
local notation "ι" => Fin (k+1)
local notation "E" => EuclideanSpace ℝ (Fin k)

def coefficients := {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ chart x i p u ∈ B}

lemma coefficients_compact (hb : IsCompact B) (hx : (ballAugment x).det ≠ 0) :
    IsCompact (coefficients B x i p) := by
  have hd : LinearMap.det (edges x i).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin',← abs_ne_zero,edges_det,abs_ne_zero]
    exact hx
  let e := ((edges x i).toLin'.equivOfDetNeZero hd).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  let f := e.toHomeomorph.trans (Homeomorph.addLeft p)
  exact (f.isCompact_preimage.mpr hb).inter_left (isClosed_Ici (a := (0 : Fin k → ℝ)))

lemma coefficients_convex (hb : Convex ℝ B) : Convex ℝ (coefficients B x i p) := by
  intro u hu v hv a b ha hc h
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hu.1 j)) (mul_nonneg hc (hv.1 j)),?_⟩
  have hm := hb hu.2 hv.2 ha hc h
  unfold chart at hm ⊢
  rw [map_add,map_smul,map_smul]
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul] at hm

lemma translated_chart : B ∩ ballCone x i p = chart x i p '' coefficients B x i p := by
  ext y
  constructor
  · rintro ⟨hb,t,ht,rfl⟩
    rw [liftEdges_row] at hb ⊢
    exact ⟨_,⟨fun j => ht (i.succAbove j),hb⟩,rfl⟩
  · rintro ⟨u,⟨hu,hb⟩,rfl⟩
    refine ⟨hb,i.insertNth 0 u,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j; simp
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
        simpa using hu l
    · rw [liftEdges_row]; simp [chart]

/-- The support simplex has axes `k*t_j`. Its volume is charged only
once, via the diagonal map, in the original coefficient coordinates. -/
lemma enclosing_volume {Q : Set (Fin k → ℝ)} (hq : ∀ u ∈ Q, ∀ j, 0 ≤ u j)
    {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) (hs : ∀ u ∈ Q, ∑ j, u j/t j ≤ k) :
    volume.real Q ≤ ((k:ℝ)^k / k.factorial) * ∏ j, t j := by
  let L := (diagonal t).toLin'
  let S := {a : Fin k → ℝ | (∀ j, 0 ≤ a j) ∧ ∑ j, a j ≤ k}
  have hsub : Q ⊆ L '' S := by
    intro u hu
    refine ⟨fun j => u j/t j,⟨fun j => div_nonneg (hq u hu j) (ht j).le,hs u hu⟩,?_⟩
    funext j
    simp [L,toLin'_apply,mulVec_diagonal,mul_div_cancel₀ _ (ht j).ne']
  have hL : volume.real (L '' S) = ((k:ℝ)^k/k.factorial)*∏ j, t j := by
    rw [Measure.real,Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (prod_pos fun j _ => ht j),
      mul_comm]
    exact congrArg (· * ∏ j, t j) (coeff_simplex_volume_scaled k k (by positivity))
  rw [← hL]
  rcases eq_or_ne (volume (L '' S)) ⊤ with h|h
  · have hk : 0 < (k:ℝ)^k := by
      cases k with
      | zero => norm_num
      | succ n => positivity
    have hp : 0 < volume.real (L '' S) := by rw [hL]; exact mul_pos (by positivity) (prod_pos fun j _ => ht j)
    simp [Measure.real,h] at hp
  · exact measureReal_mono hsub h

/-- A positive corner supplies its own vertex of the comparison simplex
inside `B`; the apex `p` is the same for all rows. -/
theorem support_row (hb : IsCompact B) (hc : Convex ℝ B) (hx : (ballAugment x).det ≠ 0)
    (hv : 0 < volume.real (B ∩ ballCone x i p)) :
    ∃ t : ι → ℝ, (∀ j, i ≠ j → 0 < t j) ∧ p+∑ j, t j • (x j-x i) ∈ B ∧
      volume.real (B ∩ ballCone x i p) ≤ |(ballAugment x).det| * ((k:ℝ)^k/k.factorial) *
        ∏ j ∈ univ.erase i, t j := by
  have he := congrArg volume.real (translated_chart B x i p)
  rw [chart_volume] at he
  have hp := pos_of_mul_pos_right (hv.trans_eq he) (abs_nonneg _)
  have hn (a) (ha : a ∈ coefficients B x i p) := ha.1
  obtain ⟨t,ht,ht',hs⟩ := coeff_max_support (coefficients_compact B x i p hb hx)
    (coefficients_convex B x i p hc) hn hp
  let w := Fin.insertNth (α := fun _ : Fin (k+1) => ℝ) i 1 t
  have hw (j : Fin k) : w (i.succAbove j) = t j := by simp [w]
  refine ⟨w,?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj.symm
    rw [hw]; exact ht' l
  · rw [liftEdges_row]; simp_rw [hw]; exact ht.2
  · have hprod := Fin.prod_univ_succAbove w i
    rw [← mul_prod_erase univ w (mem_univ i)] at hprod
    have he' : ∏ j ∈ univ.erase i, w j = ∏ j, t j := by simpa [w] using hprod
    rw [he,he',mul_assoc]
    exact mul_le_mul_of_nonneg_left (enclosing_volume hn ht' hs) (abs_nonneg _)

end PachSelection.BodyCone
