module

public import FaceSectionDet
public import FaceSignedRatio

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open Matrix GramLift ApexSection Real Finset
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

def normalGram (v : ι → V (m+1)) : Matrix ι ι ℝ := Matrix.of fun i j => ⟪v i,v j⟫

lemma gram_energy (v : ι → V (m+1)) (u : ι → ℝ) :
    u ⬝ᵥ normalGram v *ᵥ u = ‖∑ i, u i • v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  unfold Matrix.mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,inner_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_right,mul_comm]; rfl

lemma centered_dominates (v : ι → V (m+1)) (t : ι → ℝ) (z : V (m+1))
    (ht : ∀ j, 0 < t j) (hz : ‖z‖ = 1)
    (hb : ∀ j, (Fintype.card ι : ℝ)*t j*⟪z,v j⟫ = 1)
    (u : ι → ℝ) (hu : ∀ j, 0 < u j) :
    (∏ i, u i) ≤ ‖∑ i, u i • v i‖^Fintype.card ι * ∏ i, t i := by
  let q : ℝ := Fintype.card ι
  have hq : 0 < q := by unfold q; positivity
  let w := ∑ i, u i • v i
  have hh : (∑ i, u i/t i) = q*⟪z,w⟫ := by
    unfold w
    rw [inner_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right,div_eq_iff (ht i).ne']
    change u i = (Fintype.card ι:ℝ)*(u i*⟪z,v i⟫)*t i
    linarith only [congrArg (fun a => u i*a) (hb i)]
  have he : (∑ i, u i/t i)/q ≤ ‖w‖ := by
    rw [hh,mul_div_cancel_left₀ _ hq.ne']
    simpa only [hz,one_mul] using real_inner_le_norm z w
  have hm := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => u i/t i)
    (fun _ _ => zero_le_one) (by simpa [q] using hq) (fun i _ => (div_pos (hu i) (ht i)).le)
  simp only [rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at hm
  have hp : 0 ≤ ∏ i, u i/t i := prod_nonneg fun i _ => (div_pos (hu i) (ht i)).le
  have hk := pow_le_pow_left₀ (Real.rpow_nonneg hp _) (hm.trans he) (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow hp (Fintype.card_pos.ne'),prod_div_distrib,
    div_le_iff₀ (prod_pos fun i _ => ht i)] at hk
  exact hk

lemma centered_chart (v : ι → V (m+1)) (hv : LinearIndependent ℝ v) :
    ∃ (t : ι → ℝ) (z : V (m+1)) (e : Frame z) (L : Change m),
      (∀ i, 0 < t i) ∧ ‖z‖ = 1 ∧ (∀ i, (Fintype.card ι:ℝ)*t i*⟪z,v i⟫ = 1) ∧
      (∀ i, tips e L i = ((Fintype.card ι:ℝ)*t i) • v i) ∧
      Chart (dual (PointedCone.hull ℝ (Set.range v))) e (opposite L) := by
  obtain ⟨t,z,ht,hz,hb⟩ := exists_centeredCone v hv
  obtain ⟨hu,hc,ho,hp,hd,ha⟩ := centeredConeSections v t z ht hz hb
  let a := fun i => ((Fintype.card ι:ℝ)*t i) • v i - z
  let e := frame hu
  obtain ⟨L,hL⟩ := realizes hu e a (ha hv) hc fun i => ho _ (subset_convexHull ℝ _ (Set.mem_range_self i))
  have hs : embed e '' simplex (shape L) = convexHull ℝ (Set.range a) := by
    rw [lift_hull,show (fun i => embed e (shape L i)) = a from funext hL]
  have hh : unitSection z (PointedCone.hull ℝ (Set.range v)) = base e L := by
    rw [hp,← hs,Set.image_image]; rfl
  have hk : unitSection z (dual (PointedCone.hull ℝ (Set.range v))) = base e (opposite L) := by
    rw [dual,hd,← hs,opposite_base hu]
  refine ⟨t,z,e,L,ht,hu,hb,?_,(paired_charts hu hh hk).2⟩
  intro i; rw [tips,hL]; unfold a; abel

lemma centered_determinant {v : ι → V (m+1)} {t : ι → ℝ} {z : V (m+1)} {e : Frame z} {L : Change m}
    (hz : ‖z‖ = 1) (ht : ∀ i, tips e L i = ((Fintype.card ι:ℝ)*t i) • v i) :
    (sectionGram L).det = ((Fintype.card ι:ℝ)^Fintype.card ι)^2 * (∏ i, t i)^2 * (normalGram v).det := by
  let D := diagonal (fun i => (Fintype.card ι:ℝ)*t i)
  have he : sectionGram L = D * normalGram v * D := by
    ext i j
    rw [sectionGram,Matrix.of_apply,← tips_gram hz e L L i j,ht,ht,real_inner_smul_left,real_inner_smul_right]
    unfold D; rw [mul_diagonal,diagonal_mul,normalGram,Matrix.of_apply]; ring
  rw [he,det_mul,det_mul,show D.det = ∏ i, (Fintype.card ι:ℝ)*t i from det_diagonal,
    prod_mul_distrib,prod_const,card_univ]
  ring

end PachSelection.PolarComparison
