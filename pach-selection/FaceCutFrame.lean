module

public import FaceCentroidCut
public import PachSphericalSupport
public import PachGramExtension
public import PachRegularOrthant

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Finset Matrix Real
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ
abbrev ThreeVec := Fin 3 → ℝ

/-- Coordinates of the active normals in a three-dimensional Euclidean
copy of their span. Outside rows have not been given a fourth component. -/
structure CutFrame (I : Finset ι) where
  rows : ι → ThreeVec
  gram : ∀ i ∈ I, ∀ j ∈ I, rows i ⬝ᵥ rows j = T.u i ⬝ᵥ T.u j
  solve : ∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, rows i ⬝ᵥ x = z i
  span : ∀ x : ThreeVec, ∃ a : ι → ℝ, (∑ i ∈ I, a i • rows i) = x

lemma cut_frame {I : Finset ι} (hI : I.card = 3) (hn : 4 < n+2) : Nonempty (T.CutFrame I) := by
  obtain ⟨B,hb,he⟩ := block_factor (T.gram_positive I (by omega))
  let e : (↥I) ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hI])
  let r (i : ι) (k : Fin 3) := if hi : i ∈ I then B ⟨i,hi⟩ (e.symm k) else 0
  have hrow (i : ↥I) (k : Fin 3) : r i.val k = B i (e.symm k) := by simp [r,i.property]
  have hu : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb)
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro i hi j hj
    have hh : (∑ k : ↥I, B ⟨i,hi⟩ k*B ⟨j,hj⟩ k) = T.u i ⬝ᵥ T.u j := by
      change (B*Bᵀ) ⟨i,hi⟩ ⟨j,hj⟩ = _
      rw [he,block,Matrix.of_apply,T.gram]
    rw [← hh]
    unfold dotProduct
    exact (Fintype.sum_equiv e.symm _ _ (fun k => by rw [show r i k = _ from hrow ⟨i,hi⟩ k,
      show r j k = _ from hrow ⟨j,hj⟩ k]))
  · intro z
    obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr hu (fun i : ↥I => z i.val)
    refine ⟨fun k => y (e.symm k),fun i hi => ?_⟩
    refine Eq.trans ?_ (congrFun hy ⟨i,hi⟩)
    change (∑ k, r i k*y (e.symm k)) = ∑ k, B ⟨i,hi⟩ k*y k
    exact Fintype.sum_equiv e.symm _ _ (fun k => by rw [show r i k = _ from hrow ⟨i,hi⟩ k])
  intro x
  have hu' : IsUnit Bᵀ := Bᵀ.isUnit_iff_isUnit_det.mpr (by rw [det_transpose]; exact B.isUnit_iff_isUnit_det.mp hu)
  obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr hu' (fun i : ↥I => x (e i))
  refine ⟨fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0,?_⟩
  funext k
  have hh := congrFun hy (e.symm k)
  change (∑ i : ↥I, B i (e.symm k)*y i) = x (e (e.symm k)) at hh
  rw [e.apply_symm_apply] at hh
  rw [Finset.sum_apply,← hh,← Finset.sum_coe_sort (s := I)]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,dite_eq_left i.property,hrow,mul_comm]

def cutLift (T : FacetSimplex n) (I : Finset ι) (a : ι → ℝ) : E := ∑ i ∈ I, a i • T.u i

lemma CutFrame.pairing {m : ℕ} {T : FacetSimplex m} {I : Finset (Fin (m+2))} (F : T.CutFrame I)
    {x : ThreeVec} {a : Fin (m+2) → ℝ} (ha : (∑ i ∈ I, a i • F.rows i) = x)
    (i : Fin (m+2)) (hi : i ∈ I) : T.u i ⬝ᵥ T.cutLift I a = F.rows i ⬝ᵥ x := by
  have he : (∑ j ∈ I, T.u i ⬝ᵥ (a j • T.u j)) = (∑ j ∈ I, F.rows i ⬝ᵥ (a j • F.rows j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [dotProduct_smul,dotProduct_smul,F.gram i hi j hj]
  rw [cutLift,← ha,dotProduct_sum,dotProduct_sum]
  exact he

lemma CutFrame.residual {m : ℕ} {T : FacetSimplex m} {I : Finset (Fin (m+2))} (F : T.CutFrame I)
    (hI : I.card = 3) (hn : 4 < m+2) {j : Fin (m+2)} (hj : j ∉ I)
    {v : ThreeVec} (hv : ∀ i ∈ I, F.rows i ⬝ᵥ v = T.u i ⬝ᵥ T.u j) : v ⬝ᵥ v < 1 := by
  obtain ⟨a,ha⟩ := F.span v
  let w := T.cutLift I a
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    change (∑ i ∈ I, a i • T.u i) ⬝ᵥ w = v ⬝ᵥ v
    conv_rhs => lhs; rw [← ha]
    rw [sum_dotProduct,sum_dotProduct]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [smul_dotProduct,smul_dotProduct]
    exact congrArg (a i • ·) (F.pairing ha i hi)
  have hw' : w ⬝ᵥ T.u j = v ⬝ᵥ v := by
    change (∑ i ∈ I, a i • T.u i) ⬝ᵥ T.u j = v ⬝ᵥ v
    conv_rhs => lhs; rw [← ha]
    rw [sum_dotProduct,sum_dotProduct]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [smul_dotProduct,smul_dotProduct,hv i hi]
  obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ k, k ∈ insert j I from fun hall => by
    have h := card_insert_of_notMem hj
    rw [eq_univ_of_forall hall,card_univ,Fintype.card_fin] at h
    omega)
  have hk' : k ≠ j ∧ k ∉ I := ⟨fun h => hk (Finset.mem_insert.mpr (.inl h)),
    fun h => hk (Finset.mem_insert.mpr (.inr h))⟩
  have hne : T.u j-w ≠ 0 := by
    intro he
    have h : w ⬝ᵥ (T.v k-T.v j) = 0 := by
      unfold w cutLift
      rw [sum_dotProduct]
      apply Finset.sum_eq_zero
      intro i hi
      rw [smul_dotProduct,T.normal_edge k i j (fun e => hk'.2 (e ▸ hi)),
        ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi)),smul_zero]
    rw [← sub_eq_zero.mp he,T.normal_edge k j j hk'.1.symm,ite_eq_left (rfl : j = j)] at h
    exact (T.height_pos j).ne' h
  have hp : 0 < (T.u j-w) ⬝ᵥ (T.u j-w) := lt_of_le_of_ne
    (sum_nonneg fun _ _ => mul_self_nonneg _) (fun he => hne (dotProduct_self_eq_zero.mp he.symm))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,T.unit,hw,hw',dotProduct_comm (T.u j) w,hw'] at hp
  linarith only [hp]

end PachSelection.FacetSimplex
