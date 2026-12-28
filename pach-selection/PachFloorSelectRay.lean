module

public import PachFloorSelectFiber
public import PachLightBasic
public import PachRayTransport
public import PachRay

@[expose] public section
noncomputable section
namespace PachSelection
open Matrix Finset Submodule
open scoped Classical

variable {d : ℕ} {η : Fin d → Type*}
  (X : ∀ i, η i → Fin d → ℝ)
  (hd : ∀ J : ∀ i, η i, (Matrix.of fun i => X i (J i)).det ≠ 0)

private def starReindex (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Option {l // l ≠ i}) where
  toFun := chartRow i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem starReindex_injective (i : Fin d) : Function.Injective (starReindex i) := by
  intro x y h
  funext j
  obtain ⟨l,rfl⟩ := (Equiv.optionSubtypeNe i).surjective j
  exact congrArg (fun v => v.ofLp l) h

/-- Transfer coefficients in the omitted-row chart to the original row order. -/
theorem chartRows_pad (i : Fin d) (J : ∀ l, η l) (z : ShiftSpace i) :
    chartRow i (lightPad i z ᵥ* (Matrix.of fun l => X l (J l))) =
      ∑ l, z l • chartRows X i J l := by
  change starReindex i _ = _
  rw [vecMul_eq_sum,Fintype.sum_eq_add_sum_subtype_ne _ i,lightPad_self,zero_smul,zero_add,map_sum]
  exact sum_congr rfl fun j _ => by rw [lightPad_other,map_smul]; rfl

include hd in
theorem chartRow_transverse (i : Fin d) (J : ∀ l, η l) (j : η i) :
    chartRow i (X i j) ∉ span ℝ (Set.range (chartRows X i J)) := by
  apply ((chartCoordinates X i J hd).det_ne_zero_iff _).mp
  have he : chartRows X i (Function.update J i j) = chartRows X i J := by
    funext l
    simp only [chartRows,Function.update_of_ne l.property]
  have h := chartRows_det X i (Function.update J i j)
  rw [he,Function.update_self] at h
  rw [h]
  exact hd _

variable [∀ i, Fintype (η i)]

/-- Same sign makes the rescaling positive; the directed neighbor test
bounds every off-diagonal coefficient in the original ambient row order. -/
theorem star_rescale (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (i : Fin d) (J : ∀ l, η l) (j : η i)
    (hj : j ∈ (frameChart X i J hd).starRows (J i)) :
    ∃ (s : ℝ) (e : Fin d → ℝ), 0 < s ∧ e i = 0 ∧
      (∀ l, i ≠ l → |e l| < 1 / (2 * (Fintype.card (Fin d) : ℝ))) ∧
      s • X i j = X i (J i) + e ᵥ* (Matrix.of fun l => X l (J l)) := by
  let C := chartCoordinates X i J hd
  let x := chartRow i (X i (J i))
  let y := chartRow i (X i j)
  let z := C.t x • (C.w y - C.w x)
  have hx := chartRow_transverse X hd i J (J i)
  have hy := chartRow_transverse X hd i J j
  obtain ⟨_,hs,hr⟩ := mem_filter.mp hj
  have sign : C.sgn x = C.sgn y := hs.symm
  refine ⟨_,lightPad i z,C.ratio_pos hx hy sign,lightPad_self _ _,?_,?_⟩
  · intro l hil
    let m : {l // l ≠ i} := ⟨l,Ne.symm hil⟩
    have dim : (Fintype.card {l // l ≠ i}:ℝ) + 1 = (Fintype.card (Fin d):ℝ) := by
      rw [← Nat.cast_add_one,← Fintype.card_option,Fintype.card_congr (Equiv.optionSubtypeNe i)]
    change dist (C.w y).ofLp (C.w x).ofLp < 2*(C.height x / (4*((Fintype.card {l // l ≠ i}:ℝ)+1))) at hr
    have hu' : ‖x‖ = 1 := chartRow_unit i _ (hu i (J i))
    rw [dim,C.height_eq_inv_abs x hu' hx,dist_eq_norm] at hr
    have hm := (norm_le_pi_norm ((C.w y).ofLp - (C.w x).ofLp) m).trans_lt hr
    rw [Real.norm_eq_abs,Pi.sub_apply] at hm
    have ht : 0 < |C.t x| := abs_pos.mpr (mt (C.t_eq_zero_iff x).mp hx)
    change |lightPad i z m| < _
    rw [lightPad_other]
    change |C.t x * (C.w y m - C.w x m)| < _
    rw [abs_mul]
    refine (mul_lt_mul_of_pos_left hm ht).trans_eq ?_
    have hcard : 0 < (Fintype.card (Fin d):ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    field_simp
    norm_num
  · apply starReindex_injective i
    rw [map_smul,map_add]
    have e := C.rescale hx hy
    rw [C.rows_apply] at e
    exact e.trans (congrArg (x + ·) (chartRows_pad X i J z).symm)

theorem star_hasCommonRay [NeZero d] (hu : ∀ i j, X i j ⬝ᵥ X i j = 1) (J : ∀ i, η i) :
    HasCommonRay X (fun i => (frameChart X i J hd).starRows (J i)) := by
  let D := Matrix.of fun i => X i (J i)
  let T := fun i => (frameChart X i J hd).starRows (J i)
  let K := {L : ∀ i, η i // ∀ i, L i ∈ T i}
  let R := fun L : K => Matrix.of fun i => X i (L.val i)
  have hD : LinearIndependent ℝ D.row := by
    apply vecMul_injective_iff.mp
    exact vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (hd J)))
  have h := commonPositiveRay D hD R (by
    intro L i
    obtain ⟨s,e,hs,he,hb,hr⟩ := star_rescale X hd hu i J _ (L.property i)
    exact ⟨s,e,hs,he,fun l h => (hb l h).le,hr⟩)
  exact ⟨1 ᵥ* D,fun L hL => h.2 ⟨L,hL⟩⟩

#check chartRows_pad
#check chartRow_transverse
#check star_rescale
#check star_hasCommonRay
#print axioms chartRows_pad
#print axioms chartRow_transverse
#print axioms star_rescale
#print axioms star_hasCommonRay

end PachSelection
