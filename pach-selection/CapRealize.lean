module

public import CapCells
public import CapPosition

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset WithLp
variable {k n : ℕ} {α : Type} [Fintype α]
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

omit [Fintype α] in
lemma General.inj {x : α → E} (hg : General (lift ∘ x)) (hk : 1 ≤ k) : Function.Injective x := by
  classical
  intro i j h
  have he : ({i,j} : Finset α).card ≤ k+1 :=
    (card_insert_le _ _).trans (by rw [card_singleton]; omega)
  exact (hg _ he).injOn (by simp) (by simp) (congrArg lift h)

omit [Fintype α] in
theorem General.affine_independent {x : α → E} (hg : General (lift ∘ x)) (e : ι ↪ α) :
    AffineIndependent ℝ (x ∘ e) := by
  classical
  have h : LinearIndepOn ℝ (lift ∘ x) (Set.range e) := by
    have hi := hg (univ.image e) (card_image_le.trans (by simp))
    rwa [coe_image,coe_univ,Set.image_univ] at hi
  have hind := (linearIndepOn_range_iff e.injective _).mp h
  rw [affineIndependent_iff_of_fintype]
  intro a ha he
  apply Fintype.linearIndependent_iff.mp hind a
  rw [weightedVSub_eq_linear_combination univ (p:=x ∘ e) ha] at he
  ext j
  cases j using Fin.cases with
  | zero => simpa [lift,WithLp.ofLp_sum] using ha
  | succ j => simpa [lift,WithLp.ofLp_sum] using congrArg (fun y : E => y j) he

omit [Fintype α] in
private theorem general_lift {y : α → F} (h : ∀ i, y i ∈ source k) (hg : General y) :
    General (lift ∘ (affine ∘ y)) := by
  intro S hs
  have he (i : ↥(↑S : Set α)) : (y i.val 0)⁻¹ • y i.val = lift (affine (y i.val)) := by
    exact (inv_smul_eq_iff₀ (axis (h i.val)).ne').mpr (recover (h i.val)).symm
  let u (i : ↥(↑S : Set α)) := Units.mk0 ((y i.val 0)⁻¹) (inv_ne_zero (axis (h i.val)).ne')
  have hi := (hg S hs).linearIndependent.units_smul u
  change LinearIndependent ℝ (fun i : ↥(↑S : Set α) => (y i.val 0)⁻¹ • y i.val) at hi
  simp_rw [he] at hi
  exact hi

/-- Every label is realized in its prescribed component of the *same*
    finite grid. General position ranges across all colors simultaneously. -/
theorem realize (hk : 63 ≤ k) (P : Partition k α) (A : Allocation (P.weight (color hk).μ) n)
    {K : Set E} (hc : IsCompact K) (hK : (color hk).μ Kᶜ = 0) :
    ∃ x : ι × Fin n → E, General (lift ∘ x) ∧
      ∀ a, x a ∈ K ∧ P.tag (x a) = A.cell a.2 := by
  let C := color hk
  let B (i : Fin n) := K ∩ P.piece (A.cell i)
  have hb (i : Fin n) : C.μ (B i) ≠ 0 := by
    intro h
    have hz : C.μ (P.piece (A.cell i)) = 0 := measure_mono_null
      (show P.piece (A.cell i) ⊆ Kᶜ ∪ B i from fun x hx =>
        (em (x ∈ K)).elim (fun h' => Or.inr ⟨h',hx⟩) Or.inl) (measure_union_null hK h)
    exact (A.pos i).ne' (by change (C.μ _).toReal = 0; rw [hz,ENNReal.toReal_zero])
  let H (a : ι × Fin n) := source k ∩ affine ⁻¹' B a.2
  have hh (a : ι × Fin n) : volume (H a) ≠ 0 := by
    intro hz
    apply hb a.2
    change law k (B a.2) = 0
    have meas : MeasurableSet (B a.2) := hc.measurableSet.inter (P.measurable (A.cell a.2))
    rw [law_apply meas]
    exact (congrArg ((volume (source k))⁻¹ * ·) hz).trans (mul_zero _)
  obtain ⟨y,hy,yg⟩ := joint H hh
  exact ⟨affine ∘ y,general_lift (fun i => (hy i).1) yg,fun i => (hy i).2⟩

end PachSelection.LiftBound.Cap
