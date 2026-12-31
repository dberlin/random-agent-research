module

public import CapRealize
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory OrthantWitness WithLp
variable {k : ℕ} {M : ℝ} {α : Type}
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

private lemma injective_direction : Function.Injective (direction (k:=k)) := by
  intro x y e
  have h : ‖lift x‖⁻¹ • lift x = ‖lift y‖⁻¹ • lift y := congrArg Subtype.val e
  have eq : ‖lift x‖⁻¹ = ‖lift y‖⁻¹ := by
    simpa [lift] using congrArg (fun z : F => z 0) h
  rw [eq] at h
  have same := smul_right_injective _ (inv_ne_zero (lift_pos y).ne') h
  ext i
  simpa [lift] using congrArg (fun z : F => z i.succ) same

/-- A positive cell gives a positive ambient set of potential directions.
    No lower density or support interior is required. -/
lemma cell_sector (C : CompactColor k) (hC : DensityBound C M) {B : Set E}
    (hb : MeasurableSet B) (hp : C.μ B ≠ 0) : volume (sector (direction '' B)) ≠ 0 := by
  have hm := (continuous_direction.measurableEmbedding injective_direction).measurableSet_image' hb
  have h := hC _ hm
  rw [Set.preimage_image_eq _ injective_direction] at h
  intro bad
  have e := sector_mass (Nat.succ_pos k) hm
  rw [Measure.real,bad,ENNReal.toReal_zero] at e
  have hz := (mul_eq_zero.mp e.symm).resolve_left (ballKappa_pos (Nat.succ_pos k)).ne'
  rw [hz,mul_zero] at h
  exact (ENNReal.toReal_pos hp (measure_ne_top _ _)).not_ge h

private lemma sector_representative {B : Set E} {y : F} (hy : y ∈ sector (direction '' B)) :
    ∃ x ∈ B, ∃ t : ℝ, 0 < t ∧ t • y = lift x := by
  obtain ⟨t,ht,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩ := hy
  refine ⟨x,hx,‖lift x‖/t,div_pos (lift_pos x) ht.1,?_⟩
  rw [smul_smul,div_mul_cancel₀ _ ht.1.ne']
  exact smul_inv_smul₀ (lift_pos x).ne' _

/-- Distinct cells, distinct laws and repetitions of a cell are all
    allowed. General position holds over the entire index population. -/
theorem generic_cells [Fintype α] (C : α → CompactColor k) (hC : ∀ i, DensityBound (C i) M)
    (B : α → Set E) (hb : ∀ i, MeasurableSet (B i)) (hp : ∀ i, (C i).μ (B i) ≠ 0) :
    ∃ x : α → E, General (lift ∘ x) ∧ ∀ i, x i ∈ B i := by
  obtain ⟨y,hy,hg⟩ := joint (fun i => sector (direction '' B i))
    (fun i => cell_sector (C i) (hC i) (hb i) (hp i))
  choose x hx t ht he using fun i => sector_representative (hy i)
  refine ⟨x,?_,hx⟩
  intro S hs
  let u (i : ↥(↑S : Set α)) := Units.mk0 (t i.val) (ht i.val).ne'
  have h := (hg S hs).linearIndependent.units_smul u
  change LinearIndependent ℝ (fun i : ↥(↑S : Set α) => t i.val • y i.val) at h
  simp_rw [he] at h
  exact h

end PachSelection.LiftBound.Cap
