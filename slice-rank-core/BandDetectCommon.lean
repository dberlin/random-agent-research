module

public import CrossDetect
public import SlotRead
public import SlotPresent
public import JointRestore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module TensorBasis Band.Geometry
variable {I V F J : Type} [Field F] {A : Finset I} {t q m n p : ℕ}

/-- The sharper height of Theorem 21 with the sector count of Theorem 18. -/
def bandCost (q : ℕ) : ℝ := 7193/24696 * √(4/27) * (q : ℝ)^3 * √q + 200 * (q : ℝ)^3

namespace TensorBasis
variable [Fintype J]

/-- The same compressed linear map detects all failures. Only the original
presentations are supplied; the product basis, downward pivots, faithful
initial singleton evaluations, and subsequent conditional maps are common
choices over the specified infinite subfield. -/
theorem common_band_probe (hq : 0 < q) (B : Subfield F) [Infinite B]
    (S : J → Submodule F (Grid m n p → F)) (T : J → Grid m n p → F)
    (H : ∀ j, Presentation (S j) (S j ⊔ Submodule.span F {T j}) q)
    (bad : ∀ j, T j ∉ S j) :
    ∃ P : (Grid m n p → F) →ₗ[F] (Output 4 q → F),
      (∀ j, P (T j) ∉ (S j).map P) ∧
      (∀ v : Grid m n p → F, (∀ i, v i ∈ B) → ∀ i, P v i ∈ B) ∧
      (Fintype.card (Output 4 q) : ℝ) ≤ bandCost q := by
  let : Infinite F := Infinite.of_injective (fun x : B => (x : F)) Subtype.val_injective
  let U j := S j ⊔ Submodule.span F {T j}
  cases isEmpty_or_nonempty J with
  | inl h =>
    obtain ⟨P,_,base,size⟩ := Band.Geometry.probe (C := 4) (by decide) hq B S U H
      (fun j => isEmptyElim j)
    exact ⟨P,fun j => isEmptyElim j,base,size⟩
  | inr h =>
    have : Nonempty (Grid m n p) := by
      obtain ⟨j⟩ := h
      by_contra! empty
      exact bad j ((Subsingleton.elim (T j) 0).symm ▸ (S j).zero_mem)
    obtain ⟨x,base,inj,best,G,init⟩ := Corner.Cross.common_best B S U H
    obtain ⟨P,test,over,size⟩ := Band.Geometry.probe (C := 4) (by decide) hq B _ _ G init
    refine ⟨P.comp (change x),?_,fun v hv => over _ (change_mem x B base v hv),size⟩
    rintro j ⟨v,hv,eq⟩
    have fail : change x (T j) ∉ (S j).map (change x) := by
      rintro ⟨w,hw,eq'⟩
      exact bad j (inj eq' ▸ hw)
    have aug : (U j).map (change x) = (S j).map (change x) ⊔ Submodule.span F {change x (T j)} := by
      unfold U
      rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    obtain ⟨i,⟨_,hi⟩,ne⟩ := Corner.Cross.detect (G j) (best j) fail aug _ (Submodule.mem_map_of_mem hv)
    have diff : change x (T j) - change x v ∈ (U j).map (change x) := by
      rw [aug]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_left (Submodule.mem_map_of_mem hv))
    exact ne (sub_eq_zero.mp (test j _ diff (by rw [map_sub]; exact sub_eq_zero.mpr eq.symm) i hi))

/-- Slot-family version, with no assumption about the singleton positions,
ambient grid dimensions, or the selected presentations. -/
theorem common_band_region (B : Subfield F) [Infinite B]
    (s : J → Fin t → Slot m n p F) (T : J → Grid m n p → F)
    (bad : ∀ j, T j ∉ generated (s j)) :
    ∃ P : (Grid m n p → F) →ₗ[F] (Output 4 (t+1) → F),
      (∀ j, P (T j) ∉ (generated (s j)).map P) ∧
      (∀ v : Grid m n p → F, (∀ i, v i ∈ B) → ∀ i, P v i ∈ B) ∧
      (Fintype.card (Output 4 (t+1)) : ℝ) ≤ bandCost (t+1) := by
  exact common_band_probe (Nat.succ_pos t) B (fun j => generated (s j)) T
    (fun j => Classical.choice (present_slots (s j) (T j))) bad

end TensorBasis

/-- The compressed three-arm budget applies directly to arbitrary finite
families of systems on three active axes, including all multipliers. -/
theorem band_probe [Fintype V] [Nonempty V] (three : A.card = 3) (t : ℕ)
    (B : Subfield F) [Infinite B] : Probes A V B t ⌊bandCost (t+1)⌋₊ := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp three
  intro J _ G T dep bad
  let e := (Fintype.equivFin V).symm
  let base : I → V := fun _ => Classical.arbitrary V
  let R := readThree (F := F) e a b c base
  choose s eq using fun j => read_slots e a b c base hab hac hbc (G j) ⟨T j,dep j,bad j⟩
  have fail (j) : R (T j) ∉ generated (s j) := by
    rw [← eq]
    rintro ⟨v,hv,h⟩
    exact bad j (readThree_inj e a b c base hab hac hbc ((G j).on_space hv) (dep j) h ▸ hv)
  obtain ⟨P,test,over,size⟩ := common_band_region B s (fun j => R (T j)) fail
  refine ⟨Output 4 (t+1),inferInstance,P.comp R,Nat.le_floor size,?_,fun v hv => over _ (fun _ => hv _)⟩
  rintro j ⟨v,hv,h⟩
  exact test j ⟨R v,by rw [← eq]; exact ⟨v,hv,rfl⟩,h⟩

#check common_band_probe
#print axioms common_band_probe
#check common_band_region
#print axioms common_band_region
#check band_probe
#print axioms band_probe
end SliceCore.Block
