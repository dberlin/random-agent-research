module

public import FaceRoundSupport

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {m r : ℕ} {X : ι → ι → ℝ}

def replace (p : ι → ℝ) (z : ↥(fractional p) → ℝ) :=
  p-liftTo (fractional p) (restrictTo (fractional p) p)+liftTo (fractional p) z

lemma replace_in (z : ↥(fractional p) → ℝ) {i : ι} (hi : i ∈ fractional p) :
    replace p z i = z ⟨i,hi⟩ := by
  rw [replace,Pi.add_apply,Pi.sub_apply,lift_in _ _ _ hi,lift_in _ _ _ hi,restrictTo,sub_self,zero_add]

lemma replace_out (z : ↥(fractional p) → ℝ) {i : ι} (hi : i ∉ fractional p) : replace p z i = p i := by
  rw [replace,Pi.add_apply,Pi.sub_apply,lift_out _ _ _ hi,lift_out _ _ _ hi,sub_zero,add_zero]

lemma replace_self (p : ι → ℝ) : replace p (restrictTo (fractional p) p) = p := sub_add_cancel _ _

lemma Feasible.replace_outcome (hp : Feasible m p) (hr : Feasible r (restrictTo (fractional p) p))
    {z : ↥(fractional p) → ℝ} (hz : Outcome r (restrictTo (fractional p) p) z) : Outcome m p (replace p z) := by
  refine ⟨⟨?_,?_⟩,?_,fun i hi => replace_out z hi⟩
  · intro i
    by_cases hi : i ∈ fractional p
    · rw [replace_in z hi]; exact hz.1.1 _
    rw [replace_out z hi]; exact hp.1 i
  · simp only [replace,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,lift_sum,hp.2,hr.2,hz.1.2,
      sub_add_cancel]
  intro i
  by_cases hi : i ∈ fractional p
  · rw [replace_in z hi]; exact hz.2.1 _
  rw [replace_out z hi]; exact hp.boundary hi

def firstForm (X : ι → ι → ℝ) (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := bilinear X v w
  map_add' v t := bilinear_add X v t w
  map_smul' a v := bilinear_scale X a v w

lemma restrict_quadratic (hs : ∀ i j, X i j = X j i) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (p : ι → ℝ) :
    ∃ (L' : (↥(fractional p) → ℝ) →ₗ[ℝ] ℝ) (c' : ℝ), ∀ z,
      quadratic X L c (replace p z) = quadratic (blockOf X (fractional p)) L' c' z := by
  let R := fractional p
  let d := p-liftTo R (restrictTo R p)
  let L' := (L+(2:ℝ) • firstForm X d).comp (liftTo R)
  refine ⟨L',quadratic X L c d,fun z => ?_⟩
  change quadratic X L c (d+liftTo R z) = quadratic (blockOf X R) L' (quadratic X L c d) z
  have he : L' z = L (liftTo R z)+2*bilinear X (liftTo R z) d := rfl
  rw [quadratic,quadratic,quadratic,he,map_add,bilinear_add,bilinear_symm hs d,
    bilinear_symm hs (liftTo R z) (d+liftTo R z),bilinear_add,bilinear_add,
    bilinear_symm hs d (liftTo R z),lift_form]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma block_test {q : ℕ} {b : ℝ} (R : Finset ι) (hn : ∀ i ∈ R, ∀ j ∈ R, 0 ≤ X i j)
    (h : ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ X i j) → mass X I ≤ b*I.card) :
    SmallBlocks (blockOf X R) q b := by
  intro I hi
  let e : ↥R ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have hh := h (I.map e) (by rw [card_map]; exact hi) (by
    intro i h₁ j h₂
    obtain ⟨a,_,rfl⟩ := mem_map.mp h₁
    obtain ⟨d,_,rfl⟩ := mem_map.mp h₂
    exact hn _ a.property _ d.property)
  simp only [mass,sum_map,card_map] at hh
  exact hh

end PachSelection.GramLift.Rounding
