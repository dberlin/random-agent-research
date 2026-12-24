module

public import Pivot
public import DecoderStep
public import CutSemantics

@[expose] public section
noncomputable section
namespace SliceCore.Proxy
open Classical
variable {I V J F : Type} [Field F] [Fintype I] [Fintype V] [Fintype J] {k : ℕ}

omit [Fintype I] in
theorem mix_cut (U : J → (I → V) → F) (s : I) (a b : V → F)
    {E : Type} [Field E] (g : F →+* E) (c : J → E) :
    (fun x => ∑ j, c j * g (along s (cut a b) (U j) x)) =
      along s (cut (fun v => g (a v)) (fun v => g (b v))) (fun x => ∑ j, c j * g (U j x)) := by
  funext x
  simp only [along, cut, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_sub, map_mul, dotProduct, map_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem same_cut {U : J → (I → V) → F} {s : I} {a : V → F} (h : Universal k U s a)
    (b : V → F) : Same k U (fun j => along s (cut a b) (U j)) := by
  intro E _ g c l hl slot f
  rw [mix_cut]
  exact cut_iff s _ _ (fun loc d => h E g c loc d) hl slot f

omit [Fintype J] in
/-- Shrinking only the active coordinates keeps the old sections' range constraints.
The reconstructed tables agree with the input on the final physical box. -/
theorem compress_by {W : I → Submodule F (V → F)} {T : J → (I → V) → F}
    {B : I → Finset V} (start : Decodes W T B) (width : ℕ)
    (P : (J → (I → V) → F) → (I → Finset V) → Prop) (init : P T B)
    (step : ∀ U S, P U S → ∀ s : I, width < (S s).card →
      ∃ u ∈ S s, ∃ a : V → F, a u = 1 ∧ (∀ v ∉ S s, a v = 0) ∧
        ∀ b, (∀ v ∈ S s, v ≠ u → b v = 0) →
          P (fun j => along s (cut a b) (U j)) (Function.update S s ((S s).erase u))) :
    ∃ (S : I → Finset V) (U : J → (I → V) → F),
      (∀ i, S i ⊆ B i) ∧ (∀ i, (S i).card ≤ width) ∧
      Decodes W U S ∧ (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧ P U S := by
  let good (S : I → Finset V) := (∀ i, S i ⊆ B i) ∧ ∃ U, Decodes W U S ∧
    (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧ P U S
  let boxes := Finset.univ.filter good
  have full : boxes.Nonempty := by
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Finset.Subset.refl _,
      T, start, fun _ _ _ => rfl, init⟩⟩
  obtain ⟨S, hS, least⟩ := boxes.exists_min_image (fun S => ∑ i, (S i).card) full
  obtain ⟨sub, U, dec, agree, same⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S, U, sub, fun s => le_of_not_gt fun large => ?_, dec, agree, same⟩
  obtain ⟨u, hu, a, one, supp, univ⟩ := step U S same s large
  obtain ⟨b, off, dec'⟩ := decoder_step dec s u hu a one supp
  let R := Function.update S s ((S s).erase u)
  have smaller (i : I) : R i ⊆ S i := by
    by_cases e : i = s
    · subst i; rw [show R s = (S s).erase u from Function.update_self _ _ _]
      exact Finset.erase_subset _ _
    · simp [R, e]
  have ok : good R := by
    refine ⟨fun i => (smaller i).trans (sub i), _, dec', ?_, ?_⟩
    · intro j x hx
      have h : x s ∈ (S s).erase u := by simpa only [R, Function.update_self] using hx s
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
      change U j (Function.update x s (x s)) - _ * b (x s) = _
      rw [Function.update_eq_self, off _ mem ne, mul_zero, sub_zero]
      exact agree _ _ fun i => smaller i (hx i)
    · exact univ b off
  apply (least R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩)).not_gt
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (smaller i))
  exact ⟨s, Finset.mem_univ _, by simp only [R, Function.update_self]; exact Finset.card_erase_lt_of_mem hu⟩

theorem compress {W : I → Submodule F (V → F)} {T : J → (I → V) → F}
    {B : I → Finset V} (start : Decodes W T B) (k : ℕ) :
    ∃ (S : I → Finset V) (U : J → (I → V) → F),
      (∀ i, S i ⊆ B i) ∧ (∀ i, (S i).card ≤ Fintype.card J * bound k (Fintype.card I - 1)) ∧
      Decodes W U S ∧ (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧ Same k T U := by
  apply compress_by start _ (fun U _ => Same k T U) (fun _ _ _ _ _ _ _ _ => Iff.rfl)
  intro U S same s large
  obtain ⟨u, hu, a, one, supp, univ⟩ := pivot U s (S s) large
  refine ⟨u, hu, a, one, supp, fun b _ E _ g c l hl slot f => ?_⟩
  exact (same E g c l hl slot f).trans (same_cut univ b E g c l hl slot f)

#print axioms compress_by
#print axioms same_cut
#print axioms compress
end SliceCore.Proxy
