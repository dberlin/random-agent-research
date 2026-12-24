module

public import Envelope
public import RigidBlocks
public import Sections

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Proxy
variable {I V F J : Type} [Field F] [Fintype V]

private theorem annihilator (W : Submodule F (V → F)) (S : Finset V)
    (large : Module.finrank F W < S.card) :
    ∃ u ∈ S, ∃ a : V → F, a u = 1 ∧ (∀ v ∉ S, a v = 0) ∧
      ∀ (E : Type) [Field E] (g : F →+* E), ∀ y ∈ extendSpace g W,
        (fun v => g (a v)) ⬝ᵥ y = 0 := by
  let b := Module.finBasis F W
  let B (j : Fin (Module.finrank F W)) (v : V) := if v ∈ S then (b j).val v else 0
  obtain ⟨p, hp, u, hu, ne⟩ := excess_relation B S (by simpa using large)
  let a (v : V) := if v ∈ S then (p u)⁻¹ * p v else 0
  have ha (j : Fin (Module.finrank F W)) : a ⬝ᵥ (b j).val = 0 := by
    simpa only [a, dotProduct, B, Finset.mul_sum, ite_mul, mul_ite, mul_assoc, mul_zero, zero_mul]
      using congrArg ((p u)⁻¹ * ·) (hp j)
  have all (y : W) : a ⬝ᵥ y.val = 0 := by
    have e := congrArg W.subtype (b.sum_repr y)
    rw [map_sum] at e
    simp only [map_smul] at e
    rw [← show (∑ j, b.repr y j • (b j).val) = y.val from e]
    simp only [dotProduct_sum, dotProduct_smul, ha, smul_zero, Finset.sum_const_zero]
  refine ⟨u, hu, a, by simp [a, hu, ne], fun v hv => by simp [a, hv], ?_⟩
  intro E _ g y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨z, rfl⟩ := h
    simpa only [dotProduct, map_sum, map_mul, map_zero] using congrArg g (all z)
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

variable [Fintype I] [Fintype J]

def SameRigid (q : ℕ) (T U : J → Table I V F) (S : I → Finset V) : Prop :=
  ∀ R : I → Finset V, (∀ i, R i ⊆ S i) →
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
    ∀ (p : Fin l → Pattern I) (f : Fin l → I → V → E),
      ∀ t, Rigid (fun x => ∑ j, c j * g (T j x)) p f R t ↔
        Rigid (fun x => ∑ j, c j * g (U j x)) p f R t

theorem rigid_compress [Nonempty V] {W : I → Submodule F (V → F)} {T : J → Table I V F}
    {B : I → Finset V} (start : Decodes W T B) (t : ℕ) :
    ∃ (S : I → Finset V) (U : J → Table I V F),
      (∀ i, S i ⊆ B i) ∧ (∀ i, (S i).card ≤ Fintype.card J * cost (t+1) (Fintype.card I - 1)) ∧
      Decodes W U S ∧ (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧ SameRigid (t+1) T U S := by
  apply compress_by start _ (SameRigid (t+1) T) (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl)
  intro U S same s large
  obtain ⟨Y, bound, cover⟩ := envelope U s t
  obtain ⟨u, hu, a, one, supp, kill⟩ := annihilator Y (S s) (bound.trans_lt large)
  refine ⟨u, hu, a, one, supp, fun b off R sub E _ g c l hl p f trace => ?_⟩
  have inside : R s ⊆ (S s).erase u := by simpa only [Function.update_self] using sub s
  have smaller (i : I) : R i ⊆ S i := by
    by_cases e : i = s
    · subst i; exact inside.trans (Finset.erase_subset _ _)
    · simpa only [Function.update_of_ne e] using sub i
  rw [mix_cut]
  refine (same R smaller E g c l hl p f trace).trans (rigid_cut s _ _ (fun hn G H dep out y mem =>
    kill E g y (cover E g c (Nat.le_of_lt_succ hn) G H dep out y mem)) hl p f R trace ?_)
  intro v hv
  obtain ⟨ne, h⟩ := Finset.mem_erase.mp (inside hv)
  exact (congrArg g (off v h ne)).trans (map_zero g)

namespace Rectangular
variable {X : I → Type} {l : ℕ}

def Rigid (T : (∀ i, X i) → F) (p : Fin l → Pattern I) (f : Fin l → ∀ i, X i → F)
    (S : ∀ i, Finset (X i)) (trace : Fin l → Finset I → (∀ i, X i) → F) : Prop :=
  ∃ u : Fin l → Finset I → (∀ i, X i) → F,
    (∀ j B, B ∈ (p j).parts → ∀ x y, (∀ i ∈ B, x i = y i) → u j B x = u j B y) ∧
    (∀ x, T x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
    (∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x = f j i (x i)) ∧
    ∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → u j B x = trace j B x

variable [∀ i, Nonempty (X i)]

omit [Fintype I] in
private theorem rigid_pad (T : (∀ i, X i) → F) (p : Fin l → Pattern I)
    (f : Fin l → ∀ i, X i → F) (S : ∀ i, Finset (X i))
    (trace : Fin l → Finset I → (∀ i, X i) → F) (B : I → Finset (∀ i, X i))
    (diag : ∀ i v, Rect.embed i v ∈ B i ↔ v ∈ S i)
    (proj : ∀ i, ∀ w ∈ B i, w i ∈ S i) : Rigid T p f S trace ↔
      Block.Rigid (Rect.pad T) p (fun j i w => f j i (w i)) B (fun j C => Rect.pad (trace j C)) := by
  constructor
  · rintro ⟨a, dep, eq, fix, pins⟩
    refine ⟨fun j C => Rect.pad (a j C), ?_, fun x => eq _, fun j i hi x => fix j i hi _, ?_⟩
    · exact fun j C h x y e => dep j C h _ _ fun i hi => congrFun (e i hi) i
    · exact fun j C h x hx => pins j C h _ fun i hi => proj i _ (hx i hi)
  · rintro ⟨a, dep, eq, fix, pins⟩
    refine ⟨fun j C x => a j C (fun i => Rect.embed i (x i)), ?_, ?_, ?_, ?_⟩
    · exact fun j B h x y e => dep j B h _ _ fun i hi => congrArg (Rect.embed i) (e i hi)
    · intro x
      simpa only [Rect.pad, Rect.embed, Function.update_self] using eq (fun i => Rect.embed i (x i))
    · intro j i hi x
      simp only [fix j i hi, Rect.embed, Function.update_self]
    · intro j C h x hx
      simpa only [Rect.pad, Rect.embed, Function.update_self] using
        pins j C h (fun i => Rect.embed i (x i)) (fun i hi => (diag i _).mpr (hx i hi))

/-- A single box and linear sections preserve every prescribed singleton block in
all short partition lists, not just the lists realizing minimum rank. -/
theorem rigid_sections [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F) (q : ℕ) (hq : 0 < q) :
    ∃ (S : ∀ i, Finset (X i)) (U : J → (∀ i, X i) → F),
      (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧
      (∀ i, ∃ D : Decoder F (S i), ∀ j x, D.lift (fun v => U j (Function.update x i v)) (x i) = U j x) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ (p : Fin l → Pattern I) (f : Fin l → ∀ i, X i → E),
      ∀ trace, Rigid (fun x => ∑ j, c j * g (T j x)) p f S trace ↔
        Rigid (fun x => ∑ j, c j * g (U j x)) p f S trace := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨B, P, sub, size, dec, agree, same⟩ := rigid_compress (Rect.initial T) t
  obtain ⟨S, U, size', agree', dec', eq, image⟩ := Rect.unpad T sub size dec agree
  have proj (i : I) (w) (hw : w ∈ B i) : w i ∈ S i := by
    rw [image]; exact Finset.mem_image_of_mem _ hw
  have diag (i : I) (v : X i) : Rect.embed i v ∈ B i ↔ v ∈ S i := by
    constructor
    · intro h; simpa only [Rect.embed, Function.update_self] using proj i _ h
    · rw [image]; intro h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (sub i hw)
      simpa only [Rect.embed, Function.update_self] using hw
  refine ⟨S, U, size', agree', dec', ?_⟩
  intro E _ g c l hl p f trace
  rw [rigid_pad _ _ _ _ _ B diag proj, rigid_pad _ _ _ _ _ B diag proj]
  have h := same B (fun _ => Finset.Subset.refl _) E g c l hl p (fun j i w => f j i (w i))
    (fun j C => Rect.pad (trace j C))
  simp only [eq] at h
  exact h

#check rigid_sections
#print axioms rigid_sections
end Rectangular
#print axioms rigid_compress
end SliceCore.Block
