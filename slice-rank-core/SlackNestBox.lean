module

public import SectionDecode

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Proxy
variable {I F E : Type} [Field F] [Field E] {X : I → Type}

/-- A physical box together with its chosen sections of coordinate restriction. -/
structure Box (F : Type) [Field F] (X : I → Type) where
  letters : ∀ i, Finset (X i)
  decoder : ∀ i, Decoder F (letters i)

namespace Box
variable {A B C : Box F X}

/-- These are just the two protections required in the one-step construction. -/
structure Inside (A B : Box F X) : Prop where
  coords : A.letters ≤ B.letters
  images : ∀ i, (A.decoder i).sectionMap.range ≤ (B.decoder i).sectionMap.range

theorem Inside.refl (A : Box F X) : A.Inside A := ⟨le_rfl, fun _ => le_rfl⟩

theorem Inside.trans (h : A.Inside B) (k : B.Inside C) : A.Inside C :=
  ⟨h.coords.trans k.coords, fun i => (h.images i).trans (k.images i)⟩

theorem Inside.absorb (h : A.Inside B) (i : I) :
    (A.decoder i).lift.comp (B.decoder i).lift = (A.decoder i).lift ∧
    (B.decoder i).lift.comp (A.decoder i).lift = (A.decoder i).lift := by
  constructor
  · exact LinearMap.ext fun y => (A.decoder i).localize _ _ fun v hv =>
      (B.decoder i).section_eq y v (h.coords i hv)
  · apply LinearMap.ext
    intro y
    obtain ⟨z,hz⟩ := h.images i (LinearMap.mem_range.mpr
      ⟨_, (A.decoder i).sectionMap_lift y⟩)
    rw [LinearMap.comp_apply, ← hz, ← (B.decoder i).sectionMap_lift]
    simp only [Decoder.sectionMap_restrict]

section
variable {V : Type} {S : Finset V}

/-- Interpolation uses only the retained letters, including when the side is empty. -/
theorem interpolate (D : Decoder F S) (y : V → F) :
    D.lift y = ∑ z ∈ S, y z • D.lift (Pi.single z 1) := by
  have eq : D.lift y = D.lift (∑ z ∈ S, y z • Pi.single z 1) := by
    apply D.localize
    intro v hv
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem v hv]
    · simp
    · intro w _ ne; simp [Pi.single_eq_of_ne ne.symm]
  rw [eq, map_sum]
  simp only [map_smul]

/-- The scalar extension used for the prescribed singleton factors. -/
def extendDecoder (g : F →+* E) (D : Decoder F S) : Decoder E S where
  lift := {
    toFun := fun y => ∑ z ∈ S, y z • (fun v => g (D.lift (Pi.single z 1) v))
    map_add' := by intro y z; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intro a y; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum] }
  localize := fun _ _ h => Finset.sum_congr rfl fun v hv => by rw [h v hv]
  section_eq := by
    intro y v hv
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      D.section_eq _ v hv, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem v hv]
    · simp
    · intro w _ ne; simp [Pi.single_eq_of_ne ne.symm]

theorem extend_lift (g : F →+* E) (D : Decoder F S) (y : V → F) :
    (extendDecoder g D).lift (fun v => g (y v)) = fun v => g (D.lift y v) := by
  rw [interpolate D y]
  funext v
  simp only [extendDecoder, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
end

def toField (A : Box F X) (g : F →+* E) : Box E X :=
  ⟨A.letters, fun i => extendDecoder g (A.decoder i)⟩

theorem Inside.toField (h : A.Inside B) (g : F →+* E) :
    (A.toField g).Inside (B.toField g) := by
  refine ⟨h.coords, ?_⟩
  intro i y hy
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  let w := (A.toField g).decoder i |>.sectionMap z
  refine LinearMap.mem_range.mpr ⟨_, ((B.toField g).decoder i).sectionMap_lift w |>.trans ?_⟩
  have fix (v : X i) := DFunLike.congr_fun (h.absorb i).2 (Pi.single v 1)
  unfold w Decoder.sectionMap
  rw [LinearMap.comp_apply]
  change (extendDecoder g (B.decoder i)).lift (∑ v ∈ A.letters i, _ •
    (fun t => g ((A.decoder i).lift (Pi.single v 1) t))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul, extend_lift]
  simp only [LinearMap.comp_apply] at fix
  rw [fix]

variable [Fintype I]

/-- The side cost does not include the number of axes. -/
def side (A : Box F X) : ℕ := Finset.univ.sup fun i => (A.letters i).card

theorem card_le_side (A : Box F X) (i : I) : (A.letters i).card ≤ A.side :=
  Finset.le_sup (f := fun i => (A.letters i).card) (Finset.mem_univ i)

/-- A missing grid predecessor imposes no protection and costs zero. -/
def empty (F : Type) [Field F] (X : I → Type) : Box F X :=
  ⟨fun _ => ∅, fun _ => ⟨0, fun _ _ _ => rfl, by simp⟩⟩

theorem side_empty : (empty F X).side = 0 := by simp [side, empty]

omit [Fintype I] in
theorem empty_inside (A : Box F X) : (empty F X).Inside A := by
  constructor
  · intro i; exact Finset.empty_subset _
  · intro i y hy
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
    exact Submodule.zero_mem _

#check Inside.absorb
#print axioms Inside.absorb
#check Inside.toField
#print axioms Inside.toField
end Box
end SliceCore.Block.Rectangular.Slack
