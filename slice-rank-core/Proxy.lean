module

public import Box

@[expose] public section
noncomputable section
namespace SliceCore.Proxy
open Classical

variable {I V F : Type} [Field F]

/-- Apply a single linear map to every fibre parallel to axis `s`. -/
def along (s : I) (L : (V → F) →ₗ[F] (V → F)) (T : (I → V) → F) (x : I → V) : F :=
  L (fun v => T (Function.update x s v)) (x s)

/-- Remove a single direction `b` using the normalized equation `a`. -/
def cut [Fintype V] (a b : V → F) : (V → F) →ₗ[F] (V → F) where
  toFun y := y - (a ⬝ᵥ y) • b
  map_add' y z := by rw [dotProduct_add, add_smul, add_sub_add_comm]
  map_smul' c y := by
    simp only [dotProduct_smul, RingHom.id_apply, smul_sub, smul_smul, smul_eq_mul]

/-- A linear decoder is a section of coordinate restriction. -/
structure Decoder (F : Type) [Field F] (S : Finset V) where
  lift : (V → F) →ₗ[F] (V → F)
  localize : ∀ y z, (∀ v ∈ S, y v = z v) → lift y = lift z
  section_eq : ∀ y, ∀ v ∈ S, lift y v = y v

variable {J : Type}

/-- Each decoder takes values in a prescribed linear space. This allows repeated
copies of a letter in a padded alphabet to remain identical. -/
def Decodes (W : I → Submodule F (V → F)) (U : J → (I → V) → F) (S : I → Finset V) : Prop :=
  ∀ i, ∃ D : Decoder F (S i), (∀ y, D.lift y ∈ W i) ∧ ∀ j, along i D.lift (U j) = U j

/-- Quantify over actual prescribed factors, not just the number in each slot. -/
def Same [Fintype I] [Fintype V] [Fintype J] (k : ℕ) (T U : J → (I → V) → F) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < k →
    ∀ (slot : Fin l → I) (f : Fin l → V → E),
      Vanishes (fun x => ∑ j, c j * g (T j x)) slot f ↔
      Vanishes (fun x => ∑ j, c j * g (U j x)) slot f

end SliceCore.Proxy
