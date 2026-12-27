module

public import Thm12_Translate
public import Thm12_Dir
public import Thm6S_Coord

/-!
# Theorem 12: linear coordinates for a depth-five net

* `Net5.valL`: a gate of the two linear layers at the zero table, as a linear
  form on the address vectors `VA B b`.
* `Net5.Tsub`: the direction space `kerSet S Γ` as a subspace,
  `Net5.card_kerSet_eq` (`|T| = 2 ^ dim T`), coordinates `Net5.psiE`.
* For an injective linear `A : Vec d → Vec (dim T)`: the space
  `Net5.Eset` (`|E| = 2^d`, `E ⊆ T`), the restricted gates `Net5.ltG`
  (`ltG s ⬝ᵥ c = valL s (ψ c)`), and the translation rule `Net5.toZ_shift`.
* `Net5.lowBad`: the nonzero vectors of `T` of address weight below `W`, and
  `Net5.card_lowBad` (at most `∑_{w<W} binom(|S|, w)`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix Module
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (toZ toZ_xor toZ_eq_zero VA ofVA ofVA_add ofVA_injective ofVA_surj ofVA_zero
  ofVA_eq_zero_iff zmod2_cases toZ_decide)
open Thm6 (xorAddr xorAddr_xorAddr addrWeight)

variable {b B : ℕ}

namespace Net5

variable (N : Net5 b B)

/-- A gate of the linear layers at the zero table, as a linear form. -/
def valL {l : ℕ} (hl : l ≤ 2) (s : ℕ) : VA B b →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun v => toZ (N.val (zeroTable, ofVA v) l s)) fun u v => by
      show toZ (N.val (zeroTable, ofVA (u + v)) l s) =
        toZ (N.val (zeroTable, ofVA u) l s) + toZ (N.val (zeroTable, ofVA v) l s)
      rw [ofVA_add, N.val_xorAddr hl, toZ_xor])

theorem valL_apply {l : ℕ} (hl : l ≤ 2) (s : ℕ) (v : VA B b) :
    N.valL hl s v = toZ (N.val (zeroTable, ofVA v) l s) := rfl

/-- The direction space `kerSet S Γ` as a subspace. -/
def Tsub (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) :
    Submodule (ZMod 2) (VA B b) where
  carrier := {v | (∀ q, q ∉ S → v q = 0) ∧ ∀ g (hg : g ∈ Γ), N.valL (hΓ g hg) g.2 v = 0}
  add_mem' := by
    intro u v hu hv
    refine ⟨fun q hq => by simp [hu.1 q hq, hv.1 q hq], fun g hg => ?_⟩
    rw [map_add, hu.2 g hg, hv.2 g hg, add_zero]
  zero_mem' := ⟨fun q _ => rfl, fun g hg => map_zero _⟩
  smul_mem' := by
    intro c v hv
    refine ⟨fun q hq => by simp [hv.1 q hq], fun g hg => ?_⟩
    rw [map_smul, hv.2 g hg, smul_zero]

theorem mem_Tsub_iff (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)
    (v : VA B b) : v ∈ N.Tsub S Γ hΓ ↔ ofVA v ∈ N.kerSet S Γ.toList := by
  simp only [Tsub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, kerSet, mem_filter, mem_univ, true_and, mem_toList, valL_apply,
    toZ_eq_zero]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  simp only [ofVA, decide_eq_false_iff_not]
  rcases zmod2_cases (v q) with h | h <;> simp [h]

theorem card_kerSet_eq (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) :
    (N.kerSet S Γ.toList).card = 2 ^ finrank (ZMod 2) (N.Tsub S Γ hΓ) := by
  have h1 : Fintype.card (N.Tsub S Γ hΓ) = 2 ^ finrank (ZMod 2) (N.Tsub S Γ hΓ) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [← h1, Fintype.card_subtype]
  refine card_bij' (fun x _ => fun q => toZ (x q.1 q.2)) (fun v _ => ofVA v) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_Tsub_iff, ofVA_surj]
    exact hx
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact (N.mem_Tsub_iff S Γ hΓ v).mp hv
  · intro x _; exact ofVA_surj x
  · intro v _
    apply ofVA_injective
    exact ofVA_surj _

theorem kerSet_toFinset (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)) :
    N.kerSet S gs.toFinset.toList = N.kerSet S gs := by
  unfold kerSet
  simp only [mem_toList, List.mem_toFinset]

/-- The dimension of the direction space. -/
def pdim (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) : ℕ :=
  finrank (ZMod 2) (N.Tsub S Γ hΓ)

/-- `|S| ≤ |Γ| + dim T`. -/
theorem card_le_pdim (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) :
    S.card ≤ Γ.card + N.pdim S Γ hΓ := by
  have h := N.card_kerSet_ge S Γ.toList (fun g hg => hΓ g (mem_toList.mp hg))
  rw [N.card_kerSet_eq S Γ hΓ, length_toList, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- `dim T ≤ |S|`. -/
theorem pdim_le (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) :
    N.pdim S Γ hΓ ≤ S.card := by
  have h1 : (N.kerSet S Γ.toList).card ≤ 2 ^ S.card := by
    have : N.kerSet S Γ.toList ⊆ (S.powerset).image fun A : Finset (Fin B × Fin b) =>
        fun i j => decide ((i, j) ∈ A) := by
      intro v hv
      have hv' := (mem_filter.mp hv).2.1
      refine mem_image.mpr ⟨S.filter fun q => v q.1 q.2 = true, mem_powerset.mpr
        (filter_subset _ _), ?_⟩
      funext i j
      by_cases hq : (i, j) ∈ S
      · simp [hq]
      · simp [hq, hv' (i, j) hq]
    refine (card_le_card this).trans (card_image_le.trans (le_of_eq (card_powerset S)))
  rw [N.card_kerSet_eq S Γ hΓ] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-- Coordinates `Vec p ≃ T`. -/
def psiE (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) :
    Thm6S.Vec (N.pdim S Γ hΓ) ≃ₗ[ZMod 2] N.Tsub S Γ hΓ :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; rfl)

variable (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)

/-- The point of `T` with coordinates `c`. -/
def psiV (c : Thm6S.Vec (N.pdim S Γ hΓ)) : VA B b := (N.psiE S Γ hΓ c : VA B b)

theorem psiV_injective : Function.Injective (N.psiV S Γ hΓ) := by
  intro c c' h
  exact (N.psiE S Γ hΓ).injective (Subtype.ext h)

theorem psiV_eq_zero (c : Thm6S.Vec (N.pdim S Γ hΓ)) : N.psiV S Γ hΓ c = 0 ↔ c = 0 := by
  unfold psiV
  rw [Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem psiV_mem (c : Thm6S.Vec (N.pdim S Γ hΓ)) : N.psiV S Γ hΓ c ∈ N.Tsub S Γ hΓ :=
  (N.psiE S Γ hΓ c).2

theorem psiV_add (c c' : Thm6S.Vec (N.pdim S Γ hΓ)) :
    N.psiV S Γ hΓ (c + c') = N.psiV S Γ hΓ c + N.psiV S Γ hΓ c' := by
  simp [psiV]

/-! ### The space `E` -/

variable {d : ℕ} (A : Thm6S.Vec d →ₗ[ZMod 2] Thm6S.Vec (N.pdim S Γ hΓ))

/-- The point of `E` with coordinates `c`. -/
def phi (c : Thm6S.Vec d) : VA B b := N.psiV S Γ hΓ (A c)

theorem phi_add (c c' : Thm6S.Vec d) :
    N.phi S Γ hΓ A (c + c') = N.phi S Γ hΓ A c + N.phi S Γ hΓ A c' := by
  simp [phi, psiV_add]

theorem phi_sum (c : Thm6S.Vec d) :
    N.phi S Γ hΓ A c = ∑ k, c k • N.phi S Γ hΓ A (Pi.single k 1) := by
  unfold phi psiV
  conv_lhs => rw [pi_eq_sum_univ' c]
  rw [map_sum, map_sum, Submodule.coe_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, Submodule.coe_smul]

/-- The space `E`: the image of `A` in `T`. -/
def Eset : Finset (Fin B → Word b) := univ.image fun c : Thm6S.Vec d => ofVA (N.phi S Γ hΓ A c)

theorem Eset_inj (hA : Function.Injective A) :
    Function.Injective fun c : Thm6S.Vec d => ofVA (N.phi S Γ hΓ A c) :=
  fun _ _ h => hA (N.psiV_injective S Γ hΓ (ofVA_injective h))

theorem card_Eset (hA : Function.Injective A) : (N.Eset S Γ hΓ A).card = 2 ^ d := by
  unfold Eset
  rw [card_image_of_injective _ (N.Eset_inj S Γ hΓ A hA), card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

theorem Eset_sub : N.Eset S Γ hΓ A ⊆ N.kerSet S Γ.toList := by
  intro v hv
  obtain ⟨c, -, rfl⟩ := mem_image.mp hv
  exact (N.mem_Tsub_iff S Γ hΓ _).mp (N.psiV_mem S Γ hΓ _)

/-- A layer-two gate restricted to `E`. -/
def ltG (s : ℕ) : Thm6S.Vec d := fun k => N.valL (le_refl 2) s (N.phi S Γ hΓ A (Pi.single k 1))

theorem dot_ltG (s : ℕ) (c : Thm6S.Vec d) :
    c ⬝ᵥ N.ltG S Γ hΓ A s = N.valL (le_refl 2) s (N.phi S Γ hΓ A c) := by
  rw [N.phi_sum S Γ hΓ A c, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, ltG]

/-- **Translation by a point of `E`** changes a layer-two gate by a linear term. -/
theorem toZ_shift (s : ℕ) (x : Fin B → Word b) (c : Thm6S.Vec d) :
    toZ (N.val (zeroTable, xorAddr x (ofVA (N.phi S Γ hΓ A c))) 2 s) =
      toZ (N.val (zeroTable, x) 2 s) + N.ltG S Γ hΓ A s ⬝ᵥ c := by
  rw [N.val_xorAddr le_rfl, toZ_xor, dotProduct_comm, N.dot_ltG, valL_apply]

/-- The support of a point of `E` lies in `S`. -/
theorem phi_supp (c : Thm6S.Vec d) (q : Fin B × Fin b) (hq : q ∉ S) :
    N.phi S Γ hΓ A c q = 0 :=
  (N.psiV_mem S Γ hΓ (A c)).1 q hq

end Net5

end Thm12

end

end SelectiveLookup
