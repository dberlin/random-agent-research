module

public import MaryLeading
public import MaryDegree

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {n l : ℕ} {X B : Type} [Fintype X] [Fintype B]

/-- Sharpness certificate with the two distinguished output labels. -/
def Sharp (t : X → ℝ) (r : B → ℝ) (b₀ b₁ : B) (l : ℕ) (f : (Fin n → X) → B) : Prop :=
  let k := l * (Fintype.card X - 1)
  degree (A := fun _ : Fin n => X) (fun _ => t) (r ∘ f) = l ^ 2 * (Fintype.card X - 1) ^ 2 ∧
  sensitivity (A := fun _ : Fin n => X) f = k ∧
  spectral (A := fun _ : Fin n => X) f (fun _ => 1) = k ∧
  directional (A := fun _ : Fin n => X) f b₀ = k ∧
  directional (A := fun _ : Fin n => X) f b₁ = k

/-- At the balanced block count the lower and upper estimates meet. The
asymmetric bound then forces equality in each direction separately. -/
theorem tribes_exact (e : Fin (l * (Fintype.card X - 1)) × Fin l ↪ Fin n)
    (hl : 0 < l) (hm : 2 ≤ Fintype.card X) (t : X → ℝ) (ht : Function.Injective t)
    (a : X) (r : B → ℝ) (b₀ b₁ : B) (hb : r b₀ ≠ r b₁) :
    Sharp t r b₀ b₁ l (tribes e a b₀ b₁) := by
  let k := l * (Fintype.card X - 1)
  let f := tribes e a b₀ b₁
  let d := degree (A := fun _ : Fin n => X) (fun _ => t) (r ∘ f)
  let s := sensitivity (A := fun _ : Fin n => X) f
  let L := spectral (A := fun _ : Fin n => X) f (fun _ => 1)
  let s₀ := directional (A := fun _ : Fin n => X) f b₀
  let s₁ := directional (A := fun _ : Fin n => X) f b₁
  have hk : 0 < k := Nat.mul_pos hl (Nat.sub_pos_of_lt hm)
  have hd : k ^ 2 ≤ d := by
    have he : k ^ 2 = k * l * (Fintype.card X - 1) := by unfold k; ring
    rw [he]
    exact tribes_degree_lower e a t ht hm hk hl b₀ b₁ r hb
  have hs : s ≤ k := (tribes_upper e a b₀ b₁).trans (max_le le_rfl le_rfl)
  have hbnd : (d : ℝ) ≤ L ^ 2 := degree_le_spectral_sq (A := fun _ : Fin n => X)
    f (fun _ => t) (fun _ => ht) (fun _ => hm) r
  have hL : (k : ℝ) ≤ L := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _)).mp
    exact le_trans (by exact_mod_cast hd) hbnd
  have hLs : L ≤ s := spectral_le_sensitivity (A := fun _ : Fin n => X) f
  have heL : L = k := le_antisymm (hLs.trans (Nat.cast_le.mpr hs)) hL
  have hes : s = k := le_antisymm hs (Nat.cast_le.mp (hL.trans hLs) : k ≤ s)
  have hed : d = k ^ 2 := by
    rw [heL] at hbnd
    exact le_antisymm (by exact_mod_cast hbnd) hd
  have h₀ : s₀ ≤ k := (directional_le (A := fun _ : Fin n => X) f b₀).trans hs
  have h₁ : s₁ ≤ k := (directional_le (A := fun _ : Fin n => X) f b₁).trans hs
  have hprod : k * k ≤ s₀ * s₁ := by
    have hp : L ^ 2 ≤ (s₀ : ℝ) * s₁ := spectral_sq_le_directional (A := fun _ : Fin n => X)
      f (tribes_range e a b₀ b₁)
    rw [heL, sq] at hp
    exact_mod_cast hp
  have he₀ : s₀ = k := h₀.antisymm
    (le_of_mul_le_mul_right (hprod.trans (Nat.mul_le_mul_left s₀ h₁)) hk)
  have he₁ : s₁ = k := h₁.antisymm
    (le_of_mul_le_mul_left (hprod.trans (Nat.mul_le_mul_right s₁ h₀)) hk)
  exact ⟨hed.trans (mul_pow _ _ _), hes, heL, he₀, he₁⟩

/-- Theorem 2 for a prescribed pair of output letters. In particular the pair
can be `0, 1` when the output alphabet is Boolean. -/
theorem tight_pair (hl : 0 < l) (hm : 2 ≤ Fintype.card X)
    (hn : l ^ 2 * (Fintype.card X - 1) ≤ n) (t : X → ℝ) (ht : Function.Injective t)
    (r : B → ℝ) (b₀ b₁ : B) (hb : r b₀ ≠ r b₁) :
    ∃ f : (Fin n → X) → B, Sharp t r b₀ b₁ l f := by
  have he : Fintype.card (Fin (l * (Fintype.card X - 1)) × Fin l) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) hn
    ring
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  exact ⟨tribes e a b₀ b₁, tribes_exact e hl hm t ht a r b₀ b₁ hb⟩

/-- Theorem 2 on arbitrary real alphabets in the manuscript's notation. -/
theorem imbalanced_tribes (A B : Finset ℝ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hl : 0 < l) (hn : l ^ 2 * (A.card - 1) ≤ n) :
    ∃ f : (Fin n → ↥A) → ↥B,
      degree (A := fun _ : Fin n => ↥A) (fun _ => Subtype.val) (Subtype.val ∘ f) =
        l ^ 2 * (A.card - 1) ^ 2 ∧
      sensitivity (A := fun _ : Fin n => ↥A) f = l * (A.card - 1) ∧
      spectral (A := fun _ : Fin n => ↥A) f (fun _ => 1) = ↑(l * (A.card - 1)) ∧
      ∃ b₀ b₁ : ↥B, b₀ ≠ b₁ ∧ directional (A := fun _ : Fin n => ↥A) f b₀ = l * (A.card - 1) ∧
        directional (A := fun _ : Fin n => ↥A) f b₁ = l * (A.card - 1) := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hB
  let b₀ : ↥B := ⟨u, hu⟩
  let b₁ : ↥B := ⟨v, hv⟩
  obtain ⟨f, hf⟩ := tight_pair (X := ↥A) (n := n) hl (by simpa using hA) (by simpa using hn)
    Subtype.val Subtype.val_injective Subtype.val b₀ b₁ huv
  simp only [Sharp, Fintype.card_coe] at hf
  exact ⟨f, hf.1, hf.2.1, hf.2.2.1, b₀, b₁, fun h => huv (congrArg Subtype.val h), hf.2.2.2⟩

end MarySensitivity
