module

public import Thm12_Conf

/-!
# Theorem 12: from a good choice to the separation property

`Thm12.Data.GoodSel` says that for every configuration `(S, Γ)` with `|S| = m`
and at most `t` gates there is a subspace of the direction space, of dimension
at least `s`, on which the polar kernel of every heavy table is small.
`Thm12.Data.affSep_of_goodSel` turns it into `Net5.AffSep` for `D.net sel`.

`Thm12.exists_good` is the union bound that produces one choice good for every
configuration at once.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS toZ VA ofVA)
open Thm6 (xorAddr)
open Net5 (zeroTable)

/-- **The union bound.** -/
theorem exists_good {α ι : Type} [Fintype α] [Fintype ι] (Bad : ι → Finset α)
    (h : ∑ i, ((Bad i).card : ℝ) < Fintype.card α) : ∃ a : α, ∀ i, a ∉ Bad i := by
  by_contra hc
  push Not at hc
  have hsub : (univ : Finset α) ⊆ univ.biUnion Bad := by
    intro a _
    obtain ⟨i, hi⟩ := hc a
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have h1 : (Fintype.card α : ℝ) ≤ ∑ i, ((Bad i).card : ℝ) := by
    have h2 : Fintype.card α ≤ ∑ i, (Bad i).card := by
      calc Fintype.card α = (univ : Finset α).card := (card_univ).symm
        _ ≤ (univ.biUnion Bad).card := card_le_card hsub
        _ ≤ ∑ i, (Bad i).card := card_biUnion_le
    exact_mod_cast h2
  exact absurd h1 (not_le.mpr h)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- The linear layers of a net do not depend on the choice. -/
theorem kerSet_net (sel : D.Sel) (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ))
    (hgs : ∀ g ∈ gs, g.1 ≤ 2) : (D.net sel).kerSet S gs = D.base.kerSet S gs := by
  unfold Net5.kerSet
  refine filter_congr fun v _ => ?_
  constructor
  · exact fun h => ⟨h.1, fun g hg => by rw [← D.net_val_low sel _ g.1 (hgs g hg)]; exact h.2 g hg⟩
  · exact fun h => ⟨h.1, fun g hg => by rw [D.net_val_low sel _ g.1 (hgs g hg)]; exact h.2 g hg⟩

/-- The address gates of the linear layers. -/
def gatesD : Finset (ℕ × ℕ) :=
  (range 3).biUnion fun l =>
    ((range (D.base.width l)).filter fun i => D.base.AddrDep l i).image fun i => (l, i)

theorem mem_gatesD (g : ℕ × ℕ) :
    g ∈ D.gatesD ↔ g.1 ≤ 2 ∧ g.2 < D.base.width g.1 ∧ D.base.AddrDep g.1 g.2 := by
  unfold gatesD
  simp only [mem_biUnion, mem_range, mem_image, mem_filter]
  constructor
  · rintro ⟨l, hl, i, ⟨hi, hd⟩, rfl⟩
    exact ⟨by omega, hi, hd⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨g.1, by omega, g.2, ⟨h2, h3⟩, rfl⟩

theorem card_gatesD : D.gatesD.card ≤ ∑ l ∈ range 3, D.base.width l := by
  unfold gatesD
  refine card_biUnion_le.trans (sum_le_sum fun l _ => ?_)
  exact card_image_le.trans ((card_filter_le _ _).trans (by rw [card_range]))

theorem width_net_low (sel : D.Sel) {l : ℕ} (hl : l ≤ 2) :
    (D.net sel).width l = D.base.width l := by
  show (if l = 0 then B * b + 2 ^ b else if l ≤ 2 then D.W12 else D.J * D.E) =
    (if l = 0 then B * b + 2 ^ b else if l ≤ 2 then D.W12 else 0)
  by_cases h0 : l = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, hl, ↓reduceIte]

theorem addrDep_base (sel : D.Sel) {l : ℕ} (hl : l ≤ 2) (g : ℕ) :
    (D.net sel).AddrDep l g ↔ D.base.AddrDep l g := by
  rw [D.addrDep_iff sel hl]
  unfold Net5.AddrDep
  constructor
  · intro h Y Y' x; exact h Y Y' x
  · intro h Y Y' x; exact h Y Y' x

/-- Every configuration has a large subspace on which heavy tables have a small
polar kernel. -/
def GoodSel (sel : D.Sel) (m t t₀ : ℕ) (τ : ℝ) : Prop :=
  ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
    S.card = m → Γ.card ≤ t → Γ ⊆ D.gatesD →
    ∃ (d : ℕ) (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)) (s : ℕ),
      Function.Injective A ∧ s ≤ d ∧ (1 / 2 ^ s : ℝ) ≤ τ ^ 4 ∧
      ∀ y : Word b → Bool, t₀ ≤ wtT y →
        (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card ≤ 2 ^ (d - s)

/-- **The separation property of a good choice.** -/
theorem affSep_of_goodSel (sel : D.Sel) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (t t₀ m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (hm : m ≤ free.card)
    (hgood : D.GoodSel sel m t t₀ τ) :
    (D.net sel).AffSep free pin t t₀ τ := by
  refine (D.net sel).affSep_of_star free pin t t₀ m τ hτ hm ?_
  intro S gs _ hScard hlen hgsok
  set Γ : Finset (ℕ × ℕ) := gs.toFinset with hΓdef
  have hΓ : ∀ g ∈ Γ, g.1 ≤ 2 := fun g hg => (hgsok g (List.mem_toFinset.mp hg)).1
  have hΓcard : Γ.card ≤ t := le_trans (List.toFinset_card_le gs) hlen
  have hΓsub : Γ ⊆ D.gatesD := by
    intro g hg
    obtain ⟨h1, h2, h3⟩ := hgsok g (List.mem_toFinset.mp hg)
    refine (D.mem_gatesD g).mpr ⟨h1, ?_, (D.addrDep_base sel h1 g.2).mp h3⟩
    rwa [← D.width_net_low sel h1]
  obtain ⟨d, A, s, hA, hsd, hs, hker⟩ := hgood S Γ hΓ hScard hΓcard hΓsub
  refine ⟨D.base.Eset S Γ hΓ A, ?_, ⟨ofVA (D.base.phi S Γ hΓ A 0), ?_⟩, ?_⟩
  · rw [D.kerSet_net sel S gs (fun g hg => (hgsok g hg).1), ← D.base.kerSet_toFinset S gs]
    exact D.base.Eset_sub S Γ hΓ A
  · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
  · intro y hy x
    have hb := D.bias_net S Γ hΓ A hA sel y x s hsd (hker y hy)
    have hcard : (0 : ℝ) ≤ (D.base.Eset S Γ hΓ A).card := by positivity
    have h4 : |∑ v ∈ D.base.Eset S Γ hΓ A, tableSign ((D.net sel).val (y, xorAddr x v) 4 0)| ^ 4
        ≤ (τ * (D.base.Eset S Γ hΓ A).card) ^ 4 := by
      refine hb.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

end Data

end Thm12

end

end SelectiveLookup
