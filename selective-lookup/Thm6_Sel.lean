module

public import Thm6_Translate
public import Thm6_Ands

/-!
# Theorem 6: the products as a choice of pairs of rows

`StarExists` is reduced to `SelExists`, a statement about the base net alone:
there is a choice `sel i j` of a pair of rows for every entry `i` and factor
`j < k` such that the polynomial

`P(x, Y) = ⊕_i L_i(Y) ∧ ∏_{j<k} (ρ¹_{ij}(x) ⊕ ρ²_{ij}(x))`   (`Net.polyVal`)

has small bias on all translates of a suitable `E ⊆ T`, for every `T`.
`star_of_sel : SelExists → StarExists`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

variable {b B : ℕ}

namespace Net

variable (N : Net b B)

/-- The polynomial computed by the net with the AND layer of the choice `sel`. -/
def polyVal (k : ℕ) (coefs rows1 rows2 : List ℕ) (sel : ℕ → ℕ → ℕ × ℕ) (x : LookupInput b B) :
    Bool :=
  xorL ((List.range coefs.length).map fun i =>
    (N.val x 3 (coefs.getD i 0) && (List.range k).all fun j =>
      xor (N.val x 3 (rows1.getD (sel i j).1 0)) (N.val x 3 (rows2.getD (sel i j).2 0))))

theorem withAnds_kerSet (w4 : ℕ) (s4 : ℕ → List ℕ) (S : Finset (Fin B × Fin b))
    (gs : List (ℕ × ℕ)) (hgs : ∀ g ∈ gs, g.1 ≤ 3) :
    (N.withAnds w4 s4).kerSet S gs = N.kerSet S gs := by
  unfold kerSet
  refine filter_congr fun v _ => and_congr_right fun _ => forall₂_congr fun g hg => ?_
  rw [N.withAnds_val w4 s4 _ g.1 (hgs g hg) g.2]

end Net

/-- **What remains of the products**, in terms of the base net only. -/
def SelExists : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ CR : ℝ, 0 < CR → ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀,
    ∀ (B : ℕ) (N : Net b B) (rows1 rows2 coefs : List ℕ), GoodBase N rows1 rows2 coefs CR →
      ∃ sel : ℕ → ℕ → ℕ × ℕ,
        (∀ i j, (sel i j).1 < rows1.length ∧ (sel i j).2 < rows2.length) ∧
        ∀ (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)), S.card ≤ capH b →
          2 * gs.length ≤ S.card →
          (∀ g ∈ gs, g.1 ≤ 3 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2) →
          ∀ d : ℕ, d = min (Nat.log 2 (N.kerSet S gs).card) (d1 k b) →
          x0 k b + Bk * ell k b ≤ d →
          ∃ E : Finset (Fin B → Word b), E ⊆ N.kerSet S gs ∧ E.Nonempty ∧
            ∀ y : Word b → Bool, y ≠ Net.zeroTable → ∀ x : Fin B → Word b,
              |∑ v ∈ E, tableSign (N.polyVal k coefs rows1 rows2 sel (y, xorAddr x v))| ≤
                (2 : ℝ) ^ (-(ck * ((d : ℝ) - x0 k b))) * E.card

theorem star_of_sel (h : SelExists) : StarExists := by
  intro k hk CR hCR
  obtain ⟨Bk, hBk, ck, hck, b₀, hb₀⟩ := h k hk CR hCR
  refine ⟨Bk, hBk, ck, hck, b₀, fun b hb B N rows1 rows2 coefs hG => ?_⟩
  obtain ⟨sel, hsel, hmain⟩ := hb₀ b hb B N rows1 rows2 coefs hG
  refine ⟨coefs.length * 2 ^ k, andLayer k coefs rows1 rows2 sel, by rw [Nat.mul_comm],
    andLayer_spec k coefs rows1 rows2 sel hsel, ?_⟩
  intro S gs hS hgs hok d hd hdge
  have h3 : ∀ g ∈ gs, g.1 ≤ 3 := fun g hg => (hok g hg).1
  have hker := N.withAnds_kerSet (coefs.length * 2 ^ k) (andLayer k coefs rows1 rows2 sel) S gs h3
  have hok' : ∀ g ∈ gs, g.1 ≤ 3 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2 := by
    intro g hg
    obtain ⟨hg3, hgw, hga⟩ := hok g hg
    refine ⟨hg3, ?_, fun Y Y' x => ?_⟩
    · rwa [N.withAnds_width _ _ (by omega : g.1 ≠ 4)] at hgw
    · have := hga Y Y' x
      rwa [N.withAnds_val _ _ _ g.1 hg3, N.withAnds_val _ _ _ g.1 hg3] at this
  rw [hker] at hd ⊢
  obtain ⟨E, hE, hne, hb⟩ := hmain S gs hS hgs hok' d hd hdge
  refine ⟨E, hE, hne, fun y hy x => ?_⟩
  have := hb y hy x
  simp only [Net.polyVal] at this
  simpa only [andLayer_out] using this

end Thm6

end

end SelectiveLookup
