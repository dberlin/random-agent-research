module

public import Thm6S_Anti

/-!
# Theorem 6, products: the bound for one direction space and one table

For restricted rows `lt : Λ → Vec d`, good rows `G` with Fourier coefficients
`≤ γ` on `E`, and the active entries `Act` of a table difference, the choices
`sel` whose derivative form `Zf` has uniform bias `≥ 2^-u` are few
(`sample_bound`). Outside them every translate has small bias (`sample_good`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix
open scoped Classical

noncomputable section

variable {d k' w' : ℕ} {Λ : Type} [Fintype Λ]

/-- The coordinates of a form at the sorted basis tuples. -/
def coordMap (A : Form d (k' + 2)) : KSub d (k' + 2) → ZMod 2 :=
  fun s => A (fun j => Pi.single (emb s j) 1)

/-- The choices whose derivative form is biased. -/
def badSel (k' : ℕ) (lt : Λ → Vec d) (Act : Finset (Fin w')) (u : ℕ) :
    Finset (Fin w' → Fin (k' + 2) → Λ) :=
  univ.filter fun sel =>
    Zf (fun i j => lt (sel i j)) Act ∈ badSet (k' + 2) (fun v : Vec d => v) (1 / 2 ^ u)

/-- **Outside the bad choices every translate has small bias.** -/
theorem sample_good (lt : Λ → Vec d) (Act : Finset (Fin w')) (u : ℕ)
    (sel : Fin w' → Fin (k' + 2) → Λ) (hsel : sel ∉ badSel k' lt Act u)
    (α : Fin w' → Fin (k' + 2) → ZMod 2) :
    |avg fun c : Vec d => sgn (∑ i ∈ Act, ∏ j, (α i j + lt (sel i j) ⬝ᵥ c))| ^ (2 ^ (k' + 2)) <
      1 / 2 ^ u := by
  have h1 := gcs_poly (k' := k' + 1) α (fun i j => lt (sel i j)) Act
  have h2 : ¬ (1 / 2 ^ u ≤ |bias (fun v : Vec d => v) (Zf (fun i j => lt (sel i j)) Act)|) := by
    intro h
    exact hsel (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, isML_Zf _ _, h⟩⟩)
  push Not at h2
  exact lt_of_le_of_lt (h1.trans (le_abs_self _)) h2

/-- **The bound for one direction space and one table difference.** -/
theorem sample_bound (lt : Λ → Vec d) (G : Finset Λ) (hG : G.Nonempty) (γ : ℝ)
    (hν : FS (nu lt G) γ) (hγ : 0 ≤ γ) (Act : Finset (Fin w')) (u R : ℕ)
    (hg : 2 * (KK k' * (d + 1) ^ (k' + 1) + 1) ≤ Act.card)
    (hR : 2 * Fintype.card (KSub d (k' + 2)) ≤ R * Act.card)
    (hγR : γ * 2 ^ (R + (k' + 2)) ≤ 1) :
    ((badSel k' lt Act u).card : ℝ) ≤ (Fintype.card Λ : ℝ) ^ ((k' + 2) * w') *
      (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ (k' + 2)) ^ (Act.card / 2) +
        2 ^ (KK k' * (u + 1) * (d + 1) ^ (k' + 1)) / 2 ^ Fintype.card (KSub d (k' + 2)) *
          2 ^ (2 * KK k' * (d + 1) ^ (k' + 1) + 2)) := by
  set B := badSet (k' + 2) (fun v : Vec d => v) (1 / 2 ^ u) with hB
  set P := B.image coordMap with hP
  have hBc : B.card ≤ 2 ^ (KK k' * (u + 1) * (d + 1) ^ (k' + 1)) :=
    count1 (d := d) k' (fun v : Vec d => v) 0 u (fs_uniform d) le_rfl (by simp)
  have hPc : (P.card : ℝ) ≤ 2 ^ (KK k' * (u + 1) * (d + 1) ^ (k' + 1)) := by
    have := card_image_le (s := B) (f := coordMap)
    exact_mod_cast this.trans hBc
  have hsub : badSel k' lt Act u ⊆ univ.filter fun sel => Wc lt Act sel ∈ P := by
    intro sel hsel
    simp only [badSel, mem_filter, mem_univ, true_and] at hsel ⊢
    refine mem_image.mpr ⟨_, hsel, ?_⟩
    funext s
    exact Zf_coord _ Act s
  have hNe : Nonempty G := hG.coe_sort
  have hS : ∀ g : ℕ, Act.card ≤ 2 * g →
      (∑ c : KSub d (k' + 2) → ZMod 2, |bias (nu lt G) (Ac c)| ^ g) ≤
        2 ^ (2 * KK k' * (d + 1) ^ (k' + 1) + 2) := by
    intro g hgA
    refine dyadic (nu lt G) γ hν hγ g R (by omega) ?_ hγR
    have : 2 * Fintype.card (KSub d (k' + 2)) ≤ 2 * (R * g) :=
      hR.trans (by nlinarith)
    omega
  have hmain := anti_main lt G hG Act P _ hS
  have hle : ((badSel k' lt Act u).card : ℝ) ≤
      ((univ.filter fun sel : Fin w' → Fin (k' + 2) → Λ => Wc lt Act sel ∈ P).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine hle.trans (hmain.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact div_le_div_of_nonneg_right hPc (by positivity)

end

end Thm6S

end SelectiveLookup
