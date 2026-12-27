module

public import Thm12_Asm3
public import Thm12_KernelF
public import Thm12_Coord

/-!
# Theorem 12: the output of the assembled net on a translate family

Fix a choice `sel`, a configuration `(S, Γ)` and coordinates `A : Vec d → Vec p`
of a subspace of the direction space of the linear layers of `D.base` (which
are those of every `D.net sel`).  Along the translates `x ⊕ φ(c)`, `c ∈ Vec d`,
the output of `D.net sel` at the table `y` is the quadratic polynomial
`∑_{t ∈ actF y} ∏_jj (alF t jj + muF t jj ⬝ c)` (`Data.out_shift`), so
(`Data.bias_net`) its sign sum over `Eset` is controlled by the polar kernel
`kerZ (muF sel) (actF y)`.  `Data.kerZ_split` isolates one address scale `i₀`
(the other scales give a fixed part `Z0`, depending only on `sel` off `i₀`),
and `Data.count_bad` turns a per-scale count into a count over all choices.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (toZ toZ_xor toZ_and toZ_eq_zero VA ofVA Vec Form sgn avg Zf tableSign_eq)
open Thm6 (xorAddr)
open Net5 (zeroTable)

variable {b B : ℕ} (D : Data b B)

/-- Counting through one coordinate of a product. -/
theorem count_split {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
    (i₀ : ι) (P : (∀ i, β i) → Prop) (K : ℝ)
    (hK : ∀ r : (j : {j // j ≠ i₀}) → β j,
      ((univ.filter fun a : β i₀ => P ((Equiv.piSplitAt i₀ β).symm (a, r))).card : ℝ) ≤ K) :
    ((univ.filter P).card : ℝ) * Fintype.card (β i₀) ≤ K * Fintype.card (∀ i, β i) := by
  set eq := Equiv.piSplitAt i₀ β
  have h1 : (univ.filter P).card = ∑ r : (j : {j // j ≠ i₀}) → β j,
      (univ.filter fun a : β i₀ => P (eq.symm (a, r))).card := by
    rw [card_eq_sum_ones, sum_filter, ← eq.symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  have h3 : (Fintype.card (∀ i, β i) : ℝ) =
      Fintype.card (β i₀) * Fintype.card ((j : {j // j ≠ i₀}) → β j) := by
    rw [Fintype.card_congr eq, Fintype.card_prod]
    push_cast
    ring
  have h4 : ((univ.filter P).card : ℝ) ≤ K * Fintype.card ((j : {j // j ≠ i₀}) → β j) := by
    rw [h1]
    push_cast
    calc (∑ r : (j : {j // j ≠ i₀}) → β j,
          ((univ.filter fun a : β i₀ => P (eq.symm (a, r))).card : ℝ))
        ≤ ∑ _r : (j : {j // j ≠ i₀}) → β j, K := sum_le_sum fun r _ => hK r
      _ = K * Fintype.card ((j : {j // j ≠ i₀}) → β j) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  rw [h3]
  calc ((univ.filter P).card : ℝ) * Fintype.card (β i₀)
      ≤ K * Fintype.card ((j : {j // j ≠ i₀}) → β j) * Fintype.card (β i₀) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = K * (Fintype.card (β i₀) * Fintype.card ((j : {j // j ≠ i₀}) → β j)) := by ring

namespace Data

variable (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)
  {d : ℕ} (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ))

/-- Index of an entry. -/
def tI (t : Fin (D.J * D.E)) : Fin D.J × Fin D.E := finProdFinEquiv.symm t

/-- The row gate of entry `(i, e)`, factor `jj`. -/
def rowG (sel : D.Sel) (i : Fin D.J) (e : Fin D.E) (jj : Fin 2) : ℕ := i * D.V + (sel i e jj : ℕ)

/-- The linear part of a factor. -/
def muF (sel : D.Sel) : Fin (D.J * D.E) → Fin 2 → Vec d :=
  fun t jj => D.base.ltG S Γ hΓ A (D.rowG sel (D.tI t).1 (D.tI t).2 jj)

/-- The constant part of a factor. -/
def alF (sel : D.Sel) (x : Fin B → Word b) : Fin (D.J * D.E) → Fin 2 → ZMod 2 :=
  fun t jj => toZ (D.base.val (zeroTable, x) 2 (D.rowG sel (D.tI t).1 (D.tI t).2 jj))

/-- The active entries. -/
def actF (y : Word b → Bool) : Finset (Fin (D.J * D.E)) :=
  univ.filter fun t => (D.tI t).2 ∈ D.act y

theorem coef_toZ (y : Word b → Bool) (X : Fin B → Word b) (e : Fin D.E) :
    toZ (D.base.val (y, X) 2 (D.coefs.getD e 0)) = if e ∈ D.act y then 1 else 0 := by
  rw [D.coef_val (D.getD_mem e.2) y X (fun _ _ => false)]
  unfold act
  by_cases h : D.base.val (y, fun _ _ => false) 2 (D.coefs.getD e 0) = true
  · simp [Thm6S.toZ]
  · simp only [h, mem_filter, mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]
    simp [Thm6S.toZ]

theorem row_toZ (sel : D.Sel) (y : Word b → Bool) (x : Fin B → Word b) (c : Vec d)
    (i : Fin D.J) (e : Fin D.E) (jj : Fin 2) :
    toZ (D.base.val (y, xorAddr x (ofVA (D.base.phi S Γ hΓ A c))) 2 (D.rowG sel i e jj)) =
      toZ (D.base.val (zeroTable, x) 2 (D.rowG sel i e jj)) +
        D.base.ltG S Γ hΓ A (D.rowG sel i e jj) ⬝ᵥ c := by
  unfold rowG
  rw [D.row_val i _ (lt_of_lt_of_le (sel i e jj).2 (D.hV i)) y zeroTable]
  exact D.base.toZ_shift S Γ hΓ A _ x c

/-- **The output along the translates is a quadratic polynomial.** -/
theorem out_shift (sel : D.Sel) (y : Word b → Bool) (x : Fin B → Word b) (c : Vec d) :
    toZ ((D.net sel).val (y, xorAddr x (ofVA (D.base.phi S Γ hΓ A c))) 4 0) =
      ∑ t ∈ D.actF y, ∏ jj, (D.alF sel x t jj + D.muF S Γ hΓ A sel t jj ⬝ᵥ c) := by
  rw [D.out_toZ sel, actF, sum_filter, ← Fintype.sum_prod_type',
    ← (finProdFinEquiv.symm : Fin (D.J * D.E) ≃ Fin D.J × Fin D.E).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have e0 := D.row_toZ S Γ hΓ A sel y x c (D.tI t).1 (D.tI t).2 0
  have e1 := D.row_toZ S Γ hΓ A sel y x c (D.tI t).1 (D.tI t).2 1
  rw [D.coef_toZ]
  simp only [alF, muF, Fin.prod_univ_two]
  simp only [tI, rowG] at e0 e1 ⊢
  rw [e0, e1]
  by_cases h : (finProdFinEquiv.symm t).2 ∈ D.act y
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- The sign sum over `Eset` is a sign sum over coordinates. -/
theorem sum_Eset (hA : Function.Injective A) (sel : D.Sel) (y : Word b → Bool)
    (x : Fin B → Word b) :
    ∑ v ∈ D.base.Eset S Γ hΓ A, tableSign ((D.net sel).val (y, xorAddr x v) 4 0) =
      ∑ c : Vec d, sgn (∑ t ∈ D.actF y, ∏ jj, (D.alF sel x t jj + D.muF S Γ hΓ A sel t jj ⬝ᵥ c)) := by
  unfold Net5.Eset
  rw [sum_image fun c _ c' _ h => D.base.Eset_inj S Γ hΓ A hA h]
  refine sum_congr rfl fun c _ => ?_
  rw [tableSign_eq, D.out_shift]

/-- **The bias of the net along `Eset` is controlled by the polar kernel.** -/
theorem bias_net (hA : Function.Injective A) (sel : D.Sel) (y : Word b → Bool)
    (x : Fin B → Word b) (s : ℕ) (hs : s ≤ d)
    (hk : (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card ≤ 2 ^ (d - s)) :
    |∑ v ∈ D.base.Eset S Γ hΓ A, tableSign ((D.net sel).val (y, xorAddr x v) 4 0)| ^ 4 ≤
      1 / 2 ^ s * ((D.base.Eset S Γ hΓ A).card : ℝ) ^ 4 := by
  rw [D.sum_Eset S Γ hΓ A hA, D.base.card_Eset S Γ hΓ A hA]
  have h1 := avg_pow_le_kerZ (D.alF sel x) (D.muF S Γ hΓ A sel) (D.actF y)
  have h2 : ((kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card : ℝ) / 2 ^ d ≤ 1 / 2 ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 : ((kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card : ℝ) ≤ 2 ^ (d - s) := by
      exact_mod_cast hk
    calc ((kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card : ℝ) * 2 ^ s ≤ 2 ^ (d - s) * 2 ^ s :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 ^ d := by rw [← pow_add]; congr 1; omega
  have hcard : (Fintype.card (Vec d) : ℝ) = 2 ^ d := by
    simp [Thm6S.Vec, ZMod.card]
  have h3 : ∑ c : Vec d, sgn (∑ t ∈ D.actF y, ∏ jj, (D.alF sel x t jj +
      D.muF S Γ hΓ A sel t jj ⬝ᵥ c)) = 2 ^ d * avg fun c : Vec d => sgn (∑ t ∈ D.actF y,
        ∏ jj, (D.alF sel x t jj + D.muF S Γ hΓ A sel t jj ⬝ᵥ c)) := by
    unfold avg
    rw [hcard]
    field_simp
  rw [h3, abs_mul, mul_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d)]
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

/-! ### One scale at a time -/

/-- The linear forms of the row gates of scale `i₀`. -/
def ltS (i₀ : Fin D.J) (q : Fin (D.am i₀).v) : Vec d := D.base.ltG S Γ hΓ A (i₀ * D.V + q)

/-- The contribution of the other scales. -/
def Z0 (sel : D.Sel) (i₀ : Fin D.J) (y : Word b → Bool) : Form d 2 :=
  fun h => ∑ t ∈ (D.actF y).filter (fun t => (D.tI t).1 ≠ i₀),
    ∑ σ : Equiv.Perm (Fin 2), ∏ j, (D.muF S Γ hΓ A sel t j ⬝ᵥ h (σ j))

theorem Z0_congr (sel sel' : D.Sel) (i₀ : Fin D.J) (y : Word b → Bool)
    (h : ∀ i, i ≠ i₀ → sel i = sel' i) : D.Z0 S Γ hΓ A sel i₀ y = D.Z0 S Γ hΓ A sel' i₀ y := by
  funext k
  unfold Z0
  refine sum_congr rfl fun t ht => ?_
  have hi := (mem_filter.mp ht).2
  simp only [muF, rowG, h _ hi]

theorem zf_split (sel : D.Sel) (i₀ : Fin D.J) (y : Word b → Bool) (k : Fin 2 → Vec d) :
    Zf (D.muF S Γ hΓ A sel) (D.actF y) k = D.Z0 S Γ hΓ A sel i₀ y k +
      Zf (fun e jj => D.ltS S Γ hΓ A i₀ (sel i₀ e jj)) (D.act y) k := by
  unfold Zf Z0
  rw [← sum_filter_add_sum_filter_not (D.actF y) (fun t => (D.tI t).1 ≠ i₀), add_comm (∑ t ∈ _, _)]
  rw [add_comm]
  congr 1
  -- the entries of scale `i₀` are the active `e`
  have hbij : ∑ t ∈ (D.actF y).filter (fun t => ¬ (D.tI t).1 ≠ i₀),
      ∑ σ : Equiv.Perm (Fin 2), ∏ j, (D.muF S Γ hΓ A sel t j ⬝ᵥ k (σ j)) =
      ∑ e ∈ D.act y, ∑ σ : Equiv.Perm (Fin 2), ∏ j, (D.ltS S Γ hΓ A i₀ (sel i₀ e j) ⬝ᵥ k (σ j)) := by
    refine sum_nbij' (fun t => (D.tI t).2) (fun e => finProdFinEquiv (i₀, e)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [actF, mem_filter, mem_univ, true_and, not_not] at ht
      exact ht.1
    · intro e he
      have h : finProdFinEquiv.symm (finProdFinEquiv (i₀, e)) = (i₀, e) :=
        Equiv.symm_apply_apply _ _
      rw [mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · show (finProdFinEquiv.symm (finProdFinEquiv (i₀, e))).2 ∈ D.act y
        rw [h]; exact he
      · show ¬ (finProdFinEquiv.symm (finProdFinEquiv (i₀, e))).1 ≠ i₀
        rw [h]; exact not_not.mpr rfl
    · intro t ht
      simp only [actF, mem_filter, mem_univ, true_and, not_not] at ht
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext ht.2.symm rfl
    · intro e _
      simp [tI]
    · intro t ht
      simp only [actF, mem_filter, mem_univ, true_and, not_not] at ht
      simp only [muF, ltS, rowG]
      obtain ⟨-, h2⟩ := ht
      generalize D.tI t = p at h2 ⊢
      obtain ⟨i, e⟩ := p
      simp only at h2
      subst h2
      rfl
  rw [hbij]

theorem kerZ_split (sel : D.Sel) (i₀ : Fin D.J) (y : Word b → Bool) :
    kerZ (D.muF S Γ hΓ A sel) (D.actF y) =
      kerF (D.Z0 S Γ hΓ A sel i₀ y) (fun e jj => D.ltS S Γ hΓ A i₀ (sel i₀ e jj)) (D.act y) :=
  kerZ_eq_kerF _ _ _ _ _ fun k => D.zf_split S Γ hΓ A sel i₀ y k

/-- **From one scale to all choices.** -/
theorem count_bad (i₀ : Fin D.J) (y : Word b → Bool) (s : ℕ) (K : ℝ)
    (hK : ∀ Z₀ : Form d 2, ((univ.filter fun a : Fin D.E → Fin 2 → Fin (D.am i₀).v =>
      2 ^ (d - s) < (kerF Z₀ (fun e jj => D.ltS S Γ hΓ A i₀ (a e jj)) (D.act y)).card).card : ℝ)
        ≤ K) :
    ((univ.filter fun sel : D.Sel =>
      2 ^ (d - s) < (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card).card : ℝ) *
        Fintype.card (Fin D.E → Fin 2 → Fin (D.am i₀).v) ≤ K * Fintype.card D.Sel := by
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  convert count_split (β := fun i => Fin D.E → Fin 2 → Fin (D.am i).v) i₀
    (fun sel => 2 ^ (d - s) < (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card) K (fun r => ?_) using 3
  · congr 1
    ext sel
    simp
  rcases isEmpty_or_nonempty (Fin D.E → Fin 2 → Fin (D.am i₀).v) with he | ⟨⟨a₀⟩⟩
  · rw [univ_eq_empty, filter_empty, card_empty, Nat.cast_zero]
    exact hK0
  refine le_trans (le_of_eq ?_) (hK (D.Z0 S Γ hΓ A ((Equiv.piSplitAt i₀ _).symm (a₀, r)) i₀ y))
  congr 2
  ext a
  simp only [mem_filter, mem_univ, true_and]
  rw [D.kerZ_split S Γ hΓ A _ i₀ y]
  have hz : D.Z0 S Γ hΓ A ((Equiv.piSplitAt i₀ _).symm (a, r)) i₀ y =
      D.Z0 S Γ hΓ A ((Equiv.piSplitAt i₀ _).symm (a₀, r)) i₀ y := by
    refine D.Z0_congr S Γ hΓ A _ _ i₀ y fun i hi => ?_
    simp [Equiv.piSplitAt_symm_apply, hi]
  have ha : ((Equiv.piSplitAt i₀ _).symm (a, r) : D.Sel) i₀ = a := by
    simp [Equiv.piSplitAt_symm_apply]
  rw [hz, ha]

end Data

end Thm12

end

end SelectiveLookup
