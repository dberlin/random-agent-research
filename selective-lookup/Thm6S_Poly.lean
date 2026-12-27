module

public import Thm6S_Coord

/-!
# Theorem 6, products: the polynomial on a translate of `E`

`polyVal_eq`: in `ZMod 2`, the polynomial of a choice `sel` at the table `y`
and the address `x + v` is `∑_{i active} ∏_j (α_ij + ρ_{sel i j}(v))`.
`sum_E_eq`: summed over `E = image of A` this is the sum of signs of the
restricted polynomial on `Vec d`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix Module Thm6
open scoped Classical

noncomputable section

variable {b B : ℕ}

namespace NetL

variable (N : Net b B) {rows1 rows2 coefs : List ℕ}

/-- The choice of pairs of rows as a function on `ℕ × ℕ`. -/
def selN (k : ℕ) (sel : Fin coefs.length → Fin k → Fin rows1.length × Fin rows2.length) :
    ℕ → ℕ → ℕ × ℕ :=
  fun i j => if h : i < coefs.length ∧ j < k then
    (((sel ⟨i, h.1⟩ ⟨j, h.2⟩).1 : ℕ), ((sel ⟨i, h.1⟩ ⟨j, h.2⟩).2 : ℕ)) else (0, 0)

theorem selN_lt {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR) (k : ℕ)
    (sel : Fin coefs.length → Fin k → Fin rows1.length × Fin rows2.length) (i j : ℕ) :
    (selN k sel i j).1 < rows1.length ∧ (selN k sel i j).2 < rows2.length := by
  unfold selN
  split_ifs with h
  · exact ⟨(sel _ _).1.2, (sel _ _).2.2⟩
  · exact ⟨List.length_pos_iff.mpr hG.rows1_ne, List.length_pos_iff.mpr hG.rows2_ne⟩

/-- The active entries of a table. -/
def actSet (coefs : List ℕ) (y : Word b → Bool) : Finset (Fin coefs.length) :=
  univ.filter fun i => N.val (y, fun _ _ => false) 3 (coefs.getD i 0) = true

theorem card_actSet (coefs : List ℕ) (y : Word b → Bool) :
    (actSet N coefs y).card = N.coefWeight coefs y := by
  unfold actSet Net.coefWeight
  rw [← card_filter_get]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, List.get_eq_getElem]
  rw [List.getD_eq_getElem _ _ i.2]

/-- The constant parts of the factors at the translate `x`. -/
def alpha (rows1 rows2 : List ℕ) (x : Fin B → Word b) (r : Fin rows1.length × Fin rows2.length) :
    ZMod 2 :=
  toZ (N.val (Net.zeroTable, x) 3 (rows1.getD r.1 0)) +
    toZ (N.val (Net.zeroTable, x) 3 (rows2.getD r.2 0))

theorem getD_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- **The polynomial in coordinates.** -/
theorem polyVal_eq {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR) (k : ℕ)
    (sel : Fin coefs.length → Fin k → Fin rows1.length × Fin rows2.length)
    (y : Word b → Bool) (x : Fin B → Word b) (V : VA B b) :
    toZ (N.polyVal k coefs rows1 rows2 (selN k sel) (y, xorAddr x (ofVA V))) =
      ∑ i ∈ actSet N coefs y, ∏ j : Fin k,
        (alpha N rows1 rows2 x (sel i j) + rowL N rows1 rows2 (sel i j) V) := by
  unfold Net.polyVal
  rw [toZ_xorL, List.map_map, list_range_sum, ← Fin.sum_univ_eq_sum_range]
  unfold actSet
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [toZ_and, toZ_all, list_range_prod, ← Fin.prod_univ_eq_prod_range]
  have hcoef : N.val (y, xorAddr x (ofVA V)) 3 (coefs.getD i 0) =
      N.val (y, fun _ _ => false) 3 (coefs.getD i 0) :=
    (hG.coefs_ok _ (getD_mem coefs i i.2)).2 y _ _
  rw [hcoef]
  have hfac : ∀ j : Fin k, toZ (xor (N.val (y, xorAddr x (ofVA V)) 3
      (rows1.getD (selN k sel i j).1 0)) (N.val (y, xorAddr x (ofVA V)) 3
      (rows2.getD (selN k sel i j).2 0))) =
      alpha N rows1 rows2 x (sel i j) + rowL N rows1 rows2 (sel i j) V := by
    intro j
    have hs : selN k sel i j = (((sel i j).1 : ℕ), ((sel i j).2 : ℕ)) := by
      unfold selN
      have hij : (i : ℕ) < coefs.length ∧ (j : ℕ) < k := ⟨i.2, j.2⟩
      simp only [hij, and_self, ↓reduceDIte]
    rw [hs]
    have h1 := (hG.rows1_ok _ (getD_mem rows1 (sel i j).1 (sel i j).1.2)).2
    have h2 := (hG.rows2_ok _ (getD_mem rows2 (sel i j).2 (sel i j).2.2)).2
    rw [h1 y Net.zeroTable, h2 y Net.zeroTable, N.val_xorAddr le_rfl, N.val_xorAddr le_rfl,
      toZ_xor, toZ_xor, toZ_xor]
    simp only [alpha, rowL, LinearMap.add_apply, valL_apply]
    ring
  cases hc : N.val (y, fun _ _ => false) 3 (coefs.getD i 0)
  · simp
  · simp only [toZ_true, one_mul, ↓reduceIte]
    exact prod_congr rfl fun j _ => hfac j

/-! ### Summing over `E` -/

variable (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)

/-- The space `E`: the image of `A` in `T`. -/
def Eset {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2)) : Finset (Fin B → Word b) :=
  univ.image fun c : Vec d => ofVA (psiV N S Γ hΓ (A *ᵥ c))

theorem Eset_inj {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2))
    (hA : Function.Injective A.mulVec) :
    Function.Injective fun c : Vec d => ofVA (psiV N S Γ hΓ (A *ᵥ c)) :=
  fun _ _ h => hA (psiV_injective N S Γ hΓ (ofVA_injective h))

theorem card_Eset {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2))
    (hA : Function.Injective A.mulVec) : (Eset N S Γ hΓ A).card = 2 ^ d := by
  unfold Eset
  rw [card_image_of_injective _ (Eset_inj N S Γ hΓ A hA), card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

theorem Eset_sub {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2)) :
    Eset N S Γ hΓ A ⊆ N.kerSet S Γ.toList := by
  intro v hv
  obtain ⟨c, -, rfl⟩ := mem_image.mp hv
  exact (mem_Tsub_iff N S Γ hΓ _).mp (psiV_mem N S Γ hΓ _)

/-- The restricted rows. -/
def ltRow {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2))
    (r : Fin rows1.length × Fin rows2.length) : Vec d :=
  wRow N S Γ hΓ rows1 rows2 r ᵥ* A

theorem rowL_E {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2))
    (r : Fin rows1.length × Fin rows2.length) (c : Vec d) :
    rowL N rows1 rows2 r (psiV N S Γ hΓ (A *ᵥ c)) = ltRow N S Γ hΓ A r ⬝ᵥ c := by
  rw [← dot_wRow, dotProduct_comm, dotProduct_mulVec]
  rfl

/-- **The sum over `E`.** -/
theorem sum_E_eq {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR) (k : ℕ)
    (sel : Fin coefs.length → Fin k → Fin rows1.length × Fin rows2.length)
    {d : ℕ} (A : Matrix (Fin (pdim N S Γ hΓ)) (Fin d) (ZMod 2)) (hA : Function.Injective A.mulVec)
    (y : Word b → Bool) (x : Fin B → Word b) :
    (∑ v ∈ Eset N S Γ hΓ A, tableSign (N.polyVal k coefs rows1 rows2 (selN k sel)
      (y, xorAddr x v))) =
      ∑ c : Vec d, sgn (∑ i ∈ actSet N coefs y, ∏ j : Fin k,
        (alpha N rows1 rows2 x (sel i j) + ltRow N S Γ hΓ A (sel i j) ⬝ᵥ c)) := by
  unfold Eset
  rw [sum_image fun c _ c' _ h => Eset_inj N S Γ hΓ A hA h]
  refine sum_congr rfl fun c _ => ?_
  rw [tableSign_eq, polyVal_eq N hG]
  simp only [rowL_E]

end NetL

end

end Thm6S

end SelectiveLookup
