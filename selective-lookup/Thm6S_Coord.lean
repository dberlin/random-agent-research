module

public import Thm6_Sel
public import Thm6S_Forms

/-!
# Theorem 6, products: linear coordinates for the net

* `toZ`: Booleans as elements of `ZMod 2`; `tableSign = sgn ∘ toZ`.
* `VA B b`: address strings as a `ZMod 2`-vector space, `ofVA` back to strings.
* `valL`: a gate of the linear layers at the zero table, a linear form.
* `Tsub`: the direction space `kerSet S Γ` as a subspace, `card_kerSet_eq`.
* `psiV`: coordinates `Vec p ≃ Tsub`, `wRow`: the rows in these coordinates,
  `fs_wRow`, `fs_wRow_fine`: their Fourier coefficients from `GoodBase`.
* `polyVal_eq`: the polynomial on a translate in these coordinates.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix Module Thm6
open scoped Classical

noncomputable section

/-! ### Booleans in `ZMod 2` -/

/-- A Boolean as an element of `ZMod 2`. -/
def toZ (a : Bool) : ZMod 2 := if a then 1 else 0

@[simp] theorem toZ_true : toZ true = 1 := rfl
@[simp] theorem toZ_false : toZ false = 0 := rfl

theorem toZ_xor (a c : Bool) : toZ (xor a c) = toZ a + toZ c := by
  cases a <;> cases c <;> decide

theorem toZ_and (a c : Bool) : toZ (a && c) = toZ a * toZ c := by
  cases a <;> cases c <;> decide

theorem toZ_eq_zero (a : Bool) : toZ a = 0 ↔ a = false := by
  cases a <;> decide

theorem tableSign_eq (a : Bool) : tableSign a = sgn (toZ a) := by
  cases a <;> simp [tableSign, toZ, sgn]

theorem toZ_xorL (l : List Bool) : toZ (xorL l) = (l.map toZ).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [xorL_cons, toZ_xor, ih, List.map_cons, List.sum_cons]

theorem toZ_all {α : Type*} (l : List α) (f : α → Bool) :
    toZ (l.all f) = (l.map fun a => toZ (f a)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, toZ_and, ih, List.map_cons, List.prod_cons]

theorem list_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_range_prod {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem toZ_decide (a : ZMod 2) : toZ (decide (a = 1)) = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-! ### Address strings as vectors -/

variable {b B : ℕ}

/-- Address strings as vectors over `ZMod 2`. -/
abbrev VA (B b : ℕ) := Fin B × Fin b → ZMod 2

theorem dec_add (a c : ZMod 2) : decide (a + c = 1) = xor (decide (a = 1)) (decide (c = 1)) := by
  revert a c
  decide

/-- The address string of a vector. -/
def ofVA (v : VA B b) : Fin B → Word b := fun i j => decide (v (i, j) = 1)

theorem ofVA_add (u v : VA B b) : ofVA (u + v) = xorAddr (ofVA u) (ofVA v) := by
  funext i j
  simp only [ofVA, xorAddr, Pi.add_apply]
  exact dec_add _ _

theorem ofVA_zero : ofVA (0 : VA B b) = fun _ _ => false := by
  funext i j; simp [ofVA]

theorem ofVA_injective : Function.Injective (ofVA : VA B b → Fin B → Word b) := by
  intro u v h
  funext q
  have := congrFun (congrFun h q.1) q.2
  rw [← toZ_decide (u q), ← toZ_decide (v q)]
  simpa [ofVA] using congrArg toZ this

theorem ofVA_eq_zero_iff (v : VA B b) : ofVA v = (fun _ _ => false) ↔ v = 0 := by
  rw [← ofVA_zero]
  exact ofVA_injective.eq_iff

theorem ofVA_surj (x : Fin B → Word b) : ofVA (fun q => toZ (x q.1 q.2)) = x := by
  funext i j
  cases h : x i j <;> simp [ofVA, h]

namespace NetL

variable (N : Net b B)

/-- A gate of the linear layers at the zero table, as a linear form. -/
def valL {l : ℕ} (hl : l ≤ 3) (s : ℕ) : VA B b →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun v => toZ (N.val (Net.zeroTable, ofVA v) l s)) fun u v => by
      show toZ (N.val (Net.zeroTable, ofVA (u + v)) l s) =
        toZ (N.val (Net.zeroTable, ofVA u) l s) + toZ (N.val (Net.zeroTable, ofVA v) l s)
      rw [ofVA_add, N.val_xorAddr hl, toZ_xor])

theorem valL_apply {l : ℕ} (hl : l ≤ 3) (s : ℕ) (v : VA B b) :
    valL N hl s v = toZ (N.val (Net.zeroTable, ofVA v) l s) := rfl

/-- The direction space `kerSet S Γ` as a subspace. -/
def Tsub (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    Submodule (ZMod 2) (VA B b) where
  carrier := {v | (∀ q, q ∉ S → v q = 0) ∧ ∀ g (hg : g ∈ Γ), valL N (hΓ g hg) g.2 v = 0}
  add_mem' := by
    intro u v hu hv
    refine ⟨fun q hq => by simp [hu.1 q hq, hv.1 q hq], fun g hg => ?_⟩
    rw [map_add, hu.2 g hg, hv.2 g hg, add_zero]
  zero_mem' := ⟨fun q _ => rfl, fun g hg => map_zero _⟩
  smul_mem' := by
    intro c v hv
    refine ⟨fun q hq => by simp [hv.1 q hq], fun g hg => ?_⟩
    rw [map_smul, hv.2 g hg, smul_zero]

theorem mem_Tsub_iff (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (v : VA B b) : v ∈ Tsub N S Γ hΓ ↔ ofVA v ∈ N.kerSet S Γ.toList := by
  simp only [Tsub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Net.kerSet, mem_filter, mem_univ, true_and, mem_toList, valL_apply,
    toZ_eq_zero]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  simp only [ofVA, decide_eq_false_iff_not]
  rcases zmod2_cases (v q) with h | h <;> simp [h]

theorem card_kerSet_eq (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    (N.kerSet S Γ.toList).card = 2 ^ finrank (ZMod 2) (Tsub N S Γ hΓ) := by
  have h1 : Fintype.card (Tsub N S Γ hΓ) = 2 ^ finrank (ZMod 2) (Tsub N S Γ hΓ) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [← h1, Fintype.card_subtype]
  refine card_bij' (fun x _ => fun q => toZ (x q.1 q.2)) (fun v _ => ofVA v) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_Tsub_iff, ofVA_surj]
    exact hx
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact (mem_Tsub_iff N S Γ hΓ v).mp hv
  · intro x _; exact ofVA_surj x
  · intro v _
    apply ofVA_injective
    exact ofVA_surj _

/-! ### Coordinates on the direction space -/

/-- The dimension of the direction space. -/
def pdim (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) : ℕ :=
  finrank (ZMod 2) (Tsub N S Γ hΓ)

/-- Coordinates `Vec p ≃ T`. -/
def psiE (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    Vec (pdim N S Γ hΓ) ≃ₗ[ZMod 2] Tsub N S Γ hΓ :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; rfl)

/-- The point of `T` with coordinates `c`. -/
def psiV (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (c : Vec (pdim N S Γ hΓ)) : VA B b :=
  (psiE N S Γ hΓ c : VA B b)

/-- The rows: one row of each list, summed. -/
def rowL (rows1 rows2 : List ℕ) (r : Fin rows1.length × Fin rows2.length) :
    VA B b →ₗ[ZMod 2] ZMod 2 :=
  valL N le_rfl (rows1.getD r.1 0) + valL N le_rfl (rows2.getD r.2 0)

/-- The rows in the coordinates of `T`. -/
def wRow (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (rows1 rows2 : List ℕ) (r : Fin rows1.length × Fin rows2.length) : Vec (pdim N S Γ hΓ) :=
  fun t => rowL N rows1 rows2 r (psiV N S Γ hΓ (Pi.single t 1))

theorem psiV_add (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (c c' : Vec (pdim N S Γ hΓ)) :
    psiV N S Γ hΓ (c + c') = psiV N S Γ hΓ c + psiV N S Γ hΓ c' := by
  simp [psiV]

theorem psiV_mem (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (c : Vec (pdim N S Γ hΓ)) : psiV N S Γ hΓ c ∈ Tsub N S Γ hΓ :=
  (psiE N S Γ hΓ c).2

theorem psiV_eq_zero (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (c : Vec (pdim N S Γ hΓ)) : psiV N S Γ hΓ c = 0 ↔ c = 0 := by
  unfold psiV
  rw [Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem psiV_injective (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    Function.Injective (psiV N S Γ hΓ) := by
  intro c c' h
  have := (psiE N S Γ hΓ).injective (Subtype.ext h)
  exact this

theorem dot_wRow (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (rows1 rows2 : List ℕ) (r : Fin rows1.length × Fin rows2.length) (c : Vec (pdim N S Γ hΓ)) :
    c ⬝ᵥ wRow N S Γ hΓ rows1 rows2 r = rowL N rows1 rows2 r (psiV N S Γ hΓ c) := by
  have hc : psiV N S Γ hΓ c = ∑ t, c t • psiV N S Γ hΓ (Pi.single t 1) := by
    unfold psiV
    conv_lhs => rw [pi_eq_sum_univ' c]
    rw [map_sum, Submodule.coe_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_smul, Submodule.coe_smul]
  rw [hc, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, wRow]

/-! ### Fourier coefficients of the rows from `GoodBase` -/

theorem pairSum_eq (rows1 rows2 : List ℕ) (v : VA B b) :
    N.pairSum rows1 rows2 (ofVA v) =
      ∑ r : Fin rows1.length × Fin rows2.length, sgn (rowL N rows1 rows2 r v) := by
  unfold Net.pairSum
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun q _ => ?_
  rw [tableSign_eq, toZ_xor]
  simp only [rowL, LinearMap.add_apply, valL_apply]
  rw [List.getD_eq_getElem _ _ p.2, List.getD_eq_getElem _ _ q.2]

theorem addrWeight_le (S : Finset (Fin B × Fin b)) (v : VA B b) (hv : ∀ q, q ∉ S → v q = 0) :
    addrWeight (ofVA v) ≤ S.card := by
  unfold addrWeight
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_univ, true_and, ofVA, decide_eq_true_eq] at hq
  by_contra h
  rw [hv q h] at hq
  exact zero_ne_one hq

theorem avg_wRow (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3)
    (rows1 rows2 : List ℕ) (c : Vec (pdim N S Γ hΓ)) :
    avg (fun r => sgn (c ⬝ᵥ wRow N S Γ hΓ rows1 rows2 r)) =
      N.pairSum rows1 rows2 (ofVA (psiV N S Γ hΓ c)) / (rows1.length * rows2.length) := by
  unfold avg
  rw [pairSum_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  simp only [dot_wRow]

/-- **The row law on `T`**: Fourier coefficients at most `b^(-1/8)`. -/
theorem fs_wRow {rows1 rows2 coefs : List ℕ} {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR)
    (S : Finset (Fin B × Fin b)) (hS : S.card ≤ capH b) (Γ : Finset (ℕ × ℕ))
    (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    FS (wRow N S Γ hΓ rows1 rows2) ((b : ℝ) ^ (-(1 / 8 : ℝ))) := by
  intro c hc
  rw [avg_wRow]
  have hn : (0 : ℝ) < rows1.length * rows2.length := by
    have h1 : 0 < rows1.length := List.length_pos_iff.mpr hG.rows1_ne
    have h2 : 0 < rows2.length := List.length_pos_iff.mpr hG.rows2_ne
    positivity
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine hG.bias _ ?_ ?_
  · rw [Ne, ofVA_eq_zero_iff, psiV_eq_zero]; exact hc
  · exact (addrWeight_le S _ (psiV_mem N S Γ hΓ c).1).trans hS

/-- **The row law on `T`, small `|S|`**: Fourier coefficients at most `M^(-1/5)`. -/
theorem fs_wRow_fine {rows1 rows2 coefs : List ℕ} {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR)
    (S : Finset (Fin B × Fin b)) (hS : (S.card : ℝ) ≤ ((2 : ℝ) ^ b) ^ (0.55 : ℝ))
    (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    FS (wRow N S Γ hΓ rows1 rows2) (((2 : ℝ) ^ b) ^ (-(1 / 5 : ℝ))) := by
  intro c hc
  rw [avg_wRow]
  have hn : (0 : ℝ) < rows1.length * rows2.length := by
    have h1 : 0 < rows1.length := List.length_pos_iff.mpr hG.rows1_ne
    have h2 : 0 < rows2.length := List.length_pos_iff.mpr hG.rows2_ne
    positivity
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine hG.biasFine _ ?_ ?_
  · rw [Ne, ofVA_eq_zero_iff, psiV_eq_zero]; exact hc
  · have := addrWeight_le S _ (psiV_mem N S Γ hΓ c).1
    exact le_trans (by exact_mod_cast this) hS

end NetL

end

end Thm6S

end SelectiveLookup
