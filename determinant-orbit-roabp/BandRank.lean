module

public import Mathlib
public import Basic
public import CutDef
public import Band
public import Laplace
public import Orbit

@[expose] public section

/-!
# The band lemma: `R(D₁, D₂) ≥ B_t` for large north-west diagrams

This file proves Lemma `le:bandrank` of the paper over any field `K`: if `1 ≤ t`,
`2t ≤ d ≤ 4(t+1)` and `D₁, D₂` are north-west diagrams of `0`-indexed cells of `d × d` matrices
with at least `dt` cells each, and `R_{Det_d}(D₁, D₂) ≤ w` (in the sense of `CutLE` on the
coordinate spaces), then `B t ≤ w`.

The proof follows the paper but works directly with the Leibniz expansion of the `d × d`
determinant.  Let `Gc` be the set of cells of `D₁ ∩ D₂` in the top-left `t × t` block.  We take
both families to be the unit vectors at the cells of `Gc` (padded by zero vectors), and the
translation `Z` with ones at the diagonal cells `(k, k)`, `k ≥ t`.  The restricted polynomial is
then `det M` with `M x = [x diagonal, ≥ t] + [x ∈ Gc] (a_x + b_x)`.

The test minor is indexed by the pairs `(I, J)` counted by `B t`.  The row monomial of `(I, J)`
is the product of the `a`-variables at the cells `(i - 1, t - j)` of the increasing matching
`j ↦ i` of `J` onto `I` (`mcells`), the column monomial the product of the `b`-variables at the
cells of the increasing matching of the complements.  These cells lie in `Gc` by
`Band.band_cell_mem` (Lemma `le:bandcells`), transferred to `0`-indexed cells by
`mem_of_band_fin`.  A term `(σ, ℓ)` of the expansion (a permutation and a choice, for every
column, of the constant, the `a`- or the `b`-part of the entry) produces the monomial of the
test entry `((I, J), (I', J'))` only if `(I, J) = (I', J')` and `(σ, ℓ)` is the unique term
built from the two matchings, so the test matrix is diagonal with entries `±1`, and
`Sep.card_le_of_testMinor` concludes.
-/

namespace DetOrbit

open MvPolynomial Finset

/-! ### North-west diagrams of `0`-indexed cells -/

/-- A set of `0`-indexed cells is a north-west diagram if it is closed under moving cells up and
to the left. -/
def IsNWFin {d : ℕ} (D : Finset (Fin d × Fin d)) : Prop :=
  ∀ c ∈ D, ∀ i' j' : Fin d, i' ≤ c.1 → j' ≤ c.2 → (i', j') ∈ D

/-- The passage from `0`-indexed cells to the `1`-indexed cells of `Band.lean`. -/
def shift1 {d : ℕ} (c : Fin d × Fin d) : ℕ × ℕ := (c.1.val + 1, c.2.val + 1)

lemma shift1_injective {d : ℕ} : Function.Injective (shift1 (d := d)) := by
  intro c c' h
  simp only [shift1, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma shift1_image_subset_box {d : ℕ} (D : Finset (Fin d × Fin d)) :
    D.image shift1 ⊆ box d := by
  intro x hx
  obtain ⟨c, _, rfl⟩ := mem_image.mp hx
  have := c.1.isLt
  have := c.2.isLt
  simp only [box, shift1, mem_product, mem_Icc]
  omega

/-- **Transfer of the north-west property** to `1`-indexed cells. -/
lemma isNW_shift1_image {d : ℕ} {D : Finset (Fin d × Fin d)} (h : IsNWFin D) :
    IsNW (D.image shift1) := by
  intro i j hij i' j' hi' hii hj' hjj
  obtain ⟨c, hc, he⟩ := mem_image.mp hij
  simp only [shift1, Prod.mk.injEq] at he
  have h1 : i' - 1 < d := by have := c.1.isLt; omega
  have h2 : j' - 1 < d := by have := c.2.isLt; omega
  refine mem_image.mpr ⟨(⟨i' - 1, h1⟩, ⟨j' - 1, h2⟩), h c hc _ _ ?_ ?_, ?_⟩
  · exact Fin.le_iff_val_le_val.mpr (show i' - 1 ≤ c.1.val by omega)
  · exact Fin.le_iff_val_le_val.mpr (show j' - 1 ≤ c.2.val by omega)
  · simp only [shift1, Prod.mk.injEq]
    omega

lemma card_shift1_image {d : ℕ} (D : Finset (Fin d × Fin d)) :
    (D.image shift1).card = D.card :=
  card_image_of_injective _ shift1_injective

lemma shift1_mem_image_iff {d : ℕ} {D : Finset (Fin d × Fin d)} {c : Fin d × Fin d} :
    shift1 c ∈ D.image shift1 ↔ c ∈ D :=
  shift1_injective.mem_finset_image

/-- **Band cells, `0`-indexed** (Lemma `le:bandcells` for `IsNWFin`).  If `a, b ∈ [1, t]`
satisfy condition (1), the cell `(a - 1, t - b)` lies in every north-west diagram with at least
`dt` cells. -/
theorem mem_of_band_fin {d t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1))
    {D : Finset (Fin d × Fin d)} (hNW : IsNWFin D) (hcard : d * t ≤ D.card)
    {a b : ℕ} (ha : a ∈ Icc 1 t) (hb : b ∈ Icc 1 t) (hab : BandOK t a b)
    (c : Fin d × Fin d) (hc1 : c.1.val + 1 = a) (hc2 : c.2.val + b = t) : c ∈ D := by
  have h := band_cell_mem ht h2t hd (shift1_image_subset_box D) (isNW_shift1_image hNW)
    (by rwa [card_shift1_image]) ha hb hab
  have hb1 := (mem_Icc.mp hb).1
  have hc : shift1 c = (a, t + 1 - b) := by
    simp only [shift1, Prod.mk.injEq]
    omega
  rw [← hc] at h
  exact shift1_mem_image_iff.mp h

/-! ### The increasing matching -/

/-- The increasing matching of `Y` onto `X`: the `k`-th element of `Y` goes to the `k`-th
element of `X`. -/
def incMatch (X Y : Finset ℕ) (b : ℕ) : ℕ := (listing X).getD ((listing Y).idxOf b) 0

lemma length_listing (X : Finset ℕ) : (listing X).length = X.card := Finset.length_sort _

lemma mem_listing {X : Finset ℕ} {a : ℕ} : a ∈ listing X ↔ a ∈ X := Finset.mem_sort _

lemma nodup_listing (X : Finset ℕ) : (listing X).Nodup := Finset.sort_nodup _ _

lemma incMatch_spec {X Y : Finset ℕ} (hXY : X.card = Y.card) {b : ℕ} (hb : b ∈ Y) :
    ∃ k, ∃ (hk : k < (listing Y).length) (hk' : k < (listing X).length),
      (listing Y)[k] = b ∧ (listing X)[k] = incMatch X Y b := by
  have h1 : (listing Y).idxOf b < (listing Y).length :=
    List.idxOf_lt_length_of_mem (mem_listing.mpr hb)
  have h2 : (listing Y).idxOf b < (listing X).length := by
    rwa [length_listing, hXY, ← length_listing]
  exact ⟨_, h1, h2, List.getElem_idxOf h1, (List.getD_eq_getElem _ _ h2).symm⟩

lemma incMatch_mem {X Y : Finset ℕ} (hXY : X.card = Y.card) {b : ℕ} (hb : b ∈ Y) :
    incMatch X Y b ∈ X := by
  obtain ⟨k, _, hk', _, he⟩ := incMatch_spec hXY hb
  rw [← he]
  exact mem_listing.mp (List.getElem_mem _)

lemma incMatch_inj {X Y : Finset ℕ} (hXY : X.card = Y.card) {b b' : ℕ} (hb : b ∈ Y)
    (hb' : b' ∈ Y) (h : incMatch X Y b = incMatch X Y b') : b = b' := by
  obtain ⟨k, hk, hk', e1, e2⟩ := incMatch_spec hXY hb
  obtain ⟨k', hl, hl', e1', e2'⟩ := incMatch_spec hXY hb'
  have : (listing X)[k] = (listing X)[k'] := by rw [e2, e2', h]
  have hkk := ((nodup_listing X).getElem_inj_iff).mp this
  subst hkk
  rw [← e1, ← e1']

lemma incMatch_surj {X Y : Finset ℕ} (hXY : X.card = Y.card) {a : ℕ} (ha : a ∈ X) :
    ∃ b ∈ Y, incMatch X Y b = a := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_listing.mpr ha)
  have hkY : k < (listing Y).length := by
    rwa [length_listing, ← hXY, ← length_listing]
  refine ⟨(listing Y)[k], mem_listing.mp (List.getElem_mem _), ?_⟩
  rw [incMatch, (nodup_listing Y).idxOf_getElem, List.getD_eq_getElem _ _ hk]

lemma incMatch_band {t : ℕ} {X Y : Finset ℕ} (hF : List.Forall₂ (BandOK t) (listing X) (listing Y))
    {b : ℕ} (hb : b ∈ Y) : BandOK t (incMatch X Y b) b := by
  have hXY : X.card = Y.card := by
    rw [← length_listing, ← length_listing]
    exact hF.length_eq
  obtain ⟨k, hk, hk', e1, e2⟩ := incMatch_spec hXY hb
  have := (List.forall₂_iff_get.mp hF).2 k hk' hk
  simp only [List.get_eq_getElem] at this
  rwa [e1, e2] at this

/-! ### The cells of a matching -/

/-- The `0`-indexed cells `(i - 1, t - j)` of the increasing matching `j ↦ i` of `Y` onto `X`. -/
def mcells (d t : ℕ) (X Y : Finset ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun c => c.2.val < t ∧ t - c.2.val ∈ Y ∧ c.1.val + 1 = incMatch X Y (t - c.2.val)

section mcells

variable {d t : ℕ} {X Y : Finset ℕ}

lemma mem_mcells {c : Fin d × Fin d} :
    c ∈ mcells d t X Y ↔
      c.2.val < t ∧ t - c.2.val ∈ Y ∧ c.1.val + 1 = incMatch X Y (t - c.2.val) := by
  simp [mcells]

lemma mcells_facts (hXY : X.card = Y.card) {c : Fin d × Fin d} (hc : c ∈ mcells d t X Y) :
    c.2.val < t ∧ t - c.2.val ∈ Y ∧ c.1.val + 1 ∈ X := by
  obtain ⟨h1, h2, h3⟩ := mem_mcells.mp hc
  exact ⟨h1, h2, h3 ▸ incMatch_mem hXY h2⟩

lemma mcells_col (hX : X ⊆ Icc 1 t) (hY : Y ⊆ Icc 1 t) (hXY : X.card = Y.card) (htd : t ≤ d)
    {b : ℕ} (hb : b ∈ Y) :
    ∃ c ∈ mcells d t X Y, c.2.val + b = t ∧ c.1.val + 1 = incMatch X Y b := by
  have hb' := mem_Icc.mp (hY hb)
  have ha' := mem_Icc.mp (hX (incMatch_mem hXY hb))
  refine ⟨(⟨incMatch X Y b - 1, by omega⟩, ⟨t - b, by omega⟩), ?_, by simp; omega,
    by simp; omega⟩
  rw [mem_mcells]
  simp only
  refine ⟨by omega, by rwa [show t - (t - b) = b by omega], ?_⟩
  rw [show t - (t - b) = b by omega]
  omega

lemma mcells_row (hX : X ⊆ Icc 1 t) (hY : Y ⊆ Icc 1 t) (hXY : X.card = Y.card) (htd : t ≤ d)
    {a : ℕ} (ha : a ∈ X) : ∃ c ∈ mcells d t X Y, c.1.val + 1 = a := by
  obtain ⟨b, hb, rfl⟩ := incMatch_surj hXY ha
  obtain ⟨c, hc, _, h2⟩ := mcells_col hX hY hXY htd hb
  exact ⟨c, hc, h2⟩

lemma mcells_unique {c c' : Fin d × Fin d} (hc : c ∈ mcells d t X Y) (hc' : c' ∈ mcells d t X Y)
    (h : c.2 = c'.2) : c = c' := by
  have h1 := (mem_mcells.mp hc).2.2
  have h2 := (mem_mcells.mp hc').2.2
  rw [h] at h1
  exact Prod.ext (Fin.ext (by omega)) h

variable {σ : Equiv.Perm (Fin d)} {ℓ : Fin d → Fin 3} {v : Fin 3}

/-- If the cells `(σ j, j)` with label `v` are exactly the cells of a matching, the labels in
column `j < t` record membership of `t - j` in `Y`. -/
lemma col_iff (hX : X ⊆ Icc 1 t) (hY : Y ⊆ Icc 1 t) (hXY : X.card = Y.card) (htd : t ≤ d)
    (hR : ∀ c : Fin d × Fin d, (ℓ c.2 = v ∧ σ c.2 = c.1) ↔ c ∈ mcells d t X Y)
    (j : Fin d) (hj : j.val < t) : t - j.val ∈ Y ↔ ℓ j = v := by
  constructor
  · intro h
    obtain ⟨c, hc, h1, _⟩ := mcells_col hX hY hXY htd h
    have hcj : c.2 = j := Fin.ext (by omega)
    have := ((hR c).mpr hc).1
    rwa [hcj] at this
  · intro h
    exact (mcells_facts hXY ((hR (σ j, j)).mp ⟨h, rfl⟩)).2.1

/-- The label of the column sent to row `i` records membership of `i + 1` in `X`. -/
lemma row_iff (hX : X ⊆ Icc 1 t) (hY : Y ⊆ Icc 1 t) (hXY : X.card = Y.card) (htd : t ≤ d)
    (hR : ∀ c : Fin d × Fin d, (ℓ c.2 = v ∧ σ c.2 = c.1) ↔ c ∈ mcells d t X Y)
    (i : Fin d) : i.val + 1 ∈ X ↔ ℓ (σ.symm i) = v := by
  constructor
  · intro h
    obtain ⟨c, hc, h1⟩ := mcells_row hX hY hXY htd h
    have hci : c.1 = i := Fin.ext (by omega)
    obtain ⟨h2, h3⟩ := (hR c).mpr hc
    have : c.2 = σ.symm i := by rw [← hci, ← h3]; simp
    rwa [this] at h2
  · intro h
    exact (mcells_facts hXY ((hR (i, σ.symm i)).mp ⟨h, by simp⟩)).2.2

end mcells

/-! ### Small facts about labels -/

lemma fin3_ne {x : Fin 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  revert x; decide

lemma fin3_eq {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = 1 ↔ y = 1) : x = y := by
  revert x y; decide

lemma boole_eq_boole {P Q : Prop} [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : ℕ) = if Q then 1 else 0) ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-! ### The restricted determinant -/

/-- The variables of the restricted polynomial: an `a`-variable `Sum.inl k` and a `b`-variable
`Sum.inr k` for every cell (numbered by `cellE`). -/
abbrev BVar (d : ℕ) := Fin (d * d) ⊕ Fin (d * d)

/-- The numbering of the cells. -/
def cellE (d : ℕ) : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv

section restricted

variable {K : Type*} [Field K] {d t : ℕ}

/-- The translation: ones at the diagonal cells `(k, k)`, `k ≥ t`, zeros elsewhere. -/
def zDiag (t : ℕ) (x : Fin d × Fin d) : K := if x.1 = x.2 ∧ t ≤ x.2.val then 1 else 0

/-- The family: the unit vectors at the cells of `Gc`, and zero vectors for the other cells. -/
noncomputable def famA (Gc : Finset (Fin d × Fin d)) (k : Fin (d * d)) : Fin d × Fin d → K :=
  if (cellE d).symm k ∈ Gc then Pi.single ((cellE d).symm k) 1 else 0

/-- Which parts of the restricted entry at `x` are present: label `0` the constant (a diagonal
cell `(k, k)` with `k ≥ t`), labels `1` and `2` the `a`- and the `b`-variable (a cell of `Gc`). -/
def okc (t : ℕ) (Gc : Finset (Fin d × Fin d)) (x : Fin d × Fin d) (l : Fin 3) : Prop :=
  (l = 0 ∧ x.1 = x.2 ∧ t ≤ x.2.val) ∨ (l ≠ 0 ∧ x ∈ Gc)

instance (t : ℕ) (Gc : Finset (Fin d × Fin d)) (x : Fin d × Fin d) (l : Fin 3) :
    Decidable (okc t Gc x l) := by unfold okc; infer_instance

/-- The exponent of the part with label `l` of the entry at `x`. -/
noncomputable def ex (x : Fin d × Fin d) (l : Fin 3) : BVar d →₀ ℕ :=
  if l = 1 then Finsupp.single (Sum.inl (cellE d x)) 1
  else if l = 2 then Finsupp.single (Sum.inr (cellE d x)) 1 else 0

/-- The entry at `x` of the restricted matrix, as a sum of its three possible parts. -/
noncomputable def entryM (K : Type*) [Field K] (t : ℕ) (Gc : Finset (Fin d × Fin d))
    (x : Fin d × Fin d) : MvPolynomial (BVar d) K :=
  ∑ l : Fin 3, monomial (ex x l) (if okc t Gc x l then (1 : K) else 0)

/-- The exponent of the term `(σ, ℓ)` of the expansion of the restricted determinant. -/
noncomputable def expo (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) : BVar d →₀ ℕ :=
  ∑ j, ex (σ j, j) (ℓ j)

lemma entry_eq (Gc : Finset (Fin d × Fin d)) (x : Fin d × Fin d) :
    C (zDiag t x) + ∑ k, C (famA Gc k x) * X (Sum.inl k) + ∑ k, C (famA Gc k x) * X (Sum.inr k) =
      entryM K t Gc x := by
  classical
  have hs : ∀ v : Fin (d * d) → BVar d, ∑ k, C (famA (K := K) Gc k x) * X (v k) =
      C (if x ∈ Gc then 1 else 0) * X (v (cellE d x)) := by
    intro v
    rw [Fintype.sum_eq_single (cellE d x)]
    · by_cases hx : x ∈ Gc <;> simp [famA, hx]
    · intro k hk
      have : famA (K := K) Gc k x = 0 := by
        unfold famA
        split_ifs
        · rw [Pi.single_apply, ite_eq_right]
          rintro rfl
          exact hk (by simp)
        · rfl
      simp [this]
  rw [hs, hs]
  simp only [entryM, Fin.sum_univ_three, ex, okc]
  by_cases hx : x ∈ Gc <;> simp [hx, zDiag, ← C_mul_X_eq_monomial, ← C_apply]

lemma prod_monomial_eq {τ α : Type*} (s : Finset α) (e : α → τ →₀ ℕ) (a : α → K) :
    ∏ i ∈ s, (monomial (e i) (a i) : MvPolynomial τ K) =
      monomial (∑ i ∈ s, e i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx, ih, monomial_mul_monomial]

/-- **The coefficients of the restricted determinant**: a signed count of the terms `(σ, ℓ)`
that are present and produce the monomial. -/
lemma coeff_restr_band (Gc : Finset (Fin d × Fin d)) (μ : BVar d →₀ ℕ) :
    (restr (detPoly K d) (zDiag t) (famA Gc) (famA Gc)).coeff μ =
      ∑ σ : Equiv.Perm (Fin d), ∑ ℓ : Fin d → Fin 3,
        if expo σ ℓ = μ ∧ ∀ j, okc t Gc (σ j, j) (ℓ j) then
          ((Equiv.Perm.sign σ : ℤ) : K) else 0 := by
  classical
  have hM : restr (detPoly K d) (zDiag t) (famA Gc) (famA Gc) =
      (Matrix.of fun i j => entryM K t Gc (i, j)).det := by
    rw [restr, detPoly, AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    exact entry_eq (K := K) Gc (i, j)
  rw [hM, Matrix.det_apply, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  simp only [Matrix.of_apply, entryM]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [prod_monomial_eq, coeff_monomial, Finset.prod_boole]
  simp only [expo, Finset.mem_univ, true_implies]
  by_cases h1 : ∑ j, ex (σ j, j) (ℓ j) = μ <;>
    by_cases h2 : ∀ j, okc t Gc (σ j, j) (ℓ j) <;> simp [h1, h2]

end restricted

/-! ### Exponents -/

section expo

variable {d : ℕ}

lemma expo_inl (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) (c : Fin d × Fin d) :
    expo σ ℓ (Sum.inl (cellE d c)) = if ℓ c.2 = 1 ∧ σ c.2 = c.1 then 1 else 0 := by
  classical
  simp only [expo, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single c.2]
  · unfold ex
    split_ifs <;> simp_all [Prod.ext_iff]
  · intro j _ hj
    unfold ex
    split_ifs <;> simp [Prod.ext_iff, hj]
  · simp

lemma expo_inr (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) (c : Fin d × Fin d) :
    expo σ ℓ (Sum.inr (cellE d c)) = if ℓ c.2 = 2 ∧ σ c.2 = c.1 then 1 else 0 := by
  classical
  simp only [expo, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single c.2]
  · unfold ex
    split_ifs <;> simp_all [Prod.ext_iff]
  · intro j _ hj
    unfold ex
    split_ifs <;> simp [Prod.ext_iff, hj]
  · simp

lemma sumInl_inl (S : Finset (Fin d × Fin d)) (c : Fin d × Fin d) :
    (∑ c' ∈ S, Finsupp.single (Sum.inl (cellE d c') : BVar d) 1) (Sum.inl (cellE d c)) =
      if c ∈ S then 1 else 0 := by
  classical
  simp [Finsupp.single_apply]

lemma sumInl_inr (S : Finset (Fin d × Fin d)) (k : Fin (d * d)) :
    (∑ c' ∈ S, Finsupp.single (Sum.inl (cellE d c') : BVar d) 1) (Sum.inr k) = 0 := by
  simp

lemma sumInr_inr (S : Finset (Fin d × Fin d)) (c : Fin d × Fin d) :
    (∑ c' ∈ S, Finsupp.single (Sum.inr (cellE d c') : BVar d) 1) (Sum.inr (cellE d c)) =
      if c ∈ S then 1 else 0 := by
  classical
  simp [Finsupp.single_apply]

lemma sumInr_inl (S : Finset (Fin d × Fin d)) (k : Fin (d * d)) :
    (∑ c' ∈ S, Finsupp.single (Sum.inr (cellE d c') : BVar d) 1) (Sum.inl k) = 0 := by
  simp

/-- The term `(σ, ℓ)` has the exponent of the `a`-cells `S` and the `b`-cells `T` exactly when
its label-`1` cells are `S` and its label-`2` cells are `T`. -/
lemma expo_eq_iff (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3) (S T : Finset (Fin d × Fin d)) :
    expo σ ℓ = (∑ c ∈ S, Finsupp.single (Sum.inl (cellE d c) : BVar d) 1) +
        (∑ c ∈ T, Finsupp.single (Sum.inr (cellE d c) : BVar d) 1) ↔
      (∀ c : Fin d × Fin d, (ℓ c.2 = 1 ∧ σ c.2 = c.1) ↔ c ∈ S) ∧
        (∀ c : Fin d × Fin d, (ℓ c.2 = 2 ∧ σ c.2 = c.1) ↔ c ∈ T) := by
  classical
  constructor
  · intro h
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have := DFunLike.congr_fun h (Sum.inl (cellE d c))
      rwa [Finsupp.add_apply, expo_inl, sumInl_inl, sumInr_inl, add_zero, boole_eq_boole] at this
    · have := DFunLike.congr_fun h (Sum.inr (cellE d c))
      rwa [Finsupp.add_apply, expo_inr, sumInr_inr, sumInl_inr, zero_add, boole_eq_boole] at this
  · rintro ⟨h1, h2⟩
    ext v
    rcases v with k | k
    · obtain ⟨c, rfl⟩ := (cellE d).surjective k
      rw [Finsupp.add_apply, expo_inl, sumInl_inl, sumInr_inl, add_zero]
      exact boole_eq_boole.mpr (h1 c)
    · obtain ⟨c, rfl⟩ := (cellE d).surjective k
      rw [Finsupp.add_apply, expo_inr, sumInr_inr, sumInl_inr, zero_add]
      exact boole_eq_boole.mpr (h2 c)

end expo

/-! ### The test minor -/

/-- The pairs `(I, J)` counted by `B t`; by definition `B t` is the number of them. -/
def bandPairs (t : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Icc 1 t).powerset ×ˢ (Icc 1 t).powerset).filter fun p => BandPair t p.1 p.2

lemma B_eq_card_bandPairs (t : ℕ) : B t = (bandPairs t).card := rfl

lemma bandPairs_facts {t : ℕ} {p : Finset ℕ × Finset ℕ} (hp : p ∈ bandPairs t) :
    p.1 ⊆ Icc 1 t ∧ p.2 ⊆ Icc 1 t ∧ p.1.card = p.2.card ∧
      (Icc 1 t \ p.1).card = (Icc 1 t \ p.2).card ∧ BandPair t p.1 p.2 := by
  simp only [bandPairs, mem_filter, mem_product, mem_powerset] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨h1, h2, ?_, ?_, h3⟩
  · rw [← length_listing, ← length_listing]; exact h3.1.length_eq
  · rw [← length_listing, ← length_listing]; exact h3.2.length_eq

/-- Row monomial of `(I, J)`: the `a`-variables at the cells of the increasing matching of `J`
onto `I`. -/
noncomputable def rowMonoB (d t : ℕ) (p : Finset ℕ × Finset ℕ) : BVar d →₀ ℕ :=
  ∑ c ∈ mcells d t p.1 p.2, Finsupp.single (Sum.inl (cellE d c)) 1

/-- Column monomial of `(I, J)`: the `b`-variables at the cells of the increasing matching of
the complement of `J` onto the complement of `I`. -/
noncomputable def colMonoB (d t : ℕ) (p : Finset ℕ × Finset ℕ) : BVar d →₀ ℕ :=
  ∑ c ∈ mcells d t (Icc 1 t \ p.1) (Icc 1 t \ p.2), Finsupp.single (Sum.inr (cellE d c)) 1

section terms

variable {d t : ℕ} {Gc : Finset (Fin d × Fin d)} {σ σ' : Equiv.Perm (Fin d)}
  {ℓ ℓ' : Fin d → Fin 3}

lemma okc_facts (hG : ∀ c ∈ Gc, c.2.val < t) (hok : ∀ j, okc t Gc (σ j, j) (ℓ j))
    (j : Fin d) : (j.val < t → ℓ j ≠ 0) ∧ (t ≤ j.val → σ j = j ∧ ℓ j = 0) := by
  rcases hok j with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
  · refine ⟨fun hj => absurd h2 ?_, fun _ => ⟨h1, h0⟩⟩
    simp only
    omega
  · refine ⟨fun _ => h0, fun hj => absurd (hG _ h1) ?_⟩
    simp only
    omega

/-- A term producing the monomial of the test entry `(p, q)` forces `p = q`. -/
lemma good_eq (hG : ∀ c ∈ Gc, c.2.val < t) (htd : t ≤ d) {p q : Finset ℕ × Finset ℕ}
    (hp : p ∈ bandPairs t) (hq : q ∈ bandPairs t)
    (h : expo σ ℓ = rowMonoB d t p + colMonoB d t q ∧ ∀ j, okc t Gc (σ j, j) (ℓ j)) :
    p = q := by
  obtain ⟨hpI, hpJ, hpc, -, -⟩ := bandPairs_facts hp
  obtain ⟨hqI, hqJ, -, hqc', -⟩ := bandPairs_facts hq
  obtain ⟨hR, hC⟩ := (expo_eq_iff σ ℓ _ _).mp h.1
  have hF := okc_facts hG h.2
  have hJ : p.2 = q.2 := by
    ext b
    by_cases hb : b ∈ Icc 1 t
    · have hb' := mem_Icc.mp hb
      let j : Fin d := ⟨t - b, by omega⟩
      have hj : j.val < t := by simp only [j]; omega
      have htj : t - j.val = b := by simp only [j]; omega
      have e1 := col_iff hpI hpJ hpc htd hR j hj
      have e2 := col_iff sdiff_subset sdiff_subset hqc' htd hC j hj
      rw [htj] at e1 e2
      rcases fin3_ne ((hF j).1 hj) with h1 | h2
      · have hp2 : b ∈ p.2 := e1.mpr h1
        have hq2 : b ∈ q.2 := by
          by_contra hn
          have := e2.mp (mem_sdiff.mpr ⟨hb, hn⟩)
          rw [h1] at this
          exact absurd this (by decide)
        exact ⟨fun _ => hq2, fun _ => hp2⟩
      · have np : b ∉ p.2 := by
          intro hm
          have := e1.mp hm
          rw [h2] at this
          exact absurd this (by decide)
        have nq : b ∉ q.2 := fun hm => (mem_sdiff.mp (e2.mpr h2)).2 hm
        exact ⟨fun hm => absurd hm np, fun hm => absurd hm nq⟩
    · exact ⟨fun hm => absurd (hpJ hm) hb, fun hm => absurd (hqJ hm) hb⟩
  have hI : p.1 = q.1 := by
    ext a
    by_cases ha : a ∈ Icc 1 t
    · have ha' := mem_Icc.mp ha
      let i : Fin d := ⟨a - 1, by omega⟩
      have hia : i.val + 1 = a := by simp only [i]; omega
      have e1 := row_iff hpI hpJ hpc htd hR i
      have e2 := row_iff sdiff_subset sdiff_subset hqc' htd hC i
      rw [hia] at e1 e2
      have hne : ℓ (σ.symm i) ≠ 0 := by
        by_cases hs : (σ.symm i).val < t
        · exact (hF _).1 hs
        · have h1 := ((hF (σ.symm i)).2 (by omega)).1
          rw [Equiv.apply_symm_apply] at h1
          have h2 : i.val = (σ.symm i).val := congrArg Fin.val h1
          have h3 : i.val < t := by simp only [i]; omega
          omega
      rcases fin3_ne hne with h1 | h2
      · have hp1 : a ∈ p.1 := e1.mpr h1
        have hq1 : a ∈ q.1 := by
          by_contra hn
          have := e2.mp (mem_sdiff.mpr ⟨ha, hn⟩)
          rw [h1] at this
          exact absurd this (by decide)
        exact ⟨fun _ => hq1, fun _ => hp1⟩
      · have np : a ∉ p.1 := by
          intro hm
          have := e1.mp hm
          rw [h2] at this
          exact absurd this (by decide)
        have nq : a ∉ q.1 := fun hm => (mem_sdiff.mp (e2.mpr h2)).2 hm
        exact ⟨fun hm => absurd hm np, fun hm => absurd hm nq⟩
    · exact ⟨fun hm => absurd (hpI hm) ha, fun hm => absurd (hqI hm) ha⟩
  exact Prod.ext hI hJ

/-- At most one term produces the monomial of a diagonal test entry. -/
lemma good_unique (hG : ∀ c ∈ Gc, c.2.val < t) (htd : t ≤ d) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ bandPairs t)
    (h : expo σ ℓ = rowMonoB d t p + colMonoB d t p ∧ ∀ j, okc t Gc (σ j, j) (ℓ j))
    (h' : expo σ' ℓ' = rowMonoB d t p + colMonoB d t p ∧ ∀ j, okc t Gc (σ' j, j) (ℓ' j)) :
    σ = σ' ∧ ℓ = ℓ' := by
  obtain ⟨hpI, hpJ, hpc, hpc', -⟩ := bandPairs_facts hp
  obtain ⟨hR, hC⟩ := (expo_eq_iff σ ℓ _ _).mp h.1
  obtain ⟨hR', hC'⟩ := (expo_eq_iff σ' ℓ' _ _).mp h'.1
  have hF := okc_facts hG h.2
  have hF' := okc_facts hG h'.2
  have hl : ℓ = ℓ' := by
    funext j
    by_cases hj : j.val < t
    · exact fin3_eq ((hF j).1 hj) ((hF' j).1 hj)
        ((col_iff hpI hpJ hpc htd hR j hj).symm.trans (col_iff hpI hpJ hpc htd hR' j hj))
    · exact ((hF j).2 (by omega)).2.trans ((hF' j).2 (by omega)).2.symm
  refine ⟨Equiv.ext fun j => ?_, hl⟩
  by_cases hj : j.val < t
  · have hlj : ℓ' j = ℓ j := (congrFun hl j).symm
    rcases fin3_ne ((hF j).1 hj) with h1 | h2
    · have hc := (hR (σ j, j)).mp ⟨h1, rfl⟩
      have hc' := (hR' (σ' j, j)).mp ⟨hlj.trans h1, rfl⟩
      exact congrArg Prod.fst (mcells_unique hc hc' rfl)
    · have hc := (hC (σ j, j)).mp ⟨h2, rfl⟩
      have hc' := (hC' (σ' j, j)).mp ⟨hlj.trans h2, rfl⟩
      exact congrArg Prod.fst (mcells_unique hc hc' rfl)
  · exact ((hF j).2 (by omega)).1.trans ((hF' j).2 (by omega)).1.symm

/-- The term built from the two increasing matchings produces the monomial of a diagonal test
entry. -/
lemma good_exists (htd : t ≤ d) {p : Finset ℕ × Finset ℕ} (hp : p ∈ bandPairs t)
    (hGc : ∀ c, c ∈ mcells d t p.1 p.2 ∨ c ∈ mcells d t (Icc 1 t \ p.1) (Icc 1 t \ p.2) →
      c ∈ Gc) :
    ∃ (σ : Equiv.Perm (Fin d)) (ℓ : Fin d → Fin 3),
      expo σ ℓ = rowMonoB d t p + colMonoB d t p ∧ ∀ j, okc t Gc (σ j, j) (ℓ j) := by
  classical
  obtain ⟨hpI, hpJ, hpc, hpc', -⟩ := bandPairs_facts hp
  let F : ℕ → ℕ := fun b =>
    if b ∈ p.2 then incMatch p.1 p.2 b else incMatch (Icc 1 t \ p.1) (Icc 1 t \ p.2) b
  have hFr : ∀ b ∈ Icc 1 t, F b ∈ Icc 1 t ∧ (b ∈ p.2 → F b ∈ p.1) ∧
      (b ∉ p.2 → F b ∈ Icc 1 t \ p.1) := by
    intro b hb
    by_cases hb2 : b ∈ p.2
    · have hm : F b ∈ p.1 := by simp only [F, ite_eq_left hb2]; exact incMatch_mem hpc hb2
      exact ⟨hpI hm, fun _ => hm, fun h => absurd hb2 h⟩
    · have hm : F b ∈ Icc 1 t \ p.1 := by
        simp only [F, ite_eq_right hb2]; exact incMatch_mem hpc' (mem_sdiff.mpr ⟨hb, hb2⟩)
      exact ⟨(mem_sdiff.mp hm).1, fun h => absurd h hb2, fun _ => hm⟩
  have hcol : ∀ j : Fin d, j.val < t → t - j.val ∈ Icc 1 t := by
    intro j hj; rw [mem_Icc]; omega
  have hbound : ∀ j : Fin d, j.val < t → F (t - j.val) - 1 < d := by
    intro j hj
    have := mem_Icc.mp (hFr _ (hcol j hj)).1
    omega
  let f : Fin d → Fin d := fun j => if h : j.val < t then ⟨F (t - j.val) - 1, hbound j h⟩ else j
  have hf_lt : ∀ j : Fin d, ∀ h : j.val < t, (f j).val = F (t - j.val) - 1 := by
    intro j h; simp only [f, dite_eq_left h]
  have hf_ge : ∀ j : Fin d, ¬ j.val < t → f j = j := by
    intro j h; simp only [f, dite_eq_right h]
  have hinj : Function.Injective f := by
    intro j j' he
    by_cases hj : j.val < t <;> by_cases hj' : j'.val < t
    · have hv := congrArg Fin.val he
      rw [hf_lt j hj, hf_lt j' hj'] at hv
      have r1 := hFr _ (hcol j hj)
      have r2 := hFr _ (hcol j' hj')
      have hFe : F (t - j.val) = F (t - j'.val) := by
        have := mem_Icc.mp r1.1
        have := mem_Icc.mp r2.1
        omega
      have hb : t - j.val = t - j'.val := by
        by_cases b1 : t - j.val ∈ p.2 <;> by_cases b2 : t - j'.val ∈ p.2
        · have : incMatch p.1 p.2 (t - j.val) = incMatch p.1 p.2 (t - j'.val) := by
            simpa only [F, ite_eq_left b1, ite_eq_left b2] using hFe
          exact incMatch_inj hpc b1 b2 this
        · exact absurd (r1.2.1 b1) (hFe ▸ (mem_sdiff.mp (r2.2.2 b2)).2)
        · exact absurd (r2.2.1 b2) (hFe ▸ (mem_sdiff.mp (r1.2.2 b1)).2)
        · have : incMatch (Icc 1 t \ p.1) (Icc 1 t \ p.2) (t - j.val) =
              incMatch (Icc 1 t \ p.1) (Icc 1 t \ p.2) (t - j'.val) := by
            simpa only [F, ite_eq_right b1, ite_eq_right b2] using hFe
          exact incMatch_inj hpc' (mem_sdiff.mpr ⟨hcol j hj, b1⟩)
            (mem_sdiff.mpr ⟨hcol j' hj', b2⟩) this
      exact Fin.ext (by omega)
    · have hv := congrArg Fin.val he
      rw [hf_lt j hj, hf_ge j' hj'] at hv
      have := mem_Icc.mp (hFr _ (hcol j hj)).1
      omega
    · have hv := congrArg Fin.val he
      rw [hf_ge j hj, hf_lt j' hj'] at hv
      have := mem_Icc.mp (hFr _ (hcol j' hj')).1
      omega
    · rwa [hf_ge j hj, hf_ge j' hj'] at he
  let σ0 : Equiv.Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hσ0 : ∀ j, σ0 j = f j := fun j => rfl
  let ℓ0 : Fin d → Fin 3 := fun j =>
    if j.val < t then (if t - j.val ∈ p.2 then 1 else 2) else 0
  have hR : ∀ c : Fin d × Fin d, (ℓ0 c.2 = 1 ∧ σ0 c.2 = c.1) ↔ c ∈ mcells d t p.1 p.2 := by
    intro c
    rw [mem_mcells, hσ0]
    by_cases hc : c.2.val < t
    · by_cases hb : t - c.2.val ∈ p.2
      · have hl : ℓ0 c.2 = 1 := by simp only [ℓ0, ite_eq_left hc, ite_eq_left hb]
        have hFb : F (t - c.2.val) = incMatch p.1 p.2 (t - c.2.val) := ite_eq_left hb
        have h1 := mem_Icc.mp (hFr _ (hcol _ hc)).1
        rw [hl, show (f c.2 = c.1) ↔ (f c.2).val = c.1.val from Fin.ext_iff, hf_lt _ hc, ← hFb]
        constructor
        · rintro ⟨-, h⟩; exact ⟨hc, hb, by omega⟩
        · rintro ⟨-, -, h⟩; exact ⟨rfl, by omega⟩
      · have hl : ℓ0 c.2 = 2 := by simp only [ℓ0, ite_eq_left hc, ite_eq_right hb]
        rw [hl]
        constructor
        · rintro ⟨h, -⟩; exact absurd h (by decide)
        · rintro ⟨-, h, -⟩; exact absurd h hb
    · have hl : ℓ0 c.2 = 0 := by simp only [ℓ0, ite_eq_right hc]
      rw [hl]
      constructor
      · rintro ⟨h, -⟩; exact absurd h (by decide)
      · rintro ⟨h, -⟩; exact absurd h hc
  have hC : ∀ c : Fin d × Fin d, (ℓ0 c.2 = 2 ∧ σ0 c.2 = c.1) ↔
      c ∈ mcells d t (Icc 1 t \ p.1) (Icc 1 t \ p.2) := by
    intro c
    rw [mem_mcells, hσ0]
    by_cases hc : c.2.val < t
    · by_cases hb : t - c.2.val ∈ p.2
      · have hl : ℓ0 c.2 = 1 := by simp only [ℓ0, ite_eq_left hc, ite_eq_left hb]
        rw [hl]
        constructor
        · rintro ⟨h, -⟩; exact absurd h (by decide)
        · rintro ⟨-, h, -⟩; exact absurd hb (mem_sdiff.mp h).2
      · have hl : ℓ0 c.2 = 2 := by simp only [ℓ0, ite_eq_left hc, ite_eq_right hb]
        have hFb : F (t - c.2.val) =
            incMatch (Icc 1 t \ p.1) (Icc 1 t \ p.2) (t - c.2.val) := ite_eq_right hb
        have h1 := mem_Icc.mp (hFr _ (hcol _ hc)).1
        have hm : t - c.2.val ∈ Icc 1 t \ p.2 := mem_sdiff.mpr ⟨hcol _ hc, hb⟩
        rw [hl, show (f c.2 = c.1) ↔ (f c.2).val = c.1.val from Fin.ext_iff, hf_lt _ hc, ← hFb]
        constructor
        · rintro ⟨-, h⟩; exact ⟨hc, hm, by omega⟩
        · rintro ⟨-, -, h⟩; exact ⟨rfl, by omega⟩
    · have hl : ℓ0 c.2 = 0 := by simp only [ℓ0, ite_eq_right hc]
      rw [hl]
      constructor
      · rintro ⟨h, -⟩; exact absurd h (by decide)
      · rintro ⟨h, -⟩; exact absurd h hc
  refine ⟨σ0, ℓ0, (expo_eq_iff σ0 ℓ0 _ _).mpr ⟨hR, hC⟩, fun j => ?_⟩
  by_cases hj : j.val < t
  · by_cases hb : t - j.val ∈ p.2
    · have hl : ℓ0 j = 1 := by simp only [ℓ0, ite_eq_left hj, ite_eq_left hb]
      refine Or.inr ⟨by rw [hl]; decide, hGc _ (Or.inl ((hR (σ0 j, j)).mp ⟨hl, rfl⟩))⟩
    · have hl : ℓ0 j = 2 := by simp only [ℓ0, ite_eq_left hj, ite_eq_right hb]
      refine Or.inr ⟨by rw [hl]; decide, hGc _ (Or.inr ((hC (σ0 j, j)).mp ⟨hl, rfl⟩))⟩
  · have hl : ℓ0 j = 0 := by simp only [ℓ0, ite_eq_right hj]
    refine Or.inl ⟨hl, ?_, ?_⟩
    · show σ0 j = j
      rw [hσ0, hf_ge j hj]
    · show t ≤ j.val
      omega

end terms

/-! ### The band lemma -/

/-- **Lemma `le:bandrank`.**  Over any field `K`, let `1 ≤ t`, `2t ≤ d ≤ 4(t+1)`, and let
`D₁, D₂` be north-west diagrams of `0`-indexed cells with at least `dt` cells each.  If
`R_{Det_d}(D₁, D₂) ≤ w`, then `B t ≤ w`. -/
theorem B_le_of_cutLE_NW {K : Type*} [Field K] {d t w : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d)
    (hd : d ≤ 4 * (t + 1))
    {D₁ D₂ : Finset (Fin d × Fin d)} (h₁ : IsNWFin D₁) (h₂ : IsNWFin D₂)
    (hc₁ : d * t ≤ D₁.card) (hc₂ : d * t ≤ D₂.card)
    (h : CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w) : B t ≤ w := by
  classical
  have htd : t ≤ d := by omega
  set Gc : Finset (Fin d × Fin d) :=
    (D₁ ∩ D₂).filter fun c => c.1.val < t ∧ c.2.val < t with hGc_def
  have hG : ∀ c ∈ Gc, c.2.val < t := fun c hc => (mem_filter.mp hc).2.2
  have hfam : ∀ D : Finset (Fin d × Fin d), Gc ⊆ D → ∀ k, famA (K := K) Gc k ∈ coordSpace D := by
    intro D hD k
    unfold famA
    split_ifs with hk
    · exact Submodule.subset_span ⟨_, hD hk, rfl⟩
    · exact Submodule.zero_mem _
  have hsep := h (zDiag t) (d * d) (d * d) (famA Gc) (famA Gc)
    (hfam D₁ fun c hc => (mem_inter.mp (mem_filter.mp hc).1).1)
    (hfam D₂ fun c hc => (mem_inter.mp (mem_filter.mp hc).1).2)
  -- the cells of the matchings of a pair counted by `B t` lie in `Gc`
  have hcellsG : ∀ p ∈ bandPairs t, ∀ c, c ∈ mcells d t p.1 p.2 ∨
      c ∈ mcells d t (Icc 1 t \ p.1) (Icc 1 t \ p.2) → c ∈ Gc := by
    intro p hp c hc
    obtain ⟨hI, hJ, -, -, hB⟩ := bandPairs_facts hp
    have key : ∀ X Y : Finset ℕ, X ⊆ Icc 1 t → Y ⊆ Icc 1 t →
        List.Forall₂ (BandOK t) (listing X) (listing Y) → c ∈ mcells d t X Y → c ∈ Gc := by
      intro X Y hX hY hF hc
      have hXY : X.card = Y.card := by
        rw [← length_listing, ← length_listing]; exact hF.length_eq
      obtain ⟨h1, h2, h3⟩ := mem_mcells.mp hc
      have hb := incMatch_band hF h2
      have haI := hX (incMatch_mem hXY h2)
      have hbI := hY h2
      have hc2 : c.2.val + (t - c.2.val) = t := by omega
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_of_band_fin ht h2t hd h₁ hc₁ haI hbI hb c h3 hc2,
        mem_of_band_fin ht h2t hd h₂ hc₂ haI hbI hb c h3 hc2⟩, ?_, h1⟩
      have := mem_Icc.mp haI
      omega
    rcases hc with hc | hc
    · exact key _ _ hI hJ hB.1 hc
    · exact key _ _ sdiff_subset sdiff_subset hB.2 hc
  set P := restr (detPoly K d) (zDiag t) (famA (K := K) Gc) (famA Gc) with hP
  have hdiag : ∀ p q : {p // p ∈ bandPairs t}, p ≠ q →
      P.coeff (rowMonoB d t p.1 + colMonoB d t q.1) = 0 := by
    intro p q hpq
    rw [hP, coeff_restr_band]
    exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ℓ _ =>
      ite_eq_right fun hg => hpq (Subtype.ext (good_eq hG htd p.2 q.2 hg))
  have hne : ∀ p : {p // p ∈ bandPairs t},
      P.coeff (rowMonoB d t p.1 + colMonoB d t p.1) ≠ 0 := by
    intro p
    obtain ⟨σ0, ℓ0, h0⟩ := good_exists htd p.2 (hcellsG p.1 p.2)
    rw [hP, coeff_restr_band, Finset.sum_eq_single σ0, Finset.sum_eq_single ℓ0, ite_eq_left h0]
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with hs | hs <;> simp [hs]
    · intro ℓ _ hℓ
      exact ite_eq_right fun hg => hℓ (good_unique hG htd p.2 hg h0).2
    · simp
    · intro σ _ hσ
      exact Finset.sum_eq_zero fun ℓ _ => ite_eq_right fun hg => hσ (good_unique hG htd p.2 hg h0).1
    · simp
  have hdet : (Matrix.of fun p q : {p // p ∈ bandPairs t} =>
      P.coeff (rowMonoB d t p.1 + colMonoB d t q.1)).det ≠ 0 := by
    have : (Matrix.of fun p q : {p // p ∈ bandPairs t} =>
        P.coeff (rowMonoB d t p.1 + colMonoB d t q.1)) =
        Matrix.diagonal fun p => P.coeff (rowMonoB d t p.1 + colMonoB d t p.1) := by
      ext p q
      rw [Matrix.of_apply, Matrix.diagonal_apply]
      split_ifs with hpq
      · rw [hpq]
      · exact hdiag p q hpq
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => hne p
  have hrow : ∀ p : {p // p ∈ bandPairs t},
      ↑(rowMonoB d t p.1).support ⊆ Set.range (Sum.inl : Fin (d * d) → BVar d) := by
    intro p x hx
    rcases x with k | k
    · exact ⟨k, rfl⟩
    · exfalso
      exact (Finsupp.mem_support_iff.mp hx) (sumInl_inr _ k)
  have hcol : ∀ q : {p // p ∈ bandPairs t},
      ↑(colMonoB d t q.1).support ⊆ (Set.range (Sum.inl : Fin (d * d) → BVar d))ᶜ := by
    intro q x hx
    rcases x with k | k
    · exfalso
      exact (Finsupp.mem_support_iff.mp hx) (sumInr_inl _ k)
    · rintro ⟨y, hy⟩
      exact Sum.inl_ne_inr hy
  have := hsep.card_le_of_testMinor (fun p : {p // p ∈ bandPairs t} => rowMonoB d t p.1)
    (fun q => colMonoB d t q.1) hrow hcol hdet
  rwa [Fintype.card_coe, ← B_eq_card_bandPairs] at this

end DetOrbit
