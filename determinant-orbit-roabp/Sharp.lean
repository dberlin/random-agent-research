module

public import Mathlib
public import Rank
public import Scan
public import BandRank
public import Count
public import Upper

@[expose] public section

/-!
# The sharpened bound and the main theorem (Section `sec:sharp`, Theorem `th:main`)

* `wtCell`, `detPoly_weighted`: the weights `λ_{ij} = d·i + j` on `0`-indexed cells are
  injective and `Det_d` is weighted homogeneous for them.
* Lemma `le:shear`: the row move `rowMove i' i` and the column move `colMove j' j` are the
  leading coordinate sets of the images of coordinate spaces under the shears `rowShear i' i`
  (left multiplication by `1 + E_{i'i}`) and `colShear j' j` (right multiplication by
  `1 + E_{jj'}`), which fix `Det_d` (`lead_rowShear`, `lead_colShear`), so they do not increase
  the cut rank (`cutLE_rowMove`, `cutLE_colMove`).  Both are instances of a general shear
  `shearMat S π` and move `move S π`.
* Lemma `le:nw`: `exists_nw`.
* Theorem `th:sharp`: `sharp`; its consequence for ROABPs: `sharp_bound`.
* Theorem `th:main`: `main_theorem` (with the padding lemma `Roabp.pad` for the converse) and
  the `Θ` statement `main_theta`.
-/

namespace DetOrbit

open MvPolynomial Module Finset
open scoped Matrix

/-! ### General shears and moves -/

section Shear

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : ι → Prop) [DecidablePred S] (π : ι → ι)

/-- The nilpotent part of a shear: the matrix sending the unit vector of a cell `c` with `S c`
to the unit vector of `π c`, and the other unit vectors to `0`. -/
noncomputable def shearNil : Matrix ι ι K :=
  Matrix.of fun x y => if S y ∧ x = π y then 1 else 0

/-- The shear `1 + N`: it sends `e_c` to `e_c + e_{π c}` if `S c`, and fixes `e_c` otherwise. -/
noncomputable def shearMat : Matrix ι ι K := 1 + shearNil S π

/-- The move of a set of cells: every cell `c ∈ D` with `S c` and `π c ∉ D` is replaced by
`π c`. -/
def move (D : Finset ι) : Finset ι :=
  D.filter (fun c => ¬(S c ∧ π c ∉ D)) ∪ (D.filter (fun c => S c ∧ π c ∉ D)).image π

variable {S π}

omit [Fintype ι] in
lemma mem_move {D : Finset ι} {x : ι} :
    x ∈ move S π D ↔ (x ∈ D ∧ ¬(S x ∧ π x ∉ D)) ∨ ∃ c ∈ D, S c ∧ π c ∉ D ∧ π c = x := by
  simp only [move, mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨c, ⟨hc, h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, h1, h2, h3⟩
  · rintro (h | ⟨c, hc, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, ⟨hc, h1, h2⟩, h3⟩

omit [Fintype ι] in
lemma move_disjoint (D : Finset ι) :
    Disjoint (D.filter (fun c => ¬(S c ∧ π c ∉ D)))
      ((D.filter (fun c => S c ∧ π c ∉ D)).image π) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hx'
  exact (mem_filter.mp hc).2.2 (mem_filter.mp hx).1

omit [Fintype ι] in
/-- Moves preserve the number of cells. -/
theorem card_move (hinj : ∀ c c', S c → S c' → π c = π c' → c = c') (D : Finset ι) :
    (move S π D).card = D.card := by
  rw [move, card_union_of_disjoint (move_disjoint D), card_image_of_injOn, add_comm]
  · exact card_filter_add_card_filter_not _
  · intro c hc c' hc' h
    exact hinj c c' (mem_filter.mp hc).2.1 (mem_filter.mp hc').2.1 h

omit [Fintype ι] in
lemma sum_move (hinj : ∀ c c', S c → S c' → π c = π c' → c = c') (wt : ι → ℕ) (D : Finset ι) :
    ∑ x ∈ move S π D, wt x = ∑ x ∈ D.filter (fun c => ¬(S c ∧ π c ∉ D)), wt x +
      ∑ x ∈ D.filter (fun c => S c ∧ π c ∉ D), wt (π x) := by
  rw [move, sum_union (move_disjoint D), sum_image]
  intro c hc c' hc' h
  exact hinj c c' (mem_filter.mp hc).2.1 (mem_filter.mp hc').2.1 h

omit [Fintype ι] in
/-- Moves do not increase the total weight if `π` lowers the weights. -/
theorem sum_move_le (hinj : ∀ c c', S c → S c' → π c = π c' → c = c') {wt : ι → ℕ}
    (hwt : ∀ c, S c → wt (π c) < wt c) (D : Finset ι) :
    ∑ x ∈ move S π D, wt x ≤ ∑ x ∈ D, wt x := by
  rw [sum_move hinj, ← sum_filter_not_add_sum_filter D (fun c => S c ∧ π c ∉ D)]
  exact Nat.add_le_add_left (sum_le_sum fun c hc => (hwt c (mem_filter.mp hc).2.1).le) _

omit [Fintype ι] in
/-- A move that moves some cell strictly lowers the total weight. -/
theorem sum_move_lt (hinj : ∀ c c', S c → S c' → π c = π c' → c = c') {wt : ι → ℕ}
    (hwt : ∀ c, S c → wt (π c) < wt c) {D : Finset ι} {c : ι} (hc : c ∈ D) (hSc : S c)
    (hπc : π c ∉ D) : ∑ x ∈ move S π D, wt x < ∑ x ∈ D, wt x := by
  rw [sum_move hinj, ← sum_filter_not_add_sum_filter D (fun c => S c ∧ π c ∉ D)]
  refine Nat.add_lt_add_left (sum_lt_sum (fun c hc => (hwt c (mem_filter.mp hc).2.1).le)
    ⟨c, mem_filter.mpr ⟨hc, hSc, hπc⟩, hwt c hSc⟩) _

lemma shearNil_mul_self (hS : ∀ c, S c → ¬S (π c)) :
    (shearNil S π : Matrix ι ι K) * shearNil S π = 0 := by
  ext x y
  simp only [Matrix.mul_apply, shearNil, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : S z ∧ x = π z
  · have h2 : ¬(S y ∧ z = π y) := fun h2 => hS y h2.1 (h2.2 ▸ h1.1)
    simp [h2]
  · simp [h1]

/-- Shears are invertible: `(1 + N)(1 - N) = 1` since `N² = 0`. -/
theorem isUnit_shearMat (hS : ∀ c, S c → ¬S (π c)) : IsUnit (shearMat S π : Matrix ι ι K) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (B := 1 - shearNil S π) ?_)
  rw [shearMat, add_mul, one_mul, mul_sub, mul_one, shearNil_mul_self hS, sub_zero,
    sub_add_cancel]

/-- The image of a unit vector under a shear. -/
theorem shearMat_mulVec_single (c : ι) :
    (shearMat S π : Matrix ι ι K) *ᵥ Pi.single c 1 =
      Pi.single c 1 + if S c then Pi.single (π c) 1 else 0 := by
  funext x
  rw [Matrix.mulVec_single_one]
  by_cases hc : S c <;> by_cases hx : x = π c <;>
    simp [shearMat, shearNil, Matrix.col, Matrix.one_apply, hc, hx, Pi.single_apply, eq_comm]

/-- A shear applied to a vector. -/
theorem shearMat_mulVec (v : ι → K) (x : ι) :
    ((shearMat S π : Matrix ι ι K) *ᵥ v) x =
      v x + ∑ y ∈ Finset.univ.filter (fun y => S y ∧ x = π y), v y := by
  rw [shearMat, Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec]
  congr 1
  simp only [Matrix.mulVec, dotProduct, shearNil, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- The linear substitution of a shear, as used in `CutLE.map_toLin'`. -/
theorem shearMat_subst (x : ι) :
    (∑ y, C ((shearMat S π : Matrix ι ι K) x y) * X y : MvPolynomial ι K) =
      X x + ∑ y ∈ Finset.univ.filter (fun y => S y ∧ x = π y), X y := by
  simp only [shearMat, shearNil, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, map_add,
    add_mul, Finset.sum_add_distrib, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **The echelon basis of a sheared coordinate space** (proof of Lemma `le:shear`): every cell
of the moved set is a leading coordinate of the image of the coordinate space. -/
theorem move_subset_lead (hS : ∀ c, S c → ¬S (π c)) {wt : ι → ℕ}
    (hwt : ∀ c, S c → wt (π c) < wt c) (D : Finset ι) :
    move S π D ⊆ lead wt ((coordSpace D : Submodule K (ι → K)).map
      (Matrix.toLin' (shearMat S π))) := by
  intro x hx
  rw [mem_lead]
  have key : ∀ c ∈ D, (shearMat S π : Matrix ι ι K) *ᵥ Pi.single c 1 ∈
      (coordSpace D : Submodule K (ι → K)).map (Matrix.toLin' (shearMat S π)) :=
    fun c hc => ⟨Pi.single c 1, single_mem_coordSpace hc, by simp [Matrix.toLin'_apply]⟩
  have hunit : ∀ y, (Pi.single x (1 : K) : ι → K) y ≠ 0 → y ≠ x → wt x < wt y := by
    intro y hy hyx
    simp [hyx] at hy
  rcases mem_move.mp hx with ⟨hxD, hq⟩ | ⟨c, hcD, hSc, hπc, rfl⟩
  · by_cases hSx : S x
    · have hπx : π x ∈ D := by
        by_contra h
        exact hq ⟨hSx, h⟩
      refine ⟨Pi.single x 1, ?_, by simp, hunit⟩
      have : (Pi.single x (1 : K) : ι → K) = (shearMat S π : Matrix ι ι K) *ᵥ Pi.single x 1 -
          (shearMat S π : Matrix ι ι K) *ᵥ Pi.single (π x) 1 := by
        rw [shearMat_mulVec_single, shearMat_mulVec_single, ite_eq_left hSx, ite_eq_right (hS x hSx),
          add_zero, add_sub_cancel_right]
      rw [this]
      exact sub_mem (key x hxD) (key _ hπx)
    · refine ⟨Pi.single x 1, ?_, by simp, hunit⟩
      have : (Pi.single x (1 : K) : ι → K) =
          (shearMat S π : Matrix ι ι K) *ᵥ Pi.single x 1 := by
        rw [shearMat_mulVec_single, ite_eq_right hSx, add_zero]
      rw [this]
      exact key x hxD
  · have hne : π c ≠ c := fun h => hS c hSc (h.symm ▸ hSc)
    refine ⟨(shearMat S π : Matrix ι ι K) *ᵥ Pi.single c 1, key c hcD, ?_, ?_⟩
    · rw [shearMat_mulVec_single, ite_eq_left hSc]
      simp [hne]
    · intro y hy hyx
      rw [shearMat_mulVec_single, ite_eq_left hSc] at hy
      by_cases hyc : y = c
      · subst hyc
        exact hwt y hSc
      · simp [hyc, hyx] at hy

/-- **Lemma `le:shear` (leading coordinates).**  For injective weights lowered by `π`, the
leading coordinate set of the image of the coordinate space of `D` under the shear is the moved
set. -/
theorem lead_shear (hS : ∀ c, S c → ¬S (π c)) (hinj : ∀ c c', S c → S c' → π c = π c' → c = c')
    {wt : ι → ℕ} (hwti : Function.Injective wt) (hwt : ∀ c, S c → wt (π c) < wt c)
    (D : Finset ι) :
    lead wt ((coordSpace D : Submodule K (ι → K)).map (Matrix.toLin' (shearMat S π))) =
      move S π D := by
  refine (Finset.eq_of_subset_of_card_le (move_subset_lead hS hwt D) ?_).symm
  have hinjT : Function.Injective (Matrix.toLin' (shearMat S π : Matrix ι ι K)) :=
    fun v v' h => Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_shearMat hS)
      (by simpa only [Matrix.toLin'_apply] using h)
  rw [finrank_lead hwti, card_move hinj,
    ← (Submodule.equivMapOfInjective _ hinjT (coordSpace D)).finrank_eq, finrank_coordSpace]

/-- **Lemma `le:shear`.**  If the shear fixes `f` and `f` is weighted homogeneous for injective
weights lowered by `π`, then moves do not increase the cut rank of coordinate spaces. -/
theorem cutLE_move [Infinite K] {f : MvPolynomial ι K} {wt : ι → ℕ}
    (hf : ∃ e, ∀ μ ∈ f.support, ∑ x, μ x * wt x = e)
    (hdet : aeval (fun x => ∑ y, C ((shearMat S π : Matrix ι ι K) x y) * X y) f = C 1 * f)
    (hS : ∀ c, S c → ¬S (π c)) (hinj : ∀ c c', S c → S c' → π c = π c' → c = c')
    (hwti : Function.Injective wt) (hwt : ∀ c, S c → wt (π c) < wt c)
    {D₁ D₂ : Finset ι} {w : ℕ} (h : CutLE f (coordSpace D₁) (coordSpace D₂) w) :
    CutLE f (coordSpace (move S π D₁)) (coordSpace (move S π D₂)) w := by
  have := cutLE_lead_map (wt := wt) hf (shearMat S π) (isUnit_shearMat hS) 1 hdet h
  rwa [lead_shear hS hinj hwti hwt, lead_shear hS hinj hwti hwt] at this

end Shear

/-! ### Weights, row and column shears of `d × d` matrices -/

section Cells

variable {d : ℕ}

/-- The weight `λ_{ij} = d·i + j` of the `0`-indexed cell `(i, j)`. -/
def wtCell (d : ℕ) (c : Fin d × Fin d) : ℕ := d * c.1 + c.2

/-- The weights of the cells are distinct. -/
theorem wtCell_injective : Function.Injective (wtCell d) := by
  intro a b h
  simp only [wtCell] at h
  have ha := a.2.2
  have hb := b.2.2
  have h1 : (a.1 : ℕ) = b.1 := by
    rcases lt_trichotomy (a.1 : ℕ) b.1 with h' | h' | h'
    · have : d * (a.1 + 1) ≤ d * b.1 := Nat.mul_le_mul_left _ h'
      nlinarith
    · exact h'
    · have : d * (b.1 + 1) ≤ d * a.1 := Nat.mul_le_mul_left _ h'
      nlinarith
  rw [h1] at h
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

/-- `Det_d` is weighted homogeneous for the weights `λ`: every monomial comes from a
permutation `σ`, of weight `Σ_j (d·σ(j) + j) = (d + 1) Σ_j j`. -/
theorem detPoly_weighted (K : Type*) [Field K] (d : ℕ) :
    ∃ e, ∀ μ ∈ (detPoly K d).support, ∑ x, μ x * wtCell d x = e := by
  classical
  refine ⟨∑ j : Fin d, (d * (j : ℕ) + j), ?_⟩
  have hhom : IsWeightedHomogeneous (wtCell d) (detPoly K d) (∑ j : Fin d, (d * (j : ℕ) + j)) := by
    rw [detPoly, Matrix.det_apply]
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    have hprod : IsWeightedHomogeneous (wtCell d)
        (∏ j, (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin d × Fin d) K)) (σ j) j)
        (∑ j, wtCell d (σ j, j)) :=
      IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X K _ _
    have hsum : ∑ j, wtCell d (σ j, j) = ∑ j : Fin d, (d * (j : ℕ) + j) := by
      simp only [wtCell, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp σ (fun j => (j : ℕ))
    rw [hsum] at hprod
    intro μ hμ
    apply hprod
    contrapose hμ
    rw [Units.smul_def, coeff_smul, hμ, smul_zero]
  intro μ hμ
  have := hhom (mem_support_iff.mp hμ)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simpa [smul_eq_mul] using this

/-- The row shear: left multiplication of `d × d` matrices by `1 + E_{i'i}` (row `i` is added
to row `i'`), as a matrix on the cells. -/
noncomputable def rowShear (K : Type*) [Field K] (i' i : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  shearMat (fun c => c.1 = i) (fun c => (i', c.2))

/-- The column shear: right multiplication of `d × d` matrices by `1 + E_{jj'}` (column `j` is
added to column `j'`), as a matrix on the cells. -/
noncomputable def colShear (K : Type*) [Field K] (j' j : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  shearMat (fun c => c.2 = j) (fun c => (c.1, j'))

/-- The row move `σ_{i' ← i}`: every `(i, l) ∈ D` with `(i', l) ∉ D` is replaced by `(i', l)`. -/
def rowMove (i' i : Fin d) (D : Finset (Fin d × Fin d)) : Finset (Fin d × Fin d) :=
  move (fun c => c.1 = i) (fun c => (i', c.2)) D

/-- The column move `σ^{j' ← j}`: every `(k, j) ∈ D` with `(k, j') ∉ D` is replaced by
`(k, j')`. -/
def colMove (j' j : Fin d) (D : Finset (Fin d × Fin d)) : Finset (Fin d × Fin d) :=
  move (fun c => c.2 = j) (fun c => (c.1, j')) D

variable {K : Type*} [Field K]

/-- The row shear is left multiplication by `1 + E_{i'i}`. -/
theorem rowShear_mulVec (i' i : Fin d) (M : Fin d × Fin d → K) (a b : Fin d) :
    (rowShear K i' i *ᵥ M) (a, b) = M (a, b) + if a = i' then M (i, b) else 0 := by
  rw [rowShear, shearMat_mulVec]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (i, b)]
    · intro y hy hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
      exact absurd (Prod.ext hy.1 hy.2.2.symm) hne
    · intro h'
      simp [h] at h'
  · refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
    exact absurd hy.2.1 h

/-- The column shear is right multiplication by `1 + E_{jj'}`. -/
theorem colShear_mulVec (j' j : Fin d) (M : Fin d × Fin d → K) (a b : Fin d) :
    (colShear K j' j *ᵥ M) (a, b) = M (a, b) + if b = j' then M (a, j) else 0 := by
  rw [colShear, shearMat_mulVec]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (a, j)]
    · intro y hy hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
      exact absurd (Prod.ext hy.2.1.symm hy.1) hne
    · intro h'
      simp [h] at h'
  · refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
    exact absurd hy.2.2 h

/-- The row shear fixes `Det_d` (adding a row to another row). -/
theorem rowShear_det {i' i : Fin d} (hne : i' ≠ i) :
    aeval (fun x => ∑ y, C (rowShear K i' i x y) * X y) (detPoly K d) = C 1 * detPoly K d := by
  have hsub : ∀ a b : Fin d, (∑ y, C (rowShear K i' i (a, b) y) * X y :
      MvPolynomial (Fin d × Fin d) K) = X (a, b) + if a = i' then X (i, b) else 0 := by
    intro a b
    rw [rowShear, shearMat_subst]
    congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single (i, b)]
      · intro y hy hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
        exact absurd (Prod.ext hy.1 hy.2.2.symm) hne
      · intro h'
        simp [h] at h'
    · refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
      exact absurd hy.2.1 h
  rw [map_one, one_mul, detPoly, AlgHom.map_det]
  set M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d × Fin d) K) := Matrix.of fun i j => X (i, j)
  have : (aeval fun x => ∑ y, C (rowShear K i' i x y) * X y).mapMatrix M =
      M.updateRow i' (M i' + M i) := by
    refine Matrix.ext fun a b => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply]
    simp only [M, Matrix.of_apply, aeval_X, hsub]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_updateRow_add_self _ hne]

/-- The column shear fixes `Det_d` (adding a column to another column). -/
theorem colShear_det {j' j : Fin d} (hne : j' ≠ j) :
    aeval (fun x => ∑ y, C (colShear K j' j x y) * X y) (detPoly K d) = C 1 * detPoly K d := by
  have hsub : ∀ a b : Fin d, (∑ y, C (colShear K j' j (a, b) y) * X y :
      MvPolynomial (Fin d × Fin d) K) = X (a, b) + if b = j' then X (a, j) else 0 := by
    intro a b
    rw [colShear, shearMat_subst]
    congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single (a, j)]
      · intro y hy hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
        exact absurd (Prod.ext hy.2.1.symm hy.1) hne
      · intro h'
        simp [h] at h'
    · refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hy
      exact absurd hy.2.2 h
  rw [map_one, one_mul, detPoly, AlgHom.map_det]
  set M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d × Fin d) K) := Matrix.of fun i j => X (i, j)
  have : (aeval fun x => ∑ y, C (colShear K j' j x y) * X y).mapMatrix M =
      M.updateCol j' (fun k => M k j' + M k j) := by
    refine Matrix.ext fun a b => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply]
    simp only [M, Matrix.of_apply, aeval_X, hsub]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_updateCol_add_self _ hne]

lemma row_hyps {i' i : Fin d} (h : i' < i) :
    (∀ c : Fin d × Fin d, c.1 = i → ¬(i', c.2).1 = i) ∧
    (∀ c c' : Fin d × Fin d, c.1 = i → c'.1 = i → (i', c.2) = (i', c'.2) → c = c') ∧
    (∀ c : Fin d × Fin d, c.1 = i → wtCell d (i', c.2) < wtCell d c) := by
  refine ⟨fun c _ h' => h.ne h', fun c c' hc hc' he => ?_, fun c hc => ?_⟩
  · exact Prod.ext (hc.trans hc'.symm) (Prod.ext_iff.mp he).2
  · subst hc
    have : (i' : ℕ) < c.1 := h
    have hd : 0 < d := c.1.pos
    simp only [wtCell]
    have := Nat.mul_lt_mul_of_pos_left this hd
    omega

lemma col_hyps {j' j : Fin d} (h : j' < j) :
    (∀ c : Fin d × Fin d, c.2 = j → ¬(c.1, j').2 = j) ∧
    (∀ c c' : Fin d × Fin d, c.2 = j → c'.2 = j → (c.1, j') = (c'.1, j') → c = c') ∧
    (∀ c : Fin d × Fin d, c.2 = j → wtCell d (c.1, j') < wtCell d c) := by
  refine ⟨fun c _ h' => h.ne h', fun c c' hc hc' he => ?_, fun c hc => ?_⟩
  · exact Prod.ext (Prod.ext_iff.mp he).1 (hc.trans hc'.symm)
  · subst hc
    have : (j' : ℕ) < c.2 := h
    simp only [wtCell]
    omega

/-- **Lemma `le:shear`, row move (leading coordinates)**: `in((1 + E_{i'i}) D) = σ_{i'←i} D`. -/
theorem lead_rowShear {i' i : Fin d} (h : i' < i) (D : Finset (Fin d × Fin d)) :
    lead (wtCell d) ((coordSpace D : Submodule K (Fin d × Fin d → K)).map
      (Matrix.toLin' (rowShear K i' i))) = rowMove i' i D :=
  lead_shear (row_hyps h).1 (row_hyps h).2.1 wtCell_injective (row_hyps h).2.2 D

/-- **Lemma `le:shear`, column move (leading coordinates)**:
`in(D (1 + E_{jj'})) = σ^{j'←j} D`. -/
theorem lead_colShear {j' j : Fin d} (h : j' < j) (D : Finset (Fin d × Fin d)) :
    lead (wtCell d) ((coordSpace D : Submodule K (Fin d × Fin d → K)).map
      (Matrix.toLin' (colShear K j' j))) = colMove j' j D :=
  lead_shear (col_hyps h).1 (col_hyps h).2.1 wtCell_injective (col_hyps h).2.2 D

/-- **Lemma `le:shear`, row move**: `R(σD₁, σD₂) ≤ R(D₁, D₂)`. -/
theorem cutLE_rowMove [Infinite K] {i' i : Fin d} (h : i' < i) {D₁ D₂ : Finset (Fin d × Fin d)}
    {w : ℕ} (hc : CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w) :
    CutLE (detPoly K d) (coordSpace (rowMove i' i D₁)) (coordSpace (rowMove i' i D₂)) w :=
  cutLE_move (detPoly_weighted K d) (rowShear_det h.ne) (row_hyps h).1 (row_hyps h).2.1
    wtCell_injective (row_hyps h).2.2 hc

/-- **Lemma `le:shear`, column move**: `R(σD₁, σD₂) ≤ R(D₁, D₂)`. -/
theorem cutLE_colMove [Infinite K] {j' j : Fin d} (h : j' < j) {D₁ D₂ : Finset (Fin d × Fin d)}
    {w : ℕ} (hc : CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w) :
    CutLE (detPoly K d) (coordSpace (colMove j' j D₁)) (coordSpace (colMove j' j D₂)) w :=
  cutLE_move (detPoly_weighted K d) (colShear_det h.ne) (col_hyps h).1 (col_hyps h).2.1
    wtCell_injective (col_hyps h).2.2 hc

end Cells

/-! ### Lemma `le:nw` and Theorem `th:sharp` -/

section NW

variable {K : Type*} [Field K] {d : ℕ}

/-- A set of cells that is not a north-west diagram has a row defect or a column defect. -/
lemma defect_of_not_nw {D : Finset (Fin d × Fin d)} (h : ¬IsNWFin D) :
    (∃ i' i : Fin d, i' < i ∧ ∃ l, (i, l) ∈ D ∧ (i', l) ∉ D) ∨
      (∃ j' j : Fin d, j' < j ∧ ∃ k, (k, j) ∈ D ∧ (k, j') ∉ D) := by
  unfold IsNWFin at h
  push Not at h
  obtain ⟨⟨i, j⟩, hc, i', j', hi, hj, hn⟩ := h
  by_cases h' : (i', j) ∈ D
  · refine Or.inr ⟨j', j, lt_of_le_of_ne hj ?_, i', h', hn⟩
    rintro rfl
    exact hn h'
  · refine Or.inl ⟨i', i, lt_of_le_of_ne hi ?_, j, hc, h'⟩
    rintro rfl
    exact h' hc

/-- One step of the descent in Lemma `le:nw`: a pair that is not a pair of north-west diagrams
can be moved to a pair of the same sizes, with `R` not larger and smaller total weight. -/
lemma nw_step [Infinite K] {D₁ D₂ : Finset (Fin d × Fin d)} {w : ℕ}
    (hc : CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w)
    (hn : ¬(IsNWFin D₁ ∧ IsNWFin D₂)) :
    ∃ E₁ E₂ : Finset (Fin d × Fin d), E₁.card = D₁.card ∧ E₂.card = D₂.card ∧
      CutLE (detPoly K d) (coordSpace E₁) (coordSpace E₂) w ∧
      ∑ x ∈ E₁, wtCell d x + ∑ x ∈ E₂, wtCell d x < ∑ x ∈ D₁, wtCell d x + ∑ x ∈ D₂, wtCell d x := by
  -- a general move with a defect in one of the two sets
  have gen : ∀ (S : Fin d × Fin d → Prop) [DecidablePred S] (π : Fin d × Fin d → Fin d × Fin d),
      (∀ c c', S c → S c' → π c = π c' → c = c') → (∀ c, S c → wtCell d (π c) < wtCell d c) →
      (CutLE (detPoly K d) (coordSpace (move S π D₁)) (coordSpace (move S π D₂)) w) →
      ((∃ c ∈ D₁, S c ∧ π c ∉ D₁) ∨ (∃ c ∈ D₂, S c ∧ π c ∉ D₂)) →
      ∃ E₁ E₂ : Finset (Fin d × Fin d), E₁.card = D₁.card ∧ E₂.card = D₂.card ∧
        CutLE (detPoly K d) (coordSpace E₁) (coordSpace E₂) w ∧
        ∑ x ∈ E₁, wtCell d x + ∑ x ∈ E₂, wtCell d x <
          ∑ x ∈ D₁, wtCell d x + ∑ x ∈ D₂, wtCell d x := by
    intro S _ π hinj hwt hcut hdef
    refine ⟨move S π D₁, move S π D₂, card_move hinj D₁, card_move hinj D₂, hcut, ?_⟩
    rcases hdef with ⟨c, hcD, hSc, hπc⟩ | ⟨c, hcD, hSc, hπc⟩
    · exact Nat.add_lt_add_of_lt_of_le (sum_move_lt hinj hwt hcD hSc hπc) (sum_move_le hinj hwt D₂)
    · exact Nat.add_lt_add_of_le_of_lt (sum_move_le hinj hwt D₁) (sum_move_lt hinj hwt hcD hSc hπc)
  have hrow : ∀ i' i : Fin d, i' < i → ((∃ l, (i, l) ∈ D₁ ∧ (i', l) ∉ D₁) ∨
      (∃ l, (i, l) ∈ D₂ ∧ (i', l) ∉ D₂)) → ∃ E₁ E₂ : Finset (Fin d × Fin d), E₁.card = D₁.card ∧
        E₂.card = D₂.card ∧ CutLE (detPoly K d) (coordSpace E₁) (coordSpace E₂) w ∧
        ∑ x ∈ E₁, wtCell d x + ∑ x ∈ E₂, wtCell d x <
          ∑ x ∈ D₁, wtCell d x + ∑ x ∈ D₂, wtCell d x := by
    intro i' i h hd
    refine gen (fun c => c.1 = i) (fun c => (i', c.2)) (row_hyps h).2.1 (row_hyps h).2.2
      (cutLE_rowMove h hc) ?_
    rcases hd with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
    · exact Or.inl ⟨(i, l), h1, rfl, h2⟩
    · exact Or.inr ⟨(i, l), h1, rfl, h2⟩
  have hcol : ∀ j' j : Fin d, j' < j → ((∃ k, (k, j) ∈ D₁ ∧ (k, j') ∉ D₁) ∨
      (∃ k, (k, j) ∈ D₂ ∧ (k, j') ∉ D₂)) → ∃ E₁ E₂ : Finset (Fin d × Fin d), E₁.card = D₁.card ∧
        E₂.card = D₂.card ∧ CutLE (detPoly K d) (coordSpace E₁) (coordSpace E₂) w ∧
        ∑ x ∈ E₁, wtCell d x + ∑ x ∈ E₂, wtCell d x <
          ∑ x ∈ D₁, wtCell d x + ∑ x ∈ D₂, wtCell d x := by
    intro j' j h hd
    refine gen (fun c => c.2 = j) (fun c => (c.1, j')) (col_hyps h).2.1 (col_hyps h).2.2
      (cutLE_colMove h hc) ?_
    rcases hd with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · exact Or.inl ⟨(k, j), h1, rfl, h2⟩
    · exact Or.inr ⟨(k, j), h1, rfl, h2⟩
  rcases not_and_or.mp hn with h1 | h2
  · rcases defect_of_not_nw h1 with ⟨i', i, h, l, hl⟩ | ⟨j', j, h, k, hk⟩
    · exact hrow i' i h (Or.inl ⟨l, hl⟩)
    · exact hcol j' j h (Or.inl ⟨k, hk⟩)
  · rcases defect_of_not_nw h2 with ⟨i', i, h, l, hl⟩ | ⟨j', j, h, k, hk⟩
    · exact hrow i' i h (Or.inr ⟨l, hl⟩)
    · exact hcol j' j h (Or.inr ⟨k, hk⟩)

/-- **Lemma `le:nw`.**  Over an infinite field, for all subspaces `U, V` of `d × d` matrices
with `R_{Det_d}(U, V) ≤ w` there are north-west diagrams `D₁, D₂` with `|D₁| = dim U`,
`|D₂| = dim V` and `R_{Det_d}(D₁, D₂) ≤ w`. -/
theorem exists_nw [Infinite K] {U V : Submodule K (Fin d × Fin d → K)} {w : ℕ}
    (h : CutLE (detPoly K d) U V w) :
    ∃ D₁ D₂ : Finset (Fin d × Fin d), IsNWFin D₁ ∧ IsNWFin D₂ ∧ D₁.card = finrank K U ∧
      D₂.card = finrank K V ∧ CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w := by
  have key : ∀ n, ∀ D₁ D₂ : Finset (Fin d × Fin d),
      ∑ x ∈ D₁, wtCell d x + ∑ x ∈ D₂, wtCell d x = n →
      CutLE (detPoly K d) (coordSpace D₁) (coordSpace D₂) w →
      ∃ E₁ E₂ : Finset (Fin d × Fin d), IsNWFin E₁ ∧ IsNWFin E₂ ∧ E₁.card = D₁.card ∧
        E₂.card = D₂.card ∧ CutLE (detPoly K d) (coordSpace E₁) (coordSpace E₂) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D₁ D₂ hn hc
      by_cases hnw : IsNWFin D₁ ∧ IsNWFin D₂
      · exact ⟨D₁, D₂, hnw.1, hnw.2, rfl, rfl, hc⟩
      · obtain ⟨E₁, E₂, hE₁, hE₂, hcE, hlt⟩ := nw_step hc hnw
        obtain ⟨G₁, G₂, h1, h2, h3, h4, h5⟩ := ih _ (hn ▸ hlt) E₁ E₂ rfl hcE
        exact ⟨G₁, G₂, h1, h2, h3.trans hE₁, h4.trans hE₂, h5⟩
  obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ :=
    key _ _ _ rfl (cutLE_lead (wt := wtCell d) (detPoly_weighted K d) h)
  exact ⟨E₁, E₂, h1, h2, h3.trans (finrank_lead wtCell_injective U),
    h4.trans (finrank_lead wtCell_injective V), h5⟩

/-- **Theorem `th:sharp`.**  Over an infinite field `K`, let `1 ≤ t`, `2t ≤ d ≤ 4(t+1)`.  If
`U, V ⊆ Mat_d(K)` both have dimension at least `dt`, then `R_{Det_d}(U, V) ≥ B_t`: any bound
`R_{Det_d}(U, V) ≤ w` has `B_t ≤ w`. -/
theorem sharp [Infinite K] {t w : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1))
    {U V : Submodule K (Fin d × Fin d → K)} (hU : d * t ≤ finrank K U) (hV : d * t ≤ finrank K V)
    (h : CutLE (detPoly K d) U V w) : B t ≤ w := by
  obtain ⟨D₁, D₂, h1, h2, c1, c2, hc⟩ := exists_nw h
  exact B_le_of_cutLE_NW ht h2t hd h1 h2 (c1 ▸ hU) (c2 ▸ hV) hc

end NW

/-! ### Theorem `th:sharp` for ROABPs in the affine orbit -/

section Assembly

variable {F : Type*} [Field F]

/-- `Det_d` over `F`, mapped to an extension field `K`, is `Det_d` over `K`. -/
lemma map_detPoly (K : Type*) [Field K] [Algebra F K] (d : ℕ) :
    MvPolynomial.map (algebraMap F K) (detPoly F d) = detPoly K d := by
  rw [detPoly, detPoly, RingHom.map_det]
  congr 1
  exact Matrix.ext fun i j => by simp [RingHom.mapMatrix_apply]

/-- **Theorem `th:sharp`, consequence.**  Let `F` be any field, `d ≥ 2`, `p ≥ 0`.  If an ROABP
`H` over `F` on the `d² + p` variables `(Fin d × Fin d) ⊕ Fin p`, reading them in any order,
computes `Det_d(ρ(Ax + b))` with `A` invertible (the hypotheses of `elementary_bound`), then its
width is at least `B_{⌊d/2⌋}`. -/
theorem sharp_bound {d p n w : ℕ} (hd : 2 ≤ d)
    (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
    (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F) (hA : IsUnit A)
    (b : (Fin d × Fin d) ⊕ Fin p → F)
    (hH : H.eval = MvPolynomial.aeval
      (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d)) :
    B (d / 2) ≤ w := by
  classical
  let L : (Fin d × Fin d) ⊕ Fin p → Fin d × Fin d → F := fun s ij => A (Sum.inl ij) s
  let Z0 : Fin d × Fin d → F := fun ij => b (Sum.inl ij)
  have hL : Submodule.span F (Set.range L) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun Mx => ?_
    let v : (Fin d × Fin d) ⊕ Fin p → F := Sum.elim Mx 0
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨A⁻¹ *ᵥ v, ?_⟩
    funext ij
    have := congrFun (show A *ᵥ (A⁻¹ *ᵥ v) = v by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) (Sum.inl ij)
    simp only [Matrix.mulVec, dotProduct, v, Sum.elim_inl] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hH' : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s)
      (detPoly F d) := by
    rw [hH]
    exact congrArg (fun g => aeval g (detPoly F d)) (funext fun x => add_comm _ _)
  have h2 : 2 * (d / 2) ≤ d := by omega
  obtain ⟨U, V, hU, hV, hc⟩ := exists_cut_pair (detPoly F d) Z0 L hL H hH' (d * (d / 2)) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    calc 2 * (d * (d / 2)) = d * (2 * (d / 2)) := by ring
      _ ≤ d * d := Nat.mul_le_mul_left _ h2)
  rw [map_detPoly] at hc
  exact sharp (by omega) h2 (by omega) hU.ge hV.ge hc

end Assembly

/-! ### Padding by dummy variables -/

namespace Roabp

variable {K : Type*} [Field K] {σ : Type*} {n w : ℕ}

/-- **Padding.**  An ROABP on `σ` gives one on `σ ⊕ Fin p` of the same width: the dummy
variables are read last, with identity factors. -/
noncomputable def pad (H : Roabp K σ n w) (p : ℕ) : Roabp K (σ ⊕ Fin p) (n + p) w where
  order := finSumFinEquiv.symm.trans (Equiv.sumCongr H.order (Equiv.refl (Fin p)))
  u := H.u
  v := H.v
  M := Fin.append H.M (fun _ => 1)

lemma pad_factor_castAdd (H : Roabp K σ n w) (p : ℕ) (k : Fin n) :
    (H.pad p).factor (Fin.castAdd p k) = (H.factor k).map (rename Sum.inl) := by
  refine Matrix.ext fun i j => ?_
  simp only [factor, pad, Matrix.map_apply, Fin.append_left, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
  rw [show (X (Sum.inl (H.order k)) : MvPolynomial (σ ⊕ Fin p) K) =
    rename Sum.inl (X (H.order k)) from (rename_X _ _).symm, Polynomial.aeval_algHom_apply]

lemma pad_factor_natAdd (H : Roabp K σ n w) (p : ℕ) (k : Fin p) :
    (H.pad p).factor (Fin.natAdd n k) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [factor, pad, Matrix.map_apply, Fin.append_right, Matrix.one_apply]
  split_ifs <;> simp

/-- The padded program computes the same polynomial, in the larger set of variables. -/
theorem eval_pad (H : Roabp K σ n w) (p : ℕ) : (H.pad p).eval = rename Sum.inl H.eval := by
  set f := (rename Sum.inl : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ Fin p) K).toRingHom
  have hlist : List.ofFn (H.pad p).factor =
      List.ofFn (fun k => f.mapMatrix (H.factor k)) ++ List.replicate p 1 := by
    rw [List.ofFn_add]
    congr 1
    · congr 1
      funext k
      exact pad_factor_castAdd H p k
    · rw [← List.ofFn_const]
      congr 1
      funext k
      exact pad_factor_natAdd H p k
  have hprod : (List.ofFn (H.pad p).factor).prod = (List.ofFn H.factor).prod.map f := by
    rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one, ← RingHom.mapMatrix_apply,
      map_list_prod, List.map_ofFn]
    rfl
  have hf : ∀ q, rename Sum.inl q = f q := fun q => rfl
  rw [eval, eval, hprod, hf, RingHom.map_dotProduct]
  congr 1
  · funext i
    simp [f, pad]
  · funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 1
    funext j
    simp [f, pad]

/-- Padding keeps the degrees of the factors bounded by one. -/
theorem pad_natDegree (H : Roabp K σ n w) (p : ℕ) (hH : ∀ k i j, (H.M k i j).natDegree ≤ 1) :
    ∀ k i j, ((H.pad p).M k i j).natDegree ≤ 1 := by
  intro k i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa [pad, Fin.append_left] using hH k i j
  · simp only [pad, Fin.append_right, Matrix.one_apply]
    split_ifs <;> simp

end Roabp

/-! ### Numerics for the upper bound -/

/-- `binom(2k, k)² (3k + 1) ≤ 16^k`, that is `binom(2k, k) ≤ 4^k / √(3k + 1)`. -/
theorem centralBinom_sq_le (k : ℕ) : k.centralBinom ^ 2 * (3 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h3 : (2 * (2 * k + 1)) ^ 2 * (3 * k + 4) ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
      nlinarith
    have key : (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (3 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have e : (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (3 * (k + 1) + 1)) =
          (2 * (2 * k + 1)) ^ 2 * k.centralBinom ^ 2 * (3 * k + 4) := by
        rw [← mul_pow, ← mul_assoc, ← mul_pow, h]
        ring
      rw [e]
      calc (2 * (2 * k + 1)) ^ 2 * k.centralBinom ^ 2 * (3 * k + 4)
          = k.centralBinom ^ 2 * ((2 * (2 * k + 1)) ^ 2 * (3 * k + 4)) := by ring
        _ ≤ k.centralBinom ^ 2 * (16 * (k + 1) ^ 2 * (3 * k + 1)) := Nat.mul_le_mul_left _ h3
        _ = (k + 1) ^ 2 * 16 * (k.centralBinom ^ 2 * (3 * k + 1)) := by ring
        _ ≤ (k + 1) ^ 2 * 16 * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- `binom(d+1, ⌊(d+1)/2⌋)² · d ≤ 4 · 4^d`. -/
theorem choose_half_sq_le (d : ℕ) : (d + 1).choose ((d + 1) / 2) ^ 2 * d ≤ 4 * 4 ^ d := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    have h2 : 2 * (2 * k + 1).choose k = (k + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have := centralBinom_sq_le (k + 1)
    have e : (4 : ℕ) ^ (2 * k) = 16 ^ k := by rw [pow_mul]; norm_num
    rw [e]
    rw [← h2, show (16 : ℕ) ^ (k + 1) = 16 ^ k * 16 from pow_succ 16 k] at this
    nlinarith [Nat.zero_le ((2 * k + 1).choose k ^ 2 * k), Nat.zero_le ((2 * k + 1).choose k ^ 2)]
  · have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ← Nat.centralBinom_eq_two_mul_choose]
    have := centralBinom_sq_le (k + 1)
    have e : (4 : ℕ) ^ (2 * k + 1) = 4 * 16 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [e]
    rw [show (16 : ℕ) ^ (k + 1) = 16 ^ k * 16 from pow_succ 16 k] at this
    nlinarith [Nat.zero_le ((k + 1).centralBinom ^ 2 * k), Nat.zero_le ((k + 1).centralBinom ^ 2)]

/-- The width of the program of Proposition `pr:upper` is at most `2 · 2^d / √d`. -/
theorem choose_half_le_real {d : ℕ} (hd : 1 ≤ d) :
    ((d + 1).choose ((d + 1) / 2) : ℝ) ≤ 2 * 2 ^ d / Real.sqrt d := by
  have h := choose_half_sq_le d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hR : ((d + 1).choose ((d + 1) / 2) : ℝ) ^ 2 * d ≤ (2 * 2 ^ d) ^ 2 := by
    have : (((d + 1).choose ((d + 1) / 2) ^ 2 * d : ℕ) : ℝ) ≤ ((4 * 4 ^ d : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    calc _ ≤ (4 : ℝ) * 4 ^ d := this
      _ = (2 * 2 ^ d) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  rw [le_div_iff₀ hs]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt hdpos.le]
  exact hR

private theorem lower_scaled {d : ℕ} (hd : 2 ≤ d) {denomScale : ℝ} (hK : 0 < denomScale) :
    (1 / (24 * denomScale)) * 2 ^ d / Real.sqrt d ≤
      (4 : ℝ) ^ (d / 2) / (12 * denomScale * Real.sqrt (d / 2 : ℕ)) := by
  set t := d / 2 with ht
  have ht1 : 1 ≤ t := by omega
  have h2 : d ≤ 2 * t + 1 := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
  have hsle : Real.sqrt (t : ℝ) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show t ≤ d by omega))
  have hpow : (2 : ℝ) ^ d ≤ 2 * 4 ^ t := by
    calc (2 : ℝ) ^ d ≤ 2 ^ (2 * t + 1) := pow_le_pow_right₀ (by norm_num) h2
      _ = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [div_le_div_iff₀ hsd (by positivity)]
  have e : (1 / (24 * denomScale)) * 2 ^ d * (12 * denomScale * Real.sqrt t) =
      2 ^ d * Real.sqrt t / 2 := by
    field_simp
    ring
  rw [e]
  have := mul_le_mul hpow hsle hst.le (by positivity)
  linarith

set_option maxRecDepth 16384 in
/-- The closed form of Lemma `le:count` at `t = ⌊d/2⌋` is at least `2^d / (24 · 4^8192 · √d)`. -/
theorem lower_closed_form {d : ℕ} (hd : 2 ≤ d) :
    (1 / (24 * 4 ^ 8192) : ℝ) * 2 ^ d / Real.sqrt d ≤
      (4 : ℝ) ^ (d / 2) / (12 * 4 ^ 8192 * Real.sqrt (d / 2 : ℕ)) :=
  lower_scaled hd (denomScale := (4 : ℝ) ^ 8192) (by positivity)

/-! ### Theorem `th:main` -/

/-- **Theorem `th:main`.**  Let `F` be a field, `d ≥ 2`, `r = d - ⌊√⌈d²/2⌉⌋`, `t = ⌊d/2⌋`.
* For every `p ≥ 0`, every ROABP over `F` on the `d² + p` variables `(Fin d × Fin d) ⊕ Fin p`,
  in any order, computing `Det_d(ρ(Ax + b))` with `A` invertible has width
  `w ≥ max (binom (2r) r) B_t`, and also `w ≥ 2^d / (24 · 4^8192 · √d)`;
* `B_t ≥ 2^t` and `B_t ≥ 4^t / (12 · 4^8192 · √t)`;
* conversely, for every `p ≥ 0` there is an ROABP of width `binom (d+1) ⌊(d+1)/2⌋` on
  `(Fin d × Fin d) ⊕ Fin p`, with factors of degree at most one, computing `Det_d ∘ ρ` (that is,
  `A = 1`, `b = 0`; Proposition `pr:upper` padded by `Roabp.pad`), and this width is at most
  `2 · 2^d / √d`.
The constants do not depend on `d`, `p`, `F`: this is the `Θ(2^d / √d)` statement, made explicit
in `main_theta`. -/
theorem main_theorem {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) :
    (∀ (p n w : ℕ) (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
      (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F), IsUnit A →
      ∀ (b : (Fin d × Fin d) ⊕ Fin p → F),
      H.eval = MvPolynomial.aeval
        (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d) →
      max ((2 * (d - Nat.sqrt ((d * d + 1) / 2))).choose (d - Nat.sqrt ((d * d + 1) / 2)))
          (B (d / 2)) ≤ w ∧
        (1 / (24 * 4 ^ 8192) : ℝ) * 2 ^ d / Real.sqrt d ≤ w) ∧
    2 ^ (d / 2) ≤ B (d / 2) ∧
    (4 : ℝ) ^ (d / 2) / (12 * 4 ^ 8192 * Real.sqrt (d / 2 : ℕ)) ≤ B (d / 2) ∧
    (∀ p : ℕ, ∃ H : Roabp F ((Fin d × Fin d) ⊕ Fin p) (d * d + p) ((d + 1).choose ((d + 1) / 2)),
      (∀ k i j, (H.M k i j).natDegree ≤ 1) ∧
      H.eval = MvPolynomial.aeval
        (fun ij => ∑ s, C ((1 : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F)
          (Sum.inl ij) s) * X s + C ((0 : (Fin d × Fin d) ⊕ Fin p → F) (Sum.inl ij)))
        (detPoly F d)) ∧
    ((d + 1).choose ((d + 1) / 2) : ℝ) ≤ 2 * 2 ^ d / Real.sqrt d := by
  have hB := B_ge (d / 2) (by omega)
  refine ⟨fun p n w H A hA b hH => ⟨max_le (elementary_bound hd H A hA b hH)
      (sharp_bound hd H A hA b hH), ?_⟩, two_pow_le_B' _, hB, fun p => ?_,
    choose_half_le_real (by omega)⟩
  · exact (lower_closed_form hd).trans (hB.trans (by exact_mod_cast sharp_bound hd H A hA b hH))
  · obtain ⟨H0, -, hdeg, hev⟩ := exists_roabp_det_rowOrder (F := F) (d := d) (by omega)
    refine ⟨H0.pad p, H0.pad_natDegree p hdeg, ?_⟩
    rw [Roabp.eval_pad, hev]
    have : (fun ij : Fin d × Fin d => ∑ s, C ((1 : Matrix ((Fin d × Fin d) ⊕ Fin p)
        ((Fin d × Fin d) ⊕ Fin p) F) (Sum.inl ij) s) * X s +
          C ((0 : (Fin d × Fin d) ⊕ Fin p → F) (Sum.inl ij))) =
        fun ij => (X (Sum.inl ij) : MvPolynomial ((Fin d × Fin d) ⊕ Fin p) F) := by
      funext ij
      simp [Matrix.one_apply]
    have he : (rename Sum.inl : MvPolynomial (Fin d × Fin d) F →ₐ[F]
        MvPolynomial ((Fin d × Fin d) ⊕ Fin p) F) =
        aeval fun ij => X (Sum.inl ij) := algHom_ext fun i => by simp
    rw [this, he]

universe u

/-- **The `Θ` statement of Theorem `th:main`**, with explicit absolute constants: for all
`d ≥ 2`, every field `F` and every `p ≥ 0`, every ROABP over `F` on `(Fin d × Fin d) ⊕ Fin p`
computing a polynomial `Det_d(ρ(Ax + b))` of the affine orbit has width at least `c 2^d / √d`,
and some ROABP computing `Det_d ∘ ρ` itself (`A = 1`, `b = 0`) has width at most `C 2^d / √d`. -/
theorem main_theta : ∃ c C' : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d → ∀ p : ℕ,
    (∀ (n w : ℕ) (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
      (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F), IsUnit A →
      ∀ (b : (Fin d × Fin d) ⊕ Fin p → F),
      H.eval = MvPolynomial.aeval
        (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d) →
      c * 2 ^ d / Real.sqrt d ≤ w) ∧
    ∃ (w : ℕ) (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) (d * d + p) w),
      (w : ℝ) ≤ C' * 2 ^ d / Real.sqrt d ∧
      H.eval = MvPolynomial.aeval
        (fun ij => ∑ s, C ((1 : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F)
          (Sum.inl ij) s) * X s + C ((0 : (Fin d × Fin d) ⊕ Fin p → F) (Sum.inl ij)))
        (detPoly F d) := by
  refine ⟨1 / (24 * 4 ^ 8192), 2, by positivity, fun F _ d hd p => ⟨fun n w H A hA b hH =>
    ((main_theorem hd).1 p n w H A hA b hH).2, ?_⟩⟩
  obtain ⟨H, -, hH⟩ := (main_theorem (F := F) hd).2.2.2.1 p
  exact ⟨_, H, (main_theorem (F := F) hd).2.2.2.2, hH⟩

end DetOrbit
