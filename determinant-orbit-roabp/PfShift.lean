module

public import Mathlib
public import CutDef
public import Rank
public import Pfaffian

@[expose] public section

/-!
# Lemma `le:pfshift`: degeneration of Pfaffian cut systems to shifted graphs

Section "Proofs for the Pfaffian", subsection "Congruence and degeneration to shifted graphs".
The ambient space is `Edge n → K` and `f = pfPoly K n`.

* `wtE e = 2^a + 2^b` for the edge `e = ab`; it is injective (`wtE_injective`) and `pfPoly K n`
  is weighted homogeneous for it (`pfPoly_isWeightedHomogeneous`, `pfPoly_homog`): each matching
  monomial covers every vertex exactly once.
* `Tm i j` is the congruence `X ↦ T X Tᵀ`, `T = 1 + E_{ij}` (so `T e_j = e_j + e_i`), written as
  a matrix on edge coordinates: the new `ik`-coordinate picks up `± x_{jk}`.  It is invertible
  (`isUnit_Tm`) and preserves the Pfaffian (`pfPoly_Tm`, an instance of eq. (pfcong) via
  `pfaff_transvection`).
* `shiftMove i j G`: each lone `jk ∈ G` (`ik ∉ G`, `k ∉ {i, j}`) is replaced by `ik`.  For `i < j`,
  `lead_shift` computes the leading coordinates of `T · coordSpace G` as `shiftMove i j G`;
  `card_shiftMove`, `wsum_shiftMove_le`, `wsum_shiftMove_lt`: same size, total weight does not
  increase, and strictly decreases if some `jk ∈ G` has `ik ∉ G`.
* `IsShiftedE G`, `isShiftedE_of_closed`: shifted graphs; closure under all moves implies shifted.
* `pfshift_nested` (Lemma `le:pfshift` for nested systems) and `pfshift` (single pair).
-/

namespace DetOrbit

open MvPolynomial Module Finset
open scoped Matrix

variable {n : ℕ}

/-! ### Weights -/

/-- The weight `2^a + 2^b` of the edge `ab` (vertex `a` has weight `2^a`). -/
def wtE (e : Edge n) : ℕ := 2 ^ (e.1.1 : ℕ) + 2 ^ (e.1.2 : ℕ)

lemma log_two_pow_add {a b : ℕ} (h : a < b) : Nat.log 2 (2 ^ a + 2 ^ b) = b := by
  have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) h
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_add_left _ _
  · rw [pow_succ]; omega

/-- Distinct edges have distinct weights. -/
theorem wtE_injective : Function.Injective (wtE (n := n)) := by
  intro e f h
  have he := Fin.lt_def.mp e.2
  have hf := Fin.lt_def.mp f.2
  unfold wtE at h
  have h2 : (e.1.2 : ℕ) = f.1.2 := by
    rw [← log_two_pow_add he, h, log_two_pow_add hf]
  have h1 : (e.1.1 : ℕ) = f.1.1 := by
    rw [h2] at h
    exact Nat.pow_right_injective le_rfl (by simpa using h)
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- `pfPoly K n` is weighted homogeneous for `wtE`, of weighted degree `∑_v 2^v`: every matching
monomial covers each vertex exactly once. -/
theorem pfPoly_isWeightedHomogeneous (K : Type*) [CommRing K] (n : ℕ) :
    IsWeightedHomogeneous (wtE (n := n)) (pfPoly K n) (∑ v : Fin n, 2 ^ (v : ℕ)) := by
  unfold pfPoly pfaff
  refine IsWeightedHomogeneous.sum _ _ _ fun M hM => ?_
  rw [mem_pms] at hM
  have hdeg : (∑ v : Fin n, 2 ^ (v : ℕ)) = 0 + ∑ e ∈ M, (2 ^ (e.1 : ℕ) + 2 ^ (e.2 : ℕ)) := by
    rw [zero_add, ← hM.verts_eq, verts, sum_biUnion (pairs_disjoint hM)]
    exact sum_congr rfl fun e he => sum_pair (hM.lt he).ne
  rw [hdeg]
  refine IsWeightedHomogeneous.mul ?_ ?_
  · have := (isWeightedHomogeneous_one (R := K) (wtE (n := n))).neg.pow (crossings M)
    simpa using this
  · refine IsWeightedHomogeneous.prod _ _ _ fun e he => ?_
    have hlt := hM.lt he
    simp only [altMat, hlt, dite_true]
    exact isWeightedHomogeneous_X K wtE _

/-- Weighted homogeneity in the form used by `cutLE_lead`. -/
theorem pfPoly_homog (K : Type*) [Field K] (n : ℕ) :
    ∃ d, ∀ μ ∈ (pfPoly K n).support, ∑ x, μ x * wtE x = d :=
  ⟨_, fun μ hμ => by
    have := pfPoly_isWeightedHomogeneous K n (mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [smul_eq_mul] using this⟩

/-! ### Edges given by their endpoints -/

/-- The edge with endpoints `a ≠ b`. -/
def edg (a b : Fin n) (h : a ≠ b) : Edge n := ⟨sp a b, sp_lt h⟩

lemma edg_of_lt {a b : Fin n} (h : a < b) {h' : a ≠ b} : edg a b h' = ⟨(a, b), h⟩ := by
  simp [edg, sp, h]

lemma edg_of_gt {a b : Fin n} (h : b < a) {h' : a ≠ b} : edg a b h' = ⟨(b, a), h⟩ := by
  simp [edg, sp, not_lt.mpr h.le]

lemma edg_comm {a b : Fin n} (h : a ≠ b) : edg a b h = edg b a h.symm := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [edg_of_lt h1, edg_of_gt h1]
  · rw [edg_of_gt h1, edg_of_lt h1]

lemma edg_self (e : Edge n) : edg e.1.1 e.1.2 e.2.ne = e := by
  rw [edg_of_lt e.2]

lemma edg_eq_iff {a b c d : Fin n} {h : a ≠ b} {h' : c ≠ d} :
    edg a b h = edg c d h' ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Subtype.ext_iff]
  have h1 := Fin.val_ne_of_ne h
  have h2 := Fin.val_ne_of_ne h'
  simp only [edg, sp]
  split_ifs with p q q <;> simp only [Prod.ext_iff, Fin.ext_iff, Fin.lt_def] at * <;> omega

lemma wtE_edg {a b : Fin n} (h : a ≠ b) : wtE (edg a b h) = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [edg_of_lt h1]; rfl
  · rw [edg_of_gt h1, wtE, add_comm]

lemma wtE_edg_lt {i j k : Fin n} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    wtE (edg i k hik) < wtE (edg j k hjk) := by
  rw [wtE_edg, wtE_edg]
  have : 2 ^ (i : ℕ) < 2 ^ (j : ℕ) := Nat.pow_lt_pow_right (by norm_num) hij
  omega

/-- A "low" edge `ik` is never a "high" edge `jk'` (for `k ≠ j`). -/
lemma edg_ne_edg {i j k k' : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk' : j ≠ k') (hjk : j ≠ k) :
    edg i k hik ≠ edg j k' hjk' := by
  rw [Ne, edg_eq_iff]
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact hij h
  · exact hjk h.symm

lemma altMat_eq_edg {R : Type*} [CommRing R] (x : Edge n → R) {a b : Fin n} (h : a ≠ b) :
    altMat x a b = (if a < b then 1 else -1) * x (edg a b h) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [edg_of_lt h1]; simp [altMat, h1]
  · rw [edg_of_gt h1]; simp [altMat, h1, not_lt.mpr h1.le]

lemma altMat_self {R : Type*} [CommRing R] (x : Edge n → R) (a : Fin n) : altMat x a a = 0 := by
  simp [altMat]

/-! ### The transvection congruence on edge coordinates -/

variable {K : Type*} [Field K]

/-- The functional `x ↦ (altMat x) a b` as a vector of coefficients. -/
noncomputable def ev (a b : Fin n) : Edge n → K := fun y => altMat (Pi.single y (1 : K)) a b

lemma sum_ev {B : Type*} [CommRing B] [Algebra K B] (x : Edge n → B) (a b : Fin n) :
    ∑ y, algebraMap K B (ev a b y) * x y = altMat x a b := by
  unfold ev altMat
  by_cases h : a < b
  · simp [h, Pi.single_apply]
  · by_cases h' : b < a
    · simp [h, h', Pi.single_apply]
    · simp [h, h']

/-- The congruence `X ↦ T X Tᵀ` with `T = 1 + E_{ij}` (`T e_j = e_j + e_i`; row and column `j` are
added to row and column `i`) as a matrix on the edge coordinates: the new coordinate at
`e = (a, b)` is `x_{ab} + [a = i] (altMat x) j b + [b = i] (altMat x) a j`. -/
noncomputable def Tm (i j : Fin n) : Matrix (Edge n) (Edge n) K := fun e y =>
  ev e.1.1 e.1.2 y + (if e.1.1 = i then ev j e.1.2 y else 0) +
    (if e.1.2 = i then ev e.1.1 j y else 0)

lemma sum_Tm {B : Type*} [CommRing B] [Algebra K B] (i j : Fin n) (x : Edge n → B) (e : Edge n) :
    ∑ y, algebraMap K B (Tm i j e y) * x y = altMat x e.1.1 e.1.2 +
      (if e.1.1 = i then altMat x j e.1.2 else 0) + (if e.1.2 = i then altMat x e.1.1 j else 0) := by
  unfold Tm
  split_ifs <;> simp [add_mul, sum_add_distrib, sum_ev]

/-- The action of `Tm` on vectors. -/
lemma mulVec_Tm (i j : Fin n) (v : Edge n → K) (e : Edge n) :
    (Tm i j *ᵥ v) e = v e + (if e.1.1 = i then altMat v j e.1.2 else 0) +
      (if e.1.2 = i then altMat v e.1.1 j else 0) := by
  have := sum_Tm (K := K) (B := K) i j v e
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [Matrix.mulVec, dotProduct, this]
  simp [altMat, e.2]

/-- **Eq. (pfcong) for the transvection**: `Pf(T X Tᵀ) = Pf(X)`. -/
theorem pfPoly_Tm {i j : Fin n} (hij : i ≠ j) :
    aeval (fun x => ∑ y, C (Tm i j x y) * X y) (pfPoly K n) = C 1 * pfPoly K n := by
  rw [map_one, one_mul, aeval_pfPoly]
  have hA := isAlt_altMat (fun e : Edge n => (X e : MvPolynomial (Edge n) K))
  conv_rhs => rw [pfPoly, ← pfaff_transvection hA (i := j) (j := i) hij.symm 1
    (S := univ) (fun _ => mem_univ _)]
  refine pfaff_congr fun a _ b _ hab => ?_
  rw [transvection_apply_of_isAlt hA]
  have := sum_Tm (K := K) (B := MvPolynomial (Edge n) K) i j (fun e => X e) ⟨(a, b), hab⟩
  simp only [MvPolynomial.algebraMap_eq] at this
  rw [show altMat (fun x => ∑ y, C (Tm i j x y) * X y) a b =
    ∑ y, C (Tm i j ⟨(a, b), hab⟩ y) * X y by simp [altMat, hab], this]
  simp

/-- The sign with which `x_{jk}` enters the new `ik`-coordinate. -/
def sgn (i j k : Fin n) : K := if i < k then (if j < k then 1 else -1) else 1

lemma sgn_ne_zero (i j k : Fin n) : (sgn i j k : K) ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

/-- The new coordinate at a low edge `ik` (`k ∉ {i, j}`): it picks up `± x_{jk}`. -/
lemma mulVec_Tm_low {i j k : Fin n} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) (v : Edge n → K) :
    (Tm i j *ᵥ v) (edg i k hik) = v (edg i k hik) + sgn i j k * v (edg j k hjk) := by
  rw [mulVec_Tm]
  rcases lt_or_gt_of_ne hik with h | h
  · rw [edg_of_lt h]
    have hki : k ≠ i := h.ne'
    simp only [hki, ite_true, ite_false, add_zero, altMat_eq_edg v hjk, sgn, h]
  · rw [edg_of_gt h]
    have hki : k ≠ i := h.ne
    have hkj : k < j := h.trans hij
    simp only [hki, ite_true, ite_false, altMat_eq_edg v hjk.symm, sgn,
      not_lt.mpr h.le, hkj, edg_comm hjk.symm]
    ring

/-- Coordinates other than the low edges `ik` (`k ∉ {i, j}`) are unchanged. -/
lemma mulVec_Tm_of_not_low {i j : Fin n} (hij : i < j) {e : Edge n}
    (he : ∀ k (hik : i ≠ k), j ≠ k → e ≠ edg i k hik) (v : Edge n → K) :
    (Tm i j *ᵥ v) e = v e := by
  rw [mulVec_Tm]
  by_cases h1 : e.1.1 = i
  · have h3 : e.1.2 ≠ i := fun h => e.2.ne (h1.trans h.symm)
    have h2 : e.1.2 = j := by
      by_contra h2
      exact he e.1.2 (h1 ▸ e.2.ne) (Ne.symm h2)
        ((edg_self e).symm.trans (edg_eq_iff.mpr (Or.inl ⟨h1, rfl⟩)))
    simp [h1, h2, hij.ne', altMat_self]
  · by_cases h3 : e.1.2 = i
    · exfalso
      have hlt : e.1.1 < j := lt_trans (h3 ▸ e.2) hij
      exact he e.1.1 (h3 ▸ e.2.ne') hlt.ne'
        ((edg_self e).symm.trans (edg_eq_iff.mpr (Or.inr ⟨rfl, h3⟩)))
    · simp [h1, h3]

/-- The image of a unit vector that is not a high edge `jk` (`k ≠ i`) is itself. -/
lemma Tm_single_of_not_high {i j : Fin n} (hij : i < j) {g : Edge n}
    (hg : ∀ k (hjk : j ≠ k), i ≠ k → g ≠ edg j k hjk) :
    Tm i j *ᵥ (Pi.single g (1 : K)) = Pi.single g 1 := by
  funext y
  by_cases hy : ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), y = edg i k hik
  · obtain ⟨k, hik, hjk, rfl⟩ := hy
    rw [mulVec_Tm_low hij hik hjk]
    simp [Pi.single_apply, (hg k hjk hik).symm]
  · push Not at hy
    exact mulVec_Tm_of_not_low hij (fun k hik hjk => hy k hik hjk) _

/-- The image of the unit vector of a high edge `jk`: `e_{jk} + sgn • e_{ik}`. -/
lemma Tm_single_high {i j k : Fin n} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    Tm i j *ᵥ (Pi.single (edg j k hjk) (1 : K)) =
      Pi.single (edg j k hjk) (1 : K) + (sgn i j k : K) • Pi.single (edg i k hik) (1 : K) := by
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hy : ∃ k', ∃ (hik' : i ≠ k') (hjk' : j ≠ k'), y = edg i k' hik'
  · obtain ⟨k', hik', hjk', rfl⟩ := hy
    rw [mulVec_Tm_low hij hik' hjk']
    have e0 := edg_ne_edg hij.ne hik' hjk hjk'
    by_cases hk : k' = k
    · subst hk; simp [e0]
    · have e1 : edg j k' hjk' ≠ edg j k hjk := by
        rw [Ne, edg_eq_iff]; rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hk h, hjk h]
      have e2 : edg i k' hik' ≠ edg i k hik := by
        rw [Ne, edg_eq_iff]; rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hk h, hik h]
      simp [e0, e1, e2]
  · push Not at hy
    rw [mulVec_Tm_of_not_low hij (fun k' hik' hjk' => hy k' hik' hjk')]
    simp [Pi.single_apply, hy k hik hjk]

/-- `Tm i j` is invertible. -/
theorem isUnit_Tm {i j : Fin n} (hij : i < j) : IsUnit (Tm i j : Matrix (Edge n) (Edge n) K) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ v : Edge n → K, Tm i j *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hnl : ∀ e : Edge n, (∀ k (hik : i ≠ k), j ≠ k → e ≠ edg i k hik) → v e = 0 :=
      fun e he => by rw [← mulVec_Tm_of_not_low hij he v, hv]; rfl
    funext e
    by_cases he : ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), e = edg i k hik
    · obtain ⟨k, hik, hjk, rfl⟩ := he
      have h1 := congrFun hv (edg i k hik)
      rw [mulVec_Tm_low hij hik hjk,
        hnl (edg j k hjk) (fun k' hik' hjk' => (edg_ne_edg hij.ne hik' hjk hjk').symm)] at h1
      simpa using h1
    · push Not at he
      exact hnl e (fun k hik hjk => he k hik hjk)
  intro v w hvw
  have := key (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.mp this

/-! ### The shift move -/

open Classical in
/-- The shift move `jk ↦ ik` (`i < j`): a high edge `jk` (`k ≠ i`) stays only if `ik` is present
as well, a low edge `ik` (`k ≠ j`) is present if `ik` or `jk` is, other edges (including `ij`)
are unchanged.  So each lone `jk` is replaced by `ik`. -/
noncomputable def shiftMove (i j : Fin n) (G : Finset (Edge n)) : Finset (Edge n) :=
  univ.filter fun e =>
    (e ∈ G ∧ ∀ k (hjk : j ≠ k) (hik : i ≠ k), e = edg j k hjk → edg i k hik ∈ G) ∨
    ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), e = edg i k hik ∧ edg j k hjk ∈ G

lemma mem_shiftMove {i j : Fin n} {G : Finset (Edge n)} {e : Edge n} :
    e ∈ shiftMove i j G ↔
      (e ∈ G ∧ ∀ k (hjk : j ≠ k) (hik : i ≠ k), e = edg j k hjk → edg i k hik ∈ G) ∨
      ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), e = edg i k hik ∧ edg j k hjk ∈ G := by
  unfold shiftMove
  rw [mem_filter]
  simp only [mem_univ, true_and]

/-- **The shift move as a degeneration**: for `i < j`, the leading coordinates (for `wtE`) of the
congruence image `T · coordSpace G`, `T e_j = e_j + e_i`, form the shift move of `G`. -/
theorem lead_shift {i j : Fin n} (hij : i < j) (G : Finset (Edge n)) :
    lead wtE ((coordSpace G).map (Matrix.toLin' (Tm i j : Matrix (Edge n) (Edge n) K))) =
      shiftMove i j G := by
  ext e
  rw [mem_shiftMove]
  constructor
  · intro he
    obtain ⟨u, hu, hu1, hlt⟩ := mem_lead.mp he
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    rw [Matrix.toLin'_apply] at hu1 hlt
    have hvG : ∀ y, v y ≠ 0 → y ∈ G := fun y hy => by
      by_contra h; exact hy (mem_coordSpace.mp hv y h)
    by_cases hlow : ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), e = edg i k hik
    · obtain ⟨k, hik, hjk, rfl⟩ := hlow
      rw [mulVec_Tm_low hij hik hjk] at hu1
      by_cases hv0 : v (edg i k hik) = 0
      · right
        refine ⟨k, hik, hjk, rfl, hvG _ fun h => ?_⟩
        rw [hv0, h] at hu1; simp at hu1
      · left
        exact ⟨hvG _ hv0, fun k' hjk' hik' heq => absurd heq (edg_ne_edg hij.ne hik hjk' hjk)⟩
    · push Not at hlow
      have hnl : ∀ k (hik : i ≠ k), j ≠ k → e ≠ edg i k hik := fun k hik hjk => hlow k hik hjk
      rw [mulVec_Tm_of_not_low hij hnl] at hu1
      left
      refine ⟨hvG _ (by rw [hu1]; exact one_ne_zero), ?_⟩
      rintro k hjk hik rfl
      by_contra hG
      have h0 : v (edg i k hik) = 0 := mem_coordSpace.mp hv _ hG
      have h2 := mulVec_Tm_low (K := K) hij hik hjk v
      rw [h0, hu1, zero_add, mul_one] at h2
      have h3 := hlt (edg i k hik) (by rw [h2]; exact sgn_ne_zero i j k)
        (edg_ne_edg hij.ne hik hjk hjk)
      exact absurd h3 (not_lt.mpr (wtE_edg_lt hij hik hjk).le)
  · rw [mem_lead_iff_min wtE_injective]
    rintro (⟨heG, hhigh⟩ | ⟨k, hik, hjk, rfl, hG⟩)
    · by_cases hh : ∃ k, ∃ (hjk : j ≠ k) (hik : i ≠ k), e = edg j k hjk
      · obtain ⟨k, hjk, hik, rfl⟩ := hh
        have hiG := hhigh k hjk hik rfl
        refine ⟨Pi.single (edg j k hjk) 1, ?_, by simp, fun y hy => ?_⟩
        · refine Submodule.mem_map.mpr ⟨Pi.single (edg j k hjk) 1 -
            sgn i j k • Pi.single (edg i k hik) 1, sub_mem (single_mem_coordSpace heG)
            (Submodule.smul_mem _ _ (single_mem_coordSpace hiG)), ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Tm_single_high hij hik hjk,
            Tm_single_of_not_high hij (fun k' hjk' _ => edg_ne_edg hij.ne hik hjk' hjk)]
          abel
        · have : y = edg j k hjk := by
            by_contra h; exact hy (Pi.single_eq_of_ne h _)
          rw [this]
      · push Not at hh
        refine ⟨Pi.single e 1, Submodule.mem_map.mpr ⟨Pi.single e 1, single_mem_coordSpace heG, ?_⟩,
          by simp, fun y hy => ?_⟩
        · rw [Matrix.toLin'_apply, Tm_single_of_not_high hij (fun k hjk hik => hh k hjk hik)]
        · have : y = e := by
            by_contra h; exact hy (Pi.single_eq_of_ne h _)
          rw [this]
    · refine ⟨Pi.single (edg j k hjk) 1 + sgn i j k • Pi.single (edg i k hik) 1,
        Submodule.mem_map.mpr ⟨Pi.single (edg j k hjk) 1, single_mem_coordSpace hG,
          by rw [Matrix.toLin'_apply, Tm_single_high hij hik hjk]⟩, ?_, fun y hy => ?_⟩
      · simp [Pi.single_eq_of_ne (edg_ne_edg hij.ne hik hjk hjk), sgn_ne_zero]
      · by_cases h1 : y = edg i k hik
        · rw [h1]
        · by_cases h2 : y = edg j k hjk
          · rw [h2]; exact (wtE_edg_lt hij hik hjk).le
          · exfalso; apply hy; simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-- The shift move preserves the number of edges. -/
theorem card_shiftMove {i j : Fin n} (hij : i < j) (G : Finset (Edge n)) :
    (shiftMove i j G).card = G.card := by
  have hinj : Function.Injective (Matrix.toLin' (Tm i j : Matrix (Edge n) (Edge n) ℚ)) := by
    intro v w h
    simp only [Matrix.toLin'_apply] at h
    exact Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_Tm hij) h
  rw [← lead_shift (K := ℚ) hij G, finrank_lead wtE_injective,
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_coordSpace]

/-- The shift move is monotone. -/
theorem shiftMove_mono {i j : Fin n} (hij : i < j) {G G' : Finset (Edge n)} (h : G ⊆ G') :
    shiftMove i j G ⊆ shiftMove i j G' := by
  rw [← lead_shift (K := ℚ) hij, ← lead_shift (K := ℚ) hij]
  exact lead_mono (Submodule.map_mono (coordSpace_mono h))

/-- The total weight of a graph. -/
def wsum (G : Finset (Edge n)) : ℕ := ∑ e ∈ G, wtE e

/-- Raising the endpoint `i` of an edge to `j` (used only on low edges `ik`). -/
def raise (i j : Fin n) (e : Edge n) : Edge n :=
  if h : (if e.1.1 = i then j else e.1.1) ≠ (if e.1.2 = i then j else e.1.2) then edg _ _ h else e

lemma raise_edg {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k) :
    raise i j (edg i k hik) = edg j k hjk := by
  rcases lt_or_gt_of_ne hik with h | h
  · rw [edg_of_lt h]
    simp [raise, hik.symm, hjk]
  · rw [edg_of_gt h]
    have : raise i j ⟨(k, i), h⟩ = edg k j hjk.symm := by simp [raise, hik.symm, hjk.symm]
    rw [this, edg_comm]

lemma mem_sdiff_shift {i j : Fin n} {G : Finset (Edge n)} {e : Edge n}
    (he : e ∈ shiftMove i j G \ G) :
    ∃ k, ∃ (hik : i ≠ k) (hjk : j ≠ k), e = edg i k hik ∧ edg j k hjk ∈ G := by
  rw [mem_sdiff, mem_shiftMove] at he
  rcases he with ⟨(⟨h, -⟩ | h), hn⟩
  · exact absurd h hn
  · exact h

lemma wtE_lt_raise {i j : Fin n} (hij : i < j) {G : Finset (Edge n)} {e : Edge n}
    (he : e ∈ shiftMove i j G \ G) : wtE e < wtE (raise i j e) := by
  obtain ⟨k, hik, hjk, rfl, -⟩ := mem_sdiff_shift he
  rw [raise_edg hik hjk]
  exact wtE_edg_lt hij hik hjk

lemma sum_raise_le {i j : Fin n} (hij : i < j) (G : Finset (Edge n)) :
    ∑ e ∈ shiftMove i j G \ G, wtE (raise i j e) ≤ ∑ e ∈ G \ shiftMove i j G, wtE e := by
  rw [← sum_image (f := wtE) (s := shiftMove i j G \ G) (g := raise i j)]
  · apply sum_le_sum_of_subset
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hik, hjk, rfl, hG⟩ := mem_sdiff_shift he
    rw [raise_edg hik hjk, mem_sdiff, mem_shiftMove]
    refine ⟨hG, ?_⟩
    rintro (⟨-, hh⟩ | ⟨k', hik', hjk', heq, -⟩)
    · exact (mem_sdiff.mp he).2 (hh k hjk hik rfl)
    · exact edg_ne_edg hij.ne hik' hjk hjk' heq.symm
  · intro e he e' he' heq
    obtain ⟨k, hik, hjk, rfl, -⟩ := mem_sdiff_shift he
    obtain ⟨k', hik', hjk', rfl, -⟩ := mem_sdiff_shift he'
    rw [raise_edg hik hjk, raise_edg hik' hjk', edg_eq_iff] at heq
    rw [edg_eq_iff]
    rcases heq with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact absurd h hjk'

/-- The shift move does not increase the total weight. -/
theorem wsum_shiftMove_le {i j : Fin n} (hij : i < j) (G : Finset (Edge n)) :
    wsum (shiftMove i j G) ≤ wsum G := by
  have h1 := sum_inter_add_sum_sdiff (shiftMove i j G) G wtE
  have h2 := sum_inter_add_sum_sdiff G (shiftMove i j G) wtE
  have h3 : ∑ e ∈ shiftMove i j G \ G, wtE e ≤ ∑ e ∈ shiftMove i j G \ G, wtE (raise i j e) :=
    sum_le_sum fun e he => (wtE_lt_raise hij he).le
  have h4 := sum_raise_le hij G
  rw [inter_comm] at h2
  unfold wsum; omega

/-- The shift move strictly decreases the total weight if some `jk ∈ G` has `ik ∉ G`. -/
theorem wsum_shiftMove_lt {i j k : Fin n} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k)
    {G : Finset (Edge n)} (hj : edg j k hjk ∈ G) (hi : edg i k hik ∉ G) :
    wsum (shiftMove i j G) < wsum G := by
  have h1 := sum_inter_add_sum_sdiff (shiftMove i j G) G wtE
  have h2 := sum_inter_add_sum_sdiff G (shiftMove i j G) wtE
  have h3 : ∑ e ∈ shiftMove i j G \ G, wtE e < ∑ e ∈ shiftMove i j G \ G, wtE (raise i j e) :=
    sum_lt_sum_of_nonempty ⟨edg i k hik,
      mem_sdiff.mpr ⟨mem_shiftMove.mpr (Or.inr ⟨k, hik, hjk, rfl, hj⟩), hi⟩⟩
      fun e he => wtE_lt_raise hij he
  have h4 := sum_raise_le hij G
  rw [inter_comm] at h2
  unfold wsum; omega

/-! ### Shifted graphs -/

/-- A shifted graph: replacing an endpoint of an edge by a smaller vertex keeps the edge. -/
def IsShiftedE (G : Finset (Edge n)) : Prop :=
  ∀ e ∈ G, ∀ (a b : Fin n) (hab : a < b), a ≤ e.1.1 → b ≤ e.1.2 → (⟨(a, b), hab⟩ : Edge n) ∈ G

/-- A graph closed under all moves `jk ↦ ik` (`i < j`, `k ∉ {i, j}`) is shifted. -/
theorem isShiftedE_of_closed {G : Finset (Edge n)}
    (h : ∀ i j : Fin n, i < j → ∀ k (hjk : j ≠ k) (hik : i ≠ k), edg j k hjk ∈ G →
      edg i k hik ∈ G) : IsShiftedE G := by
  rintro ⟨⟨p, q⟩, hpq⟩ he a b hab hap hbq
  simp only at hap hbq hpq
  have haq : a < q := lt_of_le_of_lt hap hpq
  have h1 : (⟨(a, q), haq⟩ : Edge n) ∈ G := by
    rcases hap.lt_or_eq with hap | rfl
    · have := h a p hap q hpq.ne haq.ne (by rw [edg_of_lt hpq]; exact he)
      rwa [edg_of_lt haq] at this
    · exact he
  rcases hbq.lt_or_eq with hbq | rfl
  · have := h b q hbq a haq.ne' hab.ne' (by rw [edg_of_gt haq]; exact h1)
    rwa [edg_of_gt hab] at this
  · exact h1

/-! ### Lemma `le:pfshift` -/

/-- **Lemma `le:pfshift`, nested form.**  Let `U_a`, `V_a` (`a ∈ J`) be a nested system
(`U` increasing, `V` decreasing) with `R_{Pf}(U_a, V_a) ≤ w` for all `a ∈ J`.  Then there is a
nested system of coordinate spaces of the same dimensions, all of whose graphs are shifted, with
the same bound `w`.  Proof as in the paper: one common torus degeneration gives a feasible
coordinate system; one of minimal total weight is shifted, since otherwise a common transvection
congruence followed by the degeneration (the shift move) gives a feasible system of smaller total
weight. -/
theorem pfshift_nested [Infinite K] {J : Finset ℕ} {U V : ℕ → Submodule K (Edge n → K)} {w : ℕ}
    (hU : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → U a ≤ U b) (hV : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → V b ≤ V a)
    (h : ∀ a ∈ J, CutLE (pfPoly K n) (U a) (V a) w) :
    ∃ G H : ℕ → Finset (Edge n), ∀ a ∈ J,
      (G a).card = finrank K (U a) ∧ (H a).card = finrank K (V a) ∧
      IsShiftedE (G a) ∧ IsShiftedE (H a) ∧
      CutLE (pfPoly K n) (coordSpace (G a)) (coordSpace (H a)) w ∧
      ∀ b ∈ J, a ≤ b → G a ⊆ G b ∧ H b ⊆ H a := by
  classical
  let Feas : (ℕ → Finset (Edge n)) → (ℕ → Finset (Edge n)) → Prop := fun G H => ∀ a ∈ J,
    (G a).card = finrank K (U a) ∧ (H a).card = finrank K (V a) ∧
    CutLE (pfPoly K n) (coordSpace (G a)) (coordSpace (H a)) w ∧
    ∀ b ∈ J, a ≤ b → G a ⊆ G b ∧ H b ⊆ H a
  let Wt : (ℕ → Finset (Edge n)) → (ℕ → Finset (Edge n)) → ℕ := fun G H =>
    ∑ a ∈ J, (wsum (G a) + wsum (H a))
  have hex : ∃ m, ∃ G H, Feas G H ∧ Wt G H = m :=
    ⟨_, fun a => lead wtE (U a), fun a => lead wtE (V a), fun a ha =>
      ⟨finrank_lead wtE_injective _, finrank_lead wtE_injective _,
        cutLE_lead (pfPoly_homog K n) (h a ha),
        fun b hb hab => ⟨lead_mono (hU a ha b hb hab), lead_mono (hV a ha b hb hab)⟩⟩, rfl⟩
  obtain ⟨G, H, hF, hW⟩ := Nat.find_spec hex
  have hmin : ∀ G' H', Feas G' H' → ¬ Wt G' H' < Wt G H := fun G' H' hF' hlt =>
    Nat.find_min hex (hW ▸ hlt) ⟨G', H', hF', rfl⟩
  have step : ∀ i j : Fin n, i < j →
      Feas (fun a => shiftMove i j (G a)) (fun a => shiftMove i j (H a)) := by
    intro i j hij a ha
    obtain ⟨h1, h2, h3, h4⟩ := hF a ha
    refine ⟨(card_shiftMove hij _).trans h1, (card_shiftMove hij _).trans h2, ?_,
      fun b hb hab => ⟨shiftMove_mono hij (h4 b hb hab).1, shiftMove_mono hij (h4 b hb hab).2⟩⟩
    have := cutLE_lead_map (wt := wtE) (pfPoly_homog K n) (Tm i j) (isUnit_Tm hij) 1
      (pfPoly_Tm hij.ne) h3
    rwa [lead_shift hij, lead_shift hij] at this
  have hle : ∀ i j : Fin n, i < j → ∀ a,
      wsum (shiftMove i j (G a)) + wsum (shiftMove i j (H a)) ≤ wsum (G a) + wsum (H a) :=
    fun i j hij a => add_le_add (wsum_shiftMove_le hij _) (wsum_shiftMove_le hij _)
  refine ⟨G, H, fun a ha => ⟨(hF a ha).1, (hF a ha).2.1, ?_, ?_, (hF a ha).2.2.1,
    (hF a ha).2.2.2⟩⟩
  · refine isShiftedE_of_closed fun i j hij k hjk hik hjG => ?_
    by_contra hiG
    refine hmin _ _ (step i j hij) (sum_lt_sum (fun b _ => hle i j hij b) ⟨a, ha, ?_⟩)
    exact add_lt_add_of_lt_of_le (wsum_shiftMove_lt hij hik hjk hjG hiG)
      (wsum_shiftMove_le hij _)
  · refine isShiftedE_of_closed fun i j hij k hjk hik hjH => ?_
    by_contra hiH
    refine hmin _ _ (step i j hij) (sum_lt_sum (fun b _ => hle i j hij b) ⟨a, ha, ?_⟩)
    exact add_lt_add_of_le_of_lt (wsum_shiftMove_le hij _)
      (wsum_shiftMove_lt hij hik hjk hjH hiH)

/-- **Lemma `le:pfshift`, single pair.**  If `R_{Pf}(U, V) ≤ w`, there are shifted graphs `G`,
`H` with `|G| = dim U`, `|H| = dim V` and `R_{Pf}(K^G, K^H) ≤ w`. -/
theorem pfshift [Infinite K] {U V : Submodule K (Edge n → K)} {w : ℕ}
    (h : CutLE (pfPoly K n) U V w) :
    ∃ G H : Finset (Edge n), G.card = finrank K U ∧ H.card = finrank K V ∧
      IsShiftedE G ∧ IsShiftedE H ∧ CutLE (pfPoly K n) (coordSpace G) (coordSpace H) w := by
  obtain ⟨G, H, hGH⟩ := pfshift_nested (J := {0}) (U := fun _ => U) (V := fun _ => V)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => h)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hGH 0 (mem_singleton_self 0)
  exact ⟨G 0, H 0, h1, h2, h3, h4, h5⟩

end DetOrbit
