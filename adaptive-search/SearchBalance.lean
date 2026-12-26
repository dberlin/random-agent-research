module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Balancing continuous scores on an integral hypersimplex. The fixed point theorem
is an explicit hypothesis; the Euclidean projection and all later steps are proved here. -/

open scoped RealInnerProductSpace
open Finset

namespace AdaptiveSearch.SearchBalance

variable {n K : ℕ}

/-- The finite-dimensional Brouwer principle, in the dimension used below. -/
def Brouwer (n : ℕ) : Prop :=
  ∀ (C : Set (Fin n → ℝ)), C.Nonempty → IsCompact C → Convex ℝ C →
    ∀ g : C → C, Continuous g → ∃ p, g p = p

/-- Means for a product of `n` bits whose expected weight is `K`. -/
def hypersimplex (n K : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1 ∩ {p | ∑ i, p i = (K : ℝ)}

theorem hypersimplex_nonempty (hK : K < n) : (hypersimplex n K).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le K).trans_lt hK
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast hK.le
  refine ⟨fun _ => (K : ℝ) / n, ⟨fun _ => div_nonneg (Nat.cast_nonneg _) hn.le,
    fun _ => (div_le_one hn).2 hKn⟩, ?_⟩
  simp [mul_div_cancel₀ _ hn.ne']

theorem hypersimplex_compact : IsCompact (hypersimplex n K) := by
  have hs : Continuous (fun p : Fin n → ℝ => ∑ i, p i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact isCompact_Icc.inter_right (isClosed_eq hs continuous_const)

theorem hypersimplex_convex : Convex ℝ (hypersimplex n K) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_Icc (𝕜 := ℝ) _ _ hp.1 hq.1 ha hb hab, ?_⟩
  change ∑ i, (a * p i + b * q i) = (K : ℝ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2, ← add_mul, hab, one_mul]

/-- The projection variational inequalities at two inputs imply nonexpansiveness. -/
theorem exists_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hne : C.Nonempty) (hc : IsComplete C) (hv : Convex ℝ C) :
    ∃ P : E → E, LipschitzWith 1 P ∧ (∀ x, P x ∈ C) ∧
      ∀ x w, w ∈ C → ⟪x - P x, w - P x⟫ ≤ 0 := by
  choose P hP hmin using exists_norm_eq_iInf_of_complete_convex hne hc hv
  have hvi : ∀ x w, w ∈ C → ⟪x - P x, w - P x⟫ ≤ 0 :=
    fun x => (norm_eq_iInf_iff_real_inner_le_zero hv (hP x)).mp (hmin x)
  refine ⟨P, LipschitzWith.of_dist_le_mul ?_, hP, hvi⟩
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases he : P x = P y
  · simp [he]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  calc
    _ = ⟪P x - P y, P x - P y⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ ≤ ⟪x - y, P x - P y⟫ := by
      have hx := hvi x (P y) (hP y)
      have hy := hvi y (P x) (hP x)
      rw [← neg_sub (P x) (P y), inner_neg_right] at hx
      simp only [inner_sub_left] at hx hy ⊢
      linarith
    _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- Project `p - F p` onto `C` in Euclidean distance and take a fixed point.
The input and output use ordinary coordinate functions, not the Euclidean norm type. -/
theorem variational_point (hfp : Brouwer n) {C : Set (Fin n → ℝ)}
    (hne : C.Nonempty) (hc : IsCompact C) (hv : Convex ℝ C)
    (F : C → Fin n → ℝ) (hF : ∀ i, Continuous (fun p => F p i)) :
    ∃ p : C, ∀ q ∈ C, 0 ≤ ∑ i, F p i * (q i - p.val i) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let D := e ⁻¹' C
  have hd : D.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨e.symm p, by change e (e.symm p) ∈ C; rwa [e.apply_symm_apply]⟩
  have hdc : IsCompact D := e.toHomeomorph.isCompact_preimage.mpr hc
  have hdv : Convex ℝ D := hv.linear_preimage e.toLinearMap
  obtain ⟨P, hLip, hP, hvi⟩ := exists_projection hd hdc.isComplete hdv
  let u : C → EuclideanSpace ℝ (Fin n) := fun p => e.symm (p.val - F p)
  have hu : Continuous u := e.symm.continuous.comp (continuous_subtype_val.sub (continuous_pi hF))
  let g : C → C := fun p => ⟨e (P (u p)), hP (u p)⟩
  have hg : Continuous g :=
    (e.continuous.comp (hLip.continuous.comp hu)).subtype_mk _
  obtain ⟨p, hp⟩ := hfp C hne hc hv g hg
  have hproj : P (u p) = e.symm p.val := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val hp
  refine ⟨p, fun q hq => ?_⟩
  have h := hvi (u p) (e.symm q) (by change e (e.symm q) ∈ C; rwa [e.apply_symm_apply])
  rw [hproj, show u p = e.symm p.val - e.symm (F p) from map_sub e.symm _ _,
    sub_right_comm, sub_self, zero_sub, inner_neg_left, neg_nonpos, PiLp.inner_apply] at h
  have coe_symm (x : Fin n → ℝ) : (e.symm x).ofLp = x := e.apply_symm_apply x
  simpa only [Real.inner_apply, PiLp.sub_apply, coe_symm] using h

/-- Transfer a strictly positive amount from `i` to any unsaturated `j`.
Only the recipient needs slack; in particular `p i = 1` is allowed. -/
theorem transfer {p : Fin n → ℝ} (hp : p ∈ hypersimplex n K) {c : Fin n → ℝ}
    (hvi : ∀ q ∈ hypersimplex n K, 0 ≤ ∑ k, c k * (q k - p k))
    {i j : Fin n} (hi : 0 < p i) (hj : p j < 1) : c i ≤ c j := by
  by_cases hij : i = j
  · exact hij ▸ le_rfl
  let t := min (p i) (1 - p j)
  have ht : 0 < t := lt_min hi (sub_pos.mpr hj)
  have hti : t ≤ p i := min_le_left _ _
  have htj : t ≤ 1 - p j := min_le_right _ _
  let q := fun k => p k + ((if k = j then t else 0) - (if k = i then t else 0))
  have hbox : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := by
    intro k
    have hlo : 0 ≤ p k := hp.1.1 k
    have hhi : p k ≤ 1 := hp.1.2 k
    by_cases hki : k = i
    · subst k
      simp [q, hij]
      constructor <;> linarith
    by_cases hkj : k = j
    · subst k
      simp [q, hki]
      constructor <;> linarith
    simp [q, hki, hkj, hlo, hhi]
  have hq : q ∈ hypersimplex n K := by
    refine ⟨⟨fun k => (hbox k).1, fun k => (hbox k).2⟩, ?_⟩
    change ∑ k, q k = (K : ℝ)
    simpa [q, sum_add_distrib, sum_sub_distrib] using (show ∑ k, p k = (K : ℝ) from hp.2)
  have h := hvi q hq
  simp [q, mul_sub, mul_ite, sum_sub_distrib] at h
  exact le_of_mul_le_mul_right h ht

/-- All strictly cheaper coordinates are full, and the donor is not one of them.
Their integral count is strictly below `K`, even when the donor itself is full. -/
theorem live_bound {p : Fin n → ℝ} (hp : p ∈ hypersimplex n K) {c : Fin n → ℝ}
    (hvi : ∀ q ∈ hypersimplex n K, 0 ≤ ∑ k, c k * (q k - p k))
    (hc : ∀ i, 0 ≤ c i) {B : ℝ} (hB : ∑ i, c i ≤ B)
    {i : Fin n} (hi : 0 < p i) : c i ≤ B / (↑(n - K + 1 : ℕ) : ℝ) := by
  let s := univ.filter fun j => c j < c i
  have hlt : (s.card : ℝ) < K := by
    calc
      _ = ∑ j, if c j < c i then (1 : ℝ) else 0 := by rw [sum_boole]
      _ < ∑ j, p j := by
        apply sum_lt_sum
        · intro j _
          split_ifs with h
          · exact le_of_not_gt fun hj => h.not_ge (transfer hp hvi hi hj)
          · exact hp.1.1 j
        · exact ⟨i, mem_univ _, by simpa using hi⟩
      _ = _ := hp.2
  have hcard : s.card < K := by exact_mod_cast hlt
  have hcount : n - K + 1 ≤ sᶜ.card := by
    have hpos : 0 < sᶜ.card := card_pos.mpr ⟨i, by simp [s]⟩
    rw [card_compl, Fintype.card_fin] at hpos ⊢
    omega
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ↑(n - K + 1 : ℕ))).mpr
  calc
    _ ≤ c i * (sᶜ.card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (hc i)
    _ = ∑ _j ∈ sᶜ, c i := by simp [mul_comm]
    _ ≤ ∑ j ∈ sᶜ, c j := by
      refine sum_le_sum fun j hj => le_of_not_gt fun h => ?_
      exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ ≤ ∑ j, c j := sum_le_univ_sum_of_nonneg hc
    _ ≤ B := hB

/-- The balanced product lemma, including all deterministic-one coordinates. -/
theorem balanced_product (hfp : Brouwer n) (_hK : 1 ≤ K) (hKn : K < n)
    (F : hypersimplex n K → Fin n → ℝ) (hF : ∀ i, Continuous (fun p => F p i))
    (h0 : ∀ p i, 0 ≤ F p i) {B : ℝ} (hB : ∀ p, ∑ i, F p i ≤ B) :
    ∃ p : hypersimplex n K, ∀ i, 0 < p.val i → F p i ≤ B / (↑(n - K + 1 : ℕ) : ℝ) := by
  obtain ⟨p, hp⟩ := variational_point hfp (hypersimplex_nonempty hKn)
    hypersimplex_compact hypersimplex_convex F hF
  exact ⟨p, fun _ hi => live_bound p.property hp (h0 p) (hB p) hi⟩

end AdaptiveSearch.SearchBalance
