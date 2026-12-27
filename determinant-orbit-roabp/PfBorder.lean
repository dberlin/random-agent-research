module

public import Mathlib
public import Border
public import PfLower
public import PfCount

@[expose] public section

/-!
# Theorem `th:pf` (C): the border width of the Pfaffian (no padding)

Over an algebraically closed field `K`, for even `n ≥ 2` and a degree cap `D`, let `W_w` be the
set of polynomials on the `N = |Edge n|` active coordinates of degree at most `D` lying in the
affine orbit of an ROABP over `K` on `Edge n` (in any order) of width at most `w` (`pfBorderW`).

* `pf_border_lower` (paper, paragraphs "Border" and "Top homogeneous component"): there is an
  absolute `c > 0` such that if `w < c φⁿ/√n`, then no polynomial `f` of degree at most `D`
  whose top homogeneous component is `Pf_n` lies in the Zariski closure of `W_w` in `𝓟_D`: some
  polynomial function `Φ` on `𝓟_D` vanishes on `W_w` but not at `f`.
* `pf_border_upper`: there is an absolute `C` such that for `D ≥ n/2` and `w ≥ C φⁿ/√n`,
  `Pf_n ∈ W_w` (the row-order program, `A = 1`, `b = 0`), hence `Pf_n` is in the closure.
* `pf_border_theta`: the two together.

## Proof of the lower bound

The incidence variety is a subset of `𝓟_D × Gr(q) × Gr(h) × Gr(N-q) × Gr(N-q) × Gr(N-h) × Gr(q)`
(`k = 6` Grassmannians, `J₃ = {q, h, N - q}`): the points `(f, U_q, U_h, U_{N-q}, V_q, V_h,
V_{N-q})` with `U_q ≤ U_h ≤ U_{N-q}`, `V_{N-q} ≤ V_h ≤ V_q` and `R_f(U_j, V_j) ≤ w` for
`j ∈ J₃` (`PfInc`).

* The inclusions are closed in every chart (`chartSpan_le_iff`, `chart_le`): if the matrix `Y_b`
  has the identity in the rows `e_b`, then `span Y_a ≤ span Y_b` iff `Y_a = Y_b · (Y_a)|_{e_b}`,
  a system of polynomial equations in the chart coordinates.
* The cut conditions are closed in every chart (`chart_cutLE` of `Border.lean`).
* By the main theorem of elimination theory (the hypothesis `GrassmannElimination K` of
  `Border.lean`, applied once to the whole product), the projection to `𝓟_D` is closed.
* Every `g ∈ W_w` is in the projection (`pfBorderW_incidence`): the cuts of the ROABP after the
  first `j` variables read, in the frame of the columns of `A⁻¹` (`cutLE_prefix` with `F = K`).
* `f` is not in the projection: by `pf_three_cuts_lower_top` (discharged with the counting bounds
  `mixedBound_holds`, `sparseBound_holds`, `denseBound_holds`), a nested system on `J₃` with all
  cut ranks `≤ w` forces `w ≥ c φⁿ/√n`.  Coincidences in `J₃` (e.g. `q = h` for small `n`) are
  handled by reading the system on `J₃` through the first matching index.

The only external ingredient is the hypothesis `GrassmannElimination K`.
-/

universe u

namespace DetOrbit

open MvPolynomial Module
open scoped Matrix

/-! ### Inclusions of chart spans are closed in charts -/

section ChartLe

variable {K : Type*} [Field K] {M ι : Type*}

/-- **Inclusion in a chart.**  If the rows `e i` of the matrix `Y b` form the identity matrix,
then the column span of `Y a` is contained in that of `Y b` iff `Y a = Y b · (Y a)|_{rows e}`,
i.e. `Y a x j = Σ_i Y b x i · Y a (e i) j` for all `x, j`. -/
theorem chartSpan_le_iff {k : ℕ} {h : Fin k → ℕ} (Y : (a : Fin k) → ι → Fin (h a) → K)
    (a b : Fin k) (e : Fin (h b) ↪ ι) (hY : ∀ i j, Y b (e i) j = if i = j then 1 else 0) :
    chartSpan Y a ≤ chartSpan Y b ↔ ∀ x j, Y a x j = ∑ i, Y b x i * Y a (e i) j := by
  constructor
  · intro hle x j
    have hmem : (fun x => Y a x j) ∈ chartSpan Y b := hle (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    have hti : ∀ i', t i' = Y a (e i') j := by
      intro i'
      have := congrFun ht (e i')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hY] at this
      simpa [mul_ite, Finset.sum_ite_eq] using this
    have := congrFun ht x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [hti, mul_comm]
  · intro hY'
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => Y a (e i) j, ?_⟩
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hY' x j]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The inclusion `U_a ≤ U_b` is closed in charts**: on the chart of `Gr(h b)` given by the
injection `e`, it is the common zero set of the polynomials
`Y a x j - Σ_i Y b x i · Y a (e i) j`. -/
theorem chart_le {k : ℕ} (h : Fin k → ℕ) (a b : Fin k) (e : Fin (h b) ↪ ι) :
    ∃ T : Set (MvPolynomial (M ⊕ Σ a : Fin k, ι × Fin (h a)) K),
      ∀ (c : M → K) (Y : (a : Fin k) → ι → Fin (h a) → K),
        (∀ i j, Y b (e i) j = if i = j then 1 else 0) →
        (chartSpan Y a ≤ chartSpan Y b ↔ ∀ q ∈ T, eval (chartPt c Y) q = 0) := by
  refine ⟨Set.range fun p : ι × Fin (h a) => X (Sum.inr ⟨a, p.1, p.2⟩) -
    ∑ i, X (Sum.inr ⟨b, p.1, i⟩) * X (Sum.inr ⟨a, e i, p.2⟩), fun c Y hY => ?_⟩
  rw [chartSpan_le_iff Y a b e hY]
  constructor
  · rintro hY' _ ⟨⟨x, j⟩, rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, chartPt, Sum.elim_inr]
    rw [sub_eq_zero]
    exact hY' x j
  · intro hT x j
    have := hT _ ⟨(x, j), rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, chartPt, Sum.elim_inr] at this
    exact sub_eq_zero.mp this

/-- Conjunctions of conditions closed in charts are closed in charts. -/
theorem chartClosed_and {S α β : Type*} {cond : β → Prop} {pt : α → β → S → K}
    {Q₁ Q₂ : α → β → Prop}
    (h₁ : ∃ T : Set (MvPolynomial S K), ∀ c Y, cond Y → (Q₁ c Y ↔ ∀ q ∈ T, eval (pt c Y) q = 0))
    (h₂ : ∃ T : Set (MvPolynomial S K), ∀ c Y, cond Y → (Q₂ c Y ↔ ∀ q ∈ T, eval (pt c Y) q = 0)) :
    ∃ T : Set (MvPolynomial S K), ∀ c Y, cond Y →
      (Q₁ c Y ∧ Q₂ c Y ↔ ∀ q ∈ T, eval (pt c Y) q = 0) := by
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, fun c Y hY => ?_⟩
  rw [hT₁ c Y hY, hT₂ c Y hY]
  constructor
  · rintro ⟨h1, h2⟩ q (hq | hq)
    exacts [h1 q hq, h2 q hq]
  · intro h
    exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩

end ChartLe

/-! ### The set `W_w` and its incidence with nested systems -/

section PfW

variable (K : Type*) [Field K]

/-- The set `W_w` of Theorem `th:pf` (C) without padding: polynomials on the `N = |Edge n|`
active coordinates of degree at most `D` in the affine orbit of an ROABP over `K` on `Edge n`
(in any order) of width at most `w`: `f(x) = H(Ax + b)` with `A` invertible. -/
def pfBorderW (n D w : ℕ) : Set (MvPolynomial (Edge n) K) :=
  {f | f.totalDegree ≤ D ∧ ∃ (w' : ℕ) (H : Roabp K (Edge n) (Fintype.card (Edge n)) w')
    (A : Matrix (Edge n) (Edge n) K) (b : Edge n → K),
    w' ≤ w ∧ IsUnit A ∧ f = aeval (fun s => ∑ t, C (A s t) * X t + C (b s)) H.eval}

/-- The six dimensions of the incidence: `(q, h, N - q)` for `U_q, U_h, U_{N-q}` and
`(N - q, N - h, q)` for `V_q, V_h, V_{N-q}`. -/
noncomputable def pfDims (n : ℕ) : Fin 6 → ℕ :=
  ![pfQ n, Fintype.card (Edge n) / 2, Fintype.card (Edge n) - pfQ n,
    Fintype.card (Edge n) - pfQ n, Fintype.card (Edge n) - Fintype.card (Edge n) / 2, pfQ n]

variable {K}

/-- The incidence condition on `(f, U)`, `U = (U_q, U_h, U_{N-q}, V_q, V_h, V_{N-q})`: the
inclusions `U_q ≤ U_h ≤ U_{N-q}`, `V_{N-q} ≤ V_h ≤ V_q` and `R_f(U_j, V_j) ≤ w` for
`j ∈ J₃`. -/
def PfInc {n : ℕ} (f : MvPolynomial (Edge n) K) (w : ℕ) (U : Fin 6 → Submodule K (Edge n → K)) :
    Prop :=
  U 0 ≤ U 1 ∧ U 1 ≤ U 2 ∧ U 5 ≤ U 4 ∧ U 4 ≤ U 3 ∧
    CutLE f (U 0) (U 3) w ∧ CutLE f (U 1) (U 4) w ∧ CutLE f (U 2) (U 5) w

/-- The span of the images of a finite set under a linearly independent family has dimension
the cardinality of the set. -/
lemma finrank_span_image_finset {E σ : Type*} [AddCommGroup E] [Module K E] {L : σ → E}
    (hli : LinearIndependent K L) (S' : Set σ) (S : Finset σ) (hS : S' = S) :
    finrank K (Submodule.span K (L '' S')) = S.card := by
  classical
  subst hS
  rw [← Finset.coe_image, finrank_span_finset_eq_card,
    Finset.card_image_of_injective _ hli.injective]
  rw [Finset.coe_image]
  exact (show LinearIndepOn K L (S : Set σ) from hli.comp _ Subtype.val_injective).id_image

/-- **`W_w` lies in the projection of the incidence** (the scan, paper "Border"): every
`g ∈ W_w` has a nested system `(U_j, V_j)_{j ∈ J₃}` of the prescribed dimensions with
`R_g(U_j, V_j) ≤ w`.  The system consists of the cuts of the ROABP after the first `j` variables
read, in the frame of the columns of `A⁻¹` (`cutLE_prefix` with `F = K`). -/
theorem pfBorderW_incidence {n D w : ℕ} {g : MvPolynomial (Edge n) K}
    (hg : g ∈ pfBorderW K n D w) :
    ∃ U : Fin 6 → Submodule K (Edge n → K), (∀ a, finrank K (U a) = pfDims n a) ∧
      PfInc g w U := by
  classical
  obtain ⟨-, w', H, A, b, hw, hA, rfl⟩ := hg
  set g := aeval (fun s => ∑ t, C (A s t) * X t + C (b s)) H.eval with hgdef
  let L : Edge n → Edge n → K := fun s x => A⁻¹ x s
  let Z0 : Edge n → K := -(A⁻¹ *ᵥ b)
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : Submodule.span K (Set.range L) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v => ?_
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨A *ᵥ v, ?_⟩
    have hv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    funext x
    have := congrFun hv x
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hli : LinearIndependent K L :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hL.ge (by simp)
  have hH : H.eval = aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) g :=
    (aeval_affine_inv A hA b H.eval).symm
  have hcut := cutLE_prefix K g Z0 L hL H hH
  simp only [Algebra.algebraMap_self, map_id, RingHom.coe_id, Function.id_comp] at hcut
  -- the prefixes as finite sets
  let Pk : ℕ → Finset (Edge n) := fun k =>
    (Finset.univ.filter fun i : Fin (Fintype.card (Edge n)) => i.val < k).map H.order.toEmbedding
  have hPk : ∀ k, H.order '' {i : Fin (Fintype.card (Edge n)) | i.val < k} = (Pk k : Set (Edge n)) := fun k => by
    simp [Pk]
  have hPkc : ∀ k, (H.order '' {i : Fin (Fintype.card (Edge n)) | i.val < k})ᶜ = ((Pk k)ᶜ : Finset (Edge n)) :=
    fun k => by rw [hPk, Finset.coe_compl]
  have hcard : ∀ k, (Pk k).card = min (Fintype.card (Edge n)) k := fun k => by
    simp only [Pk, Finset.card_map]
    exact Fin.card_filter_val_lt
  have hcardc : ∀ k, ((Pk k)ᶜ).card = Fintype.card (Edge n) - min (Fintype.card (Edge n)) k := fun k => by
    rw [Finset.card_compl, hcard]
  let Uk : ℕ → Submodule K (Edge n → K) := fun k =>
    Submodule.span K (L '' (H.order '' {i : Fin (Fintype.card (Edge n)) | i.val < k}))
  let Vk : ℕ → Submodule K (Edge n → K) := fun k =>
    Submodule.span K (L '' (H.order '' {i : Fin (Fintype.card (Edge n)) | i.val < k})ᶜ)
  have hUk : ∀ k, finrank K (Uk k) = min (Fintype.card (Edge n)) k := fun k => by
    exact (finrank_span_image_finset hli _ _ (hPk k)).trans (hcard k)
  have hVk : ∀ k, finrank K (Vk k) = Fintype.card (Edge n) - min (Fintype.card (Edge n)) k := fun k => by
    exact (finrank_span_image_finset hli _ _ (hPkc k)).trans (hcardc k)
  have hUm : ∀ i j, i ≤ j → Uk i ≤ Uk j := fun i j hij =>
    Submodule.span_mono (Set.image_mono (Set.image_mono fun x hx =>
      lt_of_lt_of_le hx hij))
  have hVm : ∀ i j, i ≤ j → Vk j ≤ Vk i := fun i j hij =>
    Submodule.span_mono (Set.image_mono (Set.compl_subset_compl.mpr
      (Set.image_mono fun x hx => lt_of_lt_of_le hx hij)))
  have hc : ∀ k, CutLE g (Uk k) (Vk k) w := fun k => (hcut k).mono le_rfl le_rfl hw
  set q := pfQ n
  have hqN : 2 * q ≤ Fintype.card (Edge n) := two_pfQ_le n
  refine ⟨![Uk q, Uk (Fintype.card (Edge n) / 2), Uk (Fintype.card (Edge n) - q), Vk q, Vk (Fintype.card (Edge n) / 2), Vk (Fintype.card (Edge n) - q)], fun a => ?_,
    hUm _ _ (by omega), hUm _ _ (by omega), hVm _ _ (by omega), hVm _ _ (by omega),
    hc _, hc _, hc _⟩
  fin_cases a
  · show finrank K (Uk q) = pfQ n
    rw [hUk]; omega
  · show finrank K (Uk (Fintype.card (Edge n) / 2)) = Fintype.card (Edge n) / 2
    rw [hUk]; omega
  · show finrank K (Uk (Fintype.card (Edge n) - q)) = Fintype.card (Edge n) - pfQ n
    rw [hUk]; omega
  · show finrank K (Vk q) = Fintype.card (Edge n) - pfQ n
    rw [hVk]; omega
  · show finrank K (Vk (Fintype.card (Edge n) / 2)) =
      Fintype.card (Edge n) - Fintype.card (Edge n) / 2
    rw [hVk]; omega
  · show finrank K (Vk (Fintype.card (Edge n) - q)) = pfQ n
    rw [hVk]; omega

end PfW

/-! ### The lower bound -/

/-- **Theorem `th:pf` (C), border part, lower bound.**  There is an absolute `c > 0` (independent
of `n`, `K`, `D`) such that: for every algebraically closed `K` satisfying the main theorem of
elimination theory for products of Grassmannians (`GrassmannElimination K`), every even `n ≥ 2`,
every degree cap `D`, every width `w < c φⁿ/√n` and every polynomial `f` on `Edge n` of degree at
most `D` whose highest homogeneous component is `Pf_n` (every monomial of `f - Pf_n` has degree
`< n/2`), `f` is not in the Zariski closure of `W_w` in `𝓟_D`: some polynomial function `Φ` on
`𝓟_D` vanishes on `W_w` but not at `f`.  In particular (`f = Pf_n`, `D ≥ n/2`), `Pf_n` is not in
the closure of `W_w`. -/
theorem pf_border_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K], GrassmannElimination K →
      ∀ (n D w : ℕ), 2 ≤ n → Even n → ∀ f : MvPolynomial (Edge n) K, f.totalDegree ≤ D →
      (∀ μ ∈ (f - pfPoly K n).support, ∑ e, μ e < n / 2) → (w : ℝ) < c * (phi ^ n / √n) →
      ∃ Φ : MvPolynomial (Mon (Edge n) D) K,
        (∀ g ∈ pfBorderW K n D w, eval (coeffs D g) Φ = 0) ∧ eval (coeffs D f) Φ ≠ 0 := by
  classical
  obtain ⟨c, hc, hlow⟩ := pf_three_cuts_lower_top mixedBound_holds.{u} sparseBound_holds.{u}
    denseBound_holds.{u}
  refine ⟨c, hc, fun K _ _ hG n D w hn hev f hfD hftop hw => ?_⟩
  let P : (Mon (Edge n) D → K) → (Fin 6 → Submodule K (Edge n → K)) → Prop :=
    fun c U => PfInc (polyOf Subtype.val c) w U
  have hchart : ∀ e : (a : Fin 6) → Fin (pfDims n a) ↪ Edge n,
      ∃ T : Set (MvPolynomial (Mon (Edge n) D ⊕ Σ a : Fin 6, Edge n × Fin (pfDims n a)) K),
        ∀ (c : Mon (Edge n) D → K) (Y : (a : Fin 6) → Edge n → Fin (pfDims n a) → K),
          (∀ a i j, Y a (e a i) j = if i = j then 1 else 0) →
          (P c (chartSpan Y) ↔ ∀ q ∈ T, eval (chartPt c Y) q = 0) := by
    intro e
    have hle : ∀ a b : Fin 6,
        ∃ T : Set (MvPolynomial (Mon (Edge n) D ⊕ Σ a : Fin 6, Edge n × Fin (pfDims n a)) K),
          ∀ (c : Mon (Edge n) D → K) (Y : (a : Fin 6) → Edge n → Fin (pfDims n a) → K),
            (∀ a i j, Y a (e a i) j = if i = j then 1 else 0) →
            (chartSpan Y a ≤ chartSpan Y b ↔ ∀ q ∈ T, eval (chartPt c Y) q = 0) := by
      intro a b
      obtain ⟨T, hT⟩ := chart_le (K := K) (M := Mon (Edge n) D) (pfDims n) a b (e b)
      exact ⟨T, fun c Y hY => hT c Y (hY b)⟩
    have hcu : ∀ a b : Fin 6,
        ∃ T : Set (MvPolynomial (Mon (Edge n) D ⊕ Σ a : Fin 6, Edge n × Fin (pfDims n a)) K),
          ∀ (c : Mon (Edge n) D → K) (Y : (a : Fin 6) → Edge n → Fin (pfDims n a) → K),
            (∀ a i j, Y a (e a i) j = if i = j then 1 else 0) →
            (CutLE (polyOf Subtype.val c) (chartSpan Y a) (chartSpan Y b) w ↔
              ∀ q ∈ T, eval (chartPt c Y) q = 0) := by
      intro a b
      obtain ⟨T, hT⟩ := chart_cutLE (K := K) (Subtype.val : Mon (Edge n) D → _) (pfDims n) a b w
      exact ⟨T, fun c Y _ => hT c Y⟩
    obtain ⟨T, hT⟩ := chartClosed_and (hle 0 1) (chartClosed_and (hle 1 2)
      (chartClosed_and (hle 5 4) (chartClosed_and (hle 4 3)
        (chartClosed_and (hcu 0 3) (chartClosed_and (hcu 1 4) (hcu 2 5))))))
    exact ⟨T, fun c Y hY => hT c Y hY⟩
  obtain ⟨T, hT⟩ := hG (Mon (Edge n) D) (Edge n) 6 (pfDims n) P hchart
  -- `f` is not in the projection
  have hf : ¬ ∀ q ∈ T, eval (coeffs D f) q = 0 := by
    rw [← hT]
    rintro ⟨U, hU, hP⟩
    simp only [P, polyOf_coeffs hfD] at hP
    obtain ⟨h01, h12, h54, h43, hc0, hc1, hc2⟩ := hP
    have d0 := hU 0
    have d1 := hU 1
    have d2 := hU 2
    have d3 := hU 3
    have d4 := hU 4
    have d5 := hU 5
    simp only [pfDims] at d0 d1 d2 d3 d4 d5
    simp only [Matrix.cons_val, Fin.isValue] at d0 d1 d2 d3 d4 d5
    have hqN : 2 * pfQ n ≤ Fintype.card (Edge n) := two_pfQ_le n
    set N := Fintype.card (Edge n) with hN
    set q := pfQ n with hq
    let U' : ℕ → Submodule K (Edge n → K) := fun j =>
      if j = q then U 0 else if j = N / 2 then U 1 else U 2
    let V' : ℕ → Submodule K (Edge n → K) := fun j =>
      if j = q then U 3 else if j = N / 2 then U 4 else U 5
    have hJ : ∀ j ∈ pfJ3 n, j = q ∨ j = N / 2 ∨ j = N - q := by
      intro j hj
      simpa [pfJ3] using hj
    have hcase : ∀ j, (U' j = U 0 ∧ V' j = U 3 ∧ j = q) ∨
        (U' j = U 1 ∧ V' j = U 4 ∧ j ≠ q ∧ j = N / 2) ∨
        (U' j = U 2 ∧ V' j = U 5 ∧ j ≠ q ∧ j ≠ N / 2) := by
      intro j
      by_cases h1 : j = q
      · exact Or.inl ⟨ite_eq_left h1, ite_eq_left h1, h1⟩
      · by_cases h2 : j = N / 2
        · exact Or.inr (Or.inl ⟨by simp only [U', ite_eq_right h1, ite_eq_left h2],
            by simp only [V', ite_eq_right h1, ite_eq_left h2], h1, h2⟩)
        · exact Or.inr (Or.inr ⟨by simp only [U', ite_eq_right h1, ite_eq_right h2],
            by simp only [V', ite_eq_right h1, ite_eq_right h2], h1, h2⟩)
    have key := hlow n hn hev K f hftop U' V' w
      (fun j hj => by
        have := hJ j hj
        rcases hcase j with ⟨e1, -, _⟩ | ⟨e1, -, _⟩ | ⟨e1, -, _⟩ <;> rw [e1] <;> omega)
      (fun j hj => by
        have := hJ j hj
        rcases hcase j with ⟨-, e1, _⟩ | ⟨-, e1, _⟩ | ⟨-, e1, _⟩ <;> rw [e1] <;> omega)
      (fun i hi j hj hij => by
        have := hJ i hi
        have := hJ j hj
        rcases hcase i with ⟨e1, -, _⟩ | ⟨e1, -, _⟩ | ⟨e1, -, _⟩ <;>
          rcases hcase j with ⟨e2, -, _⟩ | ⟨e2, -, _⟩ | ⟨e2, -, _⟩ <;> rw [e1, e2] <;>
          first | exact h01 | exact h12 | exact h01.trans h12 | (exfalso; omega))
      (fun i hi j hj hij => by
        have := hJ i hi
        have := hJ j hj
        rcases hcase i with ⟨-, e1, _⟩ | ⟨-, e1, _⟩ | ⟨-, e1, _⟩ <;>
          rcases hcase j with ⟨-, e2, _⟩ | ⟨-, e2, _⟩ | ⟨-, e2, _⟩ <;> rw [e1, e2] <;>
          first | exact h43 | exact h54 | exact h54.trans h43 | (exfalso; omega))
      (fun j _ => by
        rcases hcase j with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2]
        exacts [hc0, hc1, hc2])
    linarith
  push Not at hf
  obtain ⟨Φ, hΦ, hne⟩ := hf
  refine ⟨Φ, fun g hg => (hT _).1 ?_ Φ hΦ, hne⟩
  obtain ⟨U, hU, hP⟩ := pfBorderW_incidence hg
  refine ⟨U, hU, ?_⟩
  simp only [P, polyOf_coeffs hg.1]
  exact hP

/-! ### The upper bound -/

/-- `Pf_n` has total degree at most `n/2`. -/
theorem pfPoly_totalDegree_le (K : Type*) [Field K] (n : ℕ) :
    (pfPoly K n).totalDegree ≤ n / 2 := by
  refine Finset.sup_le fun μ hμ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact (pfPoly_degree K n μ hμ).le

/-- **Theorem `th:pf` (C), border part, upper bound.**  There is an absolute `C` such that for
every field `K`, every `n ≥ 1`, every degree cap `D ≥ n/2` and every `w ≥ C φⁿ/√n`, `Pf_n` lies
in `W_w` (the row-order program, in the identity frame `A = 1`, `b = 0`), hence in its Zariski
closure in `𝓟_D`: every polynomial function on `𝓟_D` vanishing on `W_w` vanishes at `Pf_n`. -/
theorem pf_border_upper :
    ∃ Cu : ℝ, ∀ (K : Type*) [Field K] (n D w : ℕ), 1 ≤ n → n / 2 ≤ D →
      Cu * (phi ^ n / √n) ≤ w →
      pfPoly K n ∈ pfBorderW K n D w ∧
        ∀ Φ : MvPolynomial (Mon (Edge n) D) K,
          (∀ g ∈ pfBorderW K n D w, eval (coeffs D g) Φ = 0) →
            eval (coeffs D (pfPoly K n)) Φ = 0 := by
  classical
  obtain ⟨Cu, hC⟩ := pf_roabp_upper
  refine ⟨Cu, fun K _ n D w hn hD hw => ?_⟩
  obtain ⟨w0, H0, -, heval, hw0, -⟩ := hC K n hn 0
  have hmem : pfPoly K n ∈ pfBorderW K n D w := by
    refine ⟨(pfPoly_totalDegree_le K n).trans hD, w0, H0, 1, 0, ?_, isUnit_one, ?_⟩
    · have : (w0 : ℝ) ≤ w := by
        calc (w0 : ℝ) ≤ Cu * phi ^ n / √n := hw0
          _ = Cu * (phi ^ n / √n) := by ring
          _ ≤ w := hw
      exact_mod_cast this
    · rw [heval]
      have : (fun s : Edge n => ∑ t, C ((1 : Matrix (Edge n) (Edge n) K) s t) * X t +
          C ((0 : Edge n → K) s)) = fun s => (X s : MvPolynomial (Edge n) K) := by
        funext s
        simp [Matrix.one_apply]
      rw [this, aeval_X_left_apply]
  exact ⟨hmem, fun Φ hΦ => hΦ _ hmem⟩

/-- **Theorem `th:pf` (C), border part, `Θ` form.**  There are absolute constants `c, C > 0`
such that for every algebraically closed `K` with `GrassmannElimination K`, every even `n ≥ 2`
and every degree cap `D ≥ n/2`: if `w < c φⁿ/√n` then `Pf_n` is not in the Zariski closure of
`W_w` in `𝓟_D`, and if `w ≥ C φⁿ/√n` then `Pf_n ∈ W_w`.  So the least `w` with `Pf_n` in the
closure of `W_w` is `Θ(φⁿ/√n)`. -/
theorem pf_border_theta :
    ∃ c Cu : ℝ, 0 < c ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K], GrassmannElimination K →
      ∀ (n D : ℕ), 2 ≤ n → Even n → n / 2 ≤ D →
      (∀ w : ℕ, (w : ℝ) < c * (phi ^ n / √n) →
        ∃ Φ : MvPolynomial (Mon (Edge n) D) K,
          (∀ g ∈ pfBorderW K n D w, eval (coeffs D g) Φ = 0) ∧
            eval (coeffs D (pfPoly K n)) Φ ≠ 0) ∧
      (∀ w : ℕ, Cu * (phi ^ n / √n) ≤ w → pfPoly K n ∈ pfBorderW K n D w) := by
  obtain ⟨c, hc, hlow⟩ := pf_border_lower.{u}
  obtain ⟨Cu, hup⟩ := pf_border_upper
  refine ⟨c, Cu, hc, fun K _ _ hG n D hn hev hD => ⟨fun w hw => ?_, fun w hw =>
    (hup K n D w (by omega) hD hw).1⟩⟩
  exact hlow K hG n D w hn hev (pfPoly K n) ((pfPoly_totalDegree_le K n).trans hD)
    (by simp) hw

end DetOrbit

