module

public import Mathlib
public import Basic
public import CutDef
public import Orbit

@[expose] public section

/-!
# The scan: nested cuts of an ROABP in an affine orbit (Lemmas `le:cut`, `le:translated`)

Let `H` be an ROABP of width `w` over a field `F` on the variables `σ`, computing
`f (Z₀ + Σ_s x_s L_s)` for a polynomial `f` on the coordinate space `ι → F`, where the vectors
`L_s` span `ι → F`.  Put `K = AlgebraicClosure F`, `fK` the image of `f` over `K`, and
`N = |ι|`.

* `cutLE_prefix` is Lemma `le:cut` combined with the translation of Lemma `le:translated`: for
  every cut of `H` (after the first `k` variables read), the images under `L` of the prefix and
  suffix coordinate spaces satisfy `CutLE fK`.  This works over any extension `K` of `F`.
* `exists_nested_cuts` is the scan: running through the variables in the order read by `H` and
  keeping the columns `L_s` that enlarge the span gives, for each `j ≤ N`, subspaces `U j` of
  dimension `j` and `V j` of dimension `N - j`, the `U j` increasing and the `V j` decreasing in
  `j`, with `CutLE fK (U j) (V j) w`.
* `exists_cut_pair` is the single-cut form used for the determinant (Lemma `le:translated`): for
  every `m` with `2m ≤ N` there are `U`, `V` of dimension `m` with `CutLE fK U V w`.
-/

namespace DetOrbit

open MvPolynomial Module

/-- **Monotonicity of `CutLE`** (Lemma `le:R`(b)): smaller spaces have smaller cut rank. -/
lemma CutLE.restrict {K : Type*} [Field K] {ι : Type*} [Fintype ι] {f : MvPolynomial ι K}
    {U V U' V' : Submodule K (ι → K)} {w : ℕ} (h : CutLE f U V w) (hU : U' ≤ U) (hV : V' ≤ V) :
    CutLE f U' V' w :=
  fun Z m m' A B hA hB => h Z m m' A B (fun i => hU (hA i)) (fun j => hV (hB j))

section Scan

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Vectors spanning `ι → F` still span `ι → K` after extending the scalars to `K`. -/
lemma span_map_eq_top (K : Type*) [Field K] [Algebra F K] (L : σ → ι → F)
    (hL : Submodule.span F (Set.range L) = ⊤) :
    Submodule.span K (Set.range fun s => (algebraMap F K) ∘ L s) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun Mx => ?_
  rw [← Finset.univ_sum_single Mx]
  refine Submodule.sum_mem _ fun x _ => ?_
  have h1 : (Pi.single x (1 : F) : ι → F) ∈ Submodule.span F (Set.range L) := by
    rw [hL]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h1
  have hc' : ∑ s, (Mx x * algebraMap F K (c s)) • ((algebraMap F K) ∘ L s) =
      Pi.single x (Mx x) := by
    ext y
    have := congrArg (fun v => algebraMap F K (v y)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    calc ∑ s, Mx x * algebraMap F K (c s) * algebraMap F K (L s y)
        = Mx x * ∑ s, algebraMap F K (c s) * algebraMap F K (L s y) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [this]
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy]
  rw [← hc']
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
/-- The coordinate of the substituted affine form, rearranged. -/
lemma entry_cut {K : Type*} [Field K] {m m' : ℕ} (a y0 : σ → K) (α : Fin m → σ → K)
    (β : Fin m' → σ → K) (z0 : K) :
    (C z0 : MvPolynomial (Fin m ⊕ Fin m') K) + ∑ s, C (a s) * (C (y0 s) +
      ∑ i, C (α i s) * X (Sum.inl i) + ∑ j, C (β j s) * X (Sum.inr j)) =
    C (z0 + ∑ s, y0 s * a s) + ∑ i, C (∑ s, α i s * a s) * X (Sum.inl i) +
      ∑ j, C (∑ s, β j s * a s) * X (Sum.inr j) := by
  have h1 : ∑ i, C (∑ s, α i s * a s) * (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m') K) =
      ∑ s, C (a s) * ∑ i, C (α i s) * X (Sum.inl i) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j, C (∑ s, β j s * a s) * (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m') K) =
      ∑ s, C (a s) * ∑ j, C (β j s) * X (Sum.inr j) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : (C (∑ s, y0 s * a s) : MvPolynomial (Fin m ⊕ Fin m') K) =
      ∑ s, C (a s) * C (y0 s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_comm]
  rw [map_add, h1, h2, h3]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] in
/-- **Lemma `le:cut` with a translation (as in Lemma `le:translated`).**  If an ROABP `H` of
width `w` over `F` computes `f (Z₀ + Σ_s x_s L_s)` with the `L_s` spanning `ι → F`, then over
any extension `K` of `F`, for every cut of `H` after the first `k` variables read, the spans of
the columns `L_s` of the prefix variables and of the suffix variables satisfy `CutLE fK`. -/
theorem cutLE_prefix (K : Type*) [Field K] [Algebra F K] {n w : ℕ} (f : MvPolynomial ι F)
    (Z0 : ι → F) (L : σ → ι → F) (hL : Submodule.span F (Set.range L) = ⊤)
    (H : Roabp F σ n w)
    (hH : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f) (k : ℕ) :
    CutLE (MvPolynomial.map (algebraMap F K) f)
      (Submodule.span K ((fun s => (algebraMap F K) ∘ L s) '' (H.order '' {i | i.val < k})))
      (Submodule.span K ((fun s => (algebraMap F K) ∘ L s) '' (H.order '' {i | i.val < k})ᶜ))
      w := by
  classical
  set φ : F →+* K := algebraMap F K with hφ
  set LK : σ → ι → K := fun s => (algebraMap F K) ∘ L s with hLKdef
  have hLK : Submodule.span K (Set.range LK) = ⊤ := span_map_eq_top K L hL
  set Pre := H.order '' {i : Fin n | i.val < k} with hPre
  intro Z m m' A B hA hB
  choose α hα hαA using fun i => (Finsupp.mem_span_image_iff_linearCombination K).mp (hA i)
  choose β hβ hβB using fun j => (Finsupp.mem_span_image_iff_linearCombination K).mp (hB j)
  obtain ⟨y0, hy0⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show Z - φ ∘ Z0 ∈ Submodule.span K (Set.range LK) by rw [hLK]; trivial)
  have hαz : ∀ i s, s ∉ Pre → α i s = 0 := fun i s hs =>
    Finsupp.notMem_support_iff.mp fun h => hs (hα i h)
  have hβz : ∀ j s, s ∈ Pre → β j s = 0 := fun j s hs =>
    Finsupp.notMem_support_iff.mp fun h => hβ j h hs
  let α' : Fin m → σ → K := fun i s => α i s
  let β' : Fin m' → σ → K := fun j s => β j s
  let g : σ → MvPolynomial (Fin m ⊕ Fin m') K := fun s =>
    C (y0 s) + ∑ i, C (α' i s) * X (Sum.inl i) + ∑ j, C (β' j s) * X (Sum.inr j)
  have hcut : Sep Pre (MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f) w := by
    have := H.sep_cut k
    rwa [hH] at this
  have hsep := hcut.aeval g (S' := Set.range (Sum.inl : Fin m → Fin m ⊕ Fin m')) ?_ ?_
  · have heq : MvPolynomial.aeval g
        (MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f) =
        restr (MvPolynomial.map φ f) Z A B := by
      rw [restr, MvPolynomial.aeval_map_algebraMap, ← AlgHom.comp_apply,
        MvPolynomial.comp_aeval]
      congr 2
      funext x
      have hZ : Z x = φ (Z0 x) + ∑ s, y0 s * φ (L s x) := by
        have := congrArg (fun v => v x) hy0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          Function.comp_apply, LK] at this
        linear_combination -this
      have hAx : ∀ i, A i x = ∑ s, α' i s * φ (L s x) := by
        intro i
        rw [← hαA i, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        simp [Finset.sum_apply, LK, α', φ]
      have hBx : ∀ j, B j x = ∑ s, β' j s * φ (L s x) := by
        intro j
        rw [← hβB j, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        simp [Finset.sum_apply, LK, β', φ]
      have lhs : MvPolynomial.aeval g (C (Z0 x) + ∑ s, C (L s x) * X s) =
          C (φ (Z0 x)) + ∑ s, C (φ (L s x)) * g s := by
        simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_apply]
        rfl
      rw [lhs, hZ]
      simp only [hAx, hBx]
      exact entry_cut (fun s => φ (L s x)) y0 α' β' (φ (Z0 x))
    rw [heq] at hsep
    exact hsep
  · intro s hs
    refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ fun c _ =>
      mul_mem (C_mem_supported _) (X_mem_supported.mpr (Set.mem_range_self c))))
      (Subalgebra.sum_mem _ ?_)
    intro c _
    rw [show β' c s = 0 from hβz c s hs, map_zero, zero_mul]
    exact zero_mem _
  · intro s hs
    refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ ?_))
      (Subalgebra.sum_mem _ fun c _ => mul_mem (C_mem_supported _)
        (X_mem_supported.mpr (by rintro ⟨c', hc'⟩; exact Sum.inl_ne_inr hc')))
    intro c _
    rw [show α' c s = 0 from hαz c s hs, map_zero, zero_mul]
    exact zero_mem _

omit [DecidableEq σ] in
/-- **The scan (Lemma `le:translated`, nested form).**  Let `H` be an ROABP of width `w` over a
field `F` computing `f (Z₀ + Σ_s x_s L_s)`, where the columns `L_s` span `ι → F`, and let
`K = AlgebraicClosure F`, `N = |ι|`.  Then there are subspaces `U j`, `V j` of `ι → K` with
`dim U j = j` and `dim V j = N - j` for `j ≤ N`, `U` increasing and `V` decreasing on `[0, N]`,
and `CutLE fK (U j) (V j) w` for every `j ≤ N`.

`U j` is the span of the columns of a prefix of the variables read by `H` (the first `j` selected
columns), and `V j` the span of the selected columns read after that prefix (the remaining
`N - j` selected columns): a column is selected when it enlarges the span of the earlier ones. -/
theorem exists_nested_cuts {n w : ℕ} (f : MvPolynomial ι F) (Z0 : ι → F) (L : σ → ι → F)
    (hL : Submodule.span F (Set.range L) = ⊤) (H : Roabp F σ n w)
    (hH : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f) :
    ∃ U V : ℕ → Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F),
      (∀ j ≤ Fintype.card ι, finrank (AlgebraicClosure F) (U j) = j) ∧
      (∀ j ≤ Fintype.card ι, finrank (AlgebraicClosure F) (V j) = Fintype.card ι - j) ∧
      (∀ i j, i ≤ j → j ≤ Fintype.card ι → U i ≤ U j) ∧
      (∀ i j, i ≤ j → j ≤ Fintype.card ι → V j ≤ V i) ∧
      (∀ j ≤ Fintype.card ι,
        CutLE (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) (U j) (V j) w) := by
  classical
  set K := AlgebraicClosure F
  set N := Fintype.card ι with hNdef
  let LK : σ → ι → K := fun s => (algebraMap F K) ∘ L s
  have hLK : Submodule.span K (Set.range LK) = ⊤ := span_map_eq_top K L hL
  have hN : finrank K (ι → K) = N := Module.finrank_fintype_fun_eq_card K
  -- the columns in the order read by `H`, padded by zeros
  let v : ℕ → ι → K := fun p => if h : p < n then LK (H.order ⟨p, h⟩) else 0
  -- spans of prefixes
  let P : ℕ → Submodule K (ι → K) := fun k => Submodule.span K (v '' {p | p < k})
  let a : ℕ → ℕ := fun k => finrank K (P k)
  have Pmono : Monotone P := fun k l hkl =>
    Submodule.span_mono (Set.image_mono fun p (hp : p < k) => lt_of_lt_of_le hp hkl)
  have Psucc : ∀ k, P (k + 1) = (K ∙ v k) ⊔ P k := by
    intro k
    have : {p : ℕ | p < k + 1} = insert k {p | p < k} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]; omega
    simp only [P]
    rw [this, Set.image_insert_eq, Submodule.span_insert]
  have Ptop : P n = ⊤ := by
    rw [eq_top_iff, ← hLK]
    refine Submodule.span_mono ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨(H.order.symm s).val, (H.order.symm s).isLt, ?_⟩
    simp [v]
  have a0 : a 0 = 0 := by
    have : v '' {p : ℕ | p < 0} = ∅ := by simp
    show finrank K (Submodule.span K (v '' {p : ℕ | p < 0})) = 0
    rw [this, Submodule.span_empty, finrank_bot]
  have an : a n = N := by
    show finrank K (P n) = N
    rw [Ptop, finrank_top, hN]
  have amono : Monotone a := fun k l h => Submodule.finrank_mono (Pmono h)
  have astep : ∀ k, a (k + 1) ≤ a k + 1 := by
    intro k
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (K ∙ v k) (P k)
    have h3 : finrank K (K ∙ v k) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({v k} : Set (ι → K))
    simp only [a]
    rw [Psucc]
    omega
  -- the selected positions: those where the span grows
  let J : ℕ → Prop := fun p => a (p + 1) ≠ a p
  have notJ : ∀ p, ¬ J p → v p ∈ P p := by
    intro p hp
    have heq : P p = P (p + 1) :=
      Submodule.eq_of_le_of_finrank_eq (Pmono (Nat.le_succ p)) (not_not.mp hp).symm
    rw [heq]
    exact Submodule.subset_span ⟨p, Nat.lt_succ_self p, rfl⟩
  have yesJ : ∀ p, J p → a (p + 1) = a p + 1 := by
    intro p hp
    have := amono (Nat.le_add_right p 1)
    have := astep p
    simp only [J] at hp
    omega
  -- spans of the selected columns from a position on
  let W : ℕ → Submodule K (ι → K) := fun k =>
    Submodule.span K (v '' {p | k ≤ p ∧ p < n ∧ J p})
  have Wanti : Antitone W := fun k l hkl => Submodule.span_mono (Set.image_mono
    fun p (hp : l ≤ p ∧ p < n ∧ J p) => ⟨le_trans hkl hp.1, hp.2⟩)
  have Wsup : ∀ k, P k ⊔ W k = ⊤ := by
    intro k
    have key : ∀ m, k ≤ m → P m ≤ P k ⊔ W k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_sup_left
      | succ m hkm ih =>
        rw [Psucc]
        refine sup_le ?_ ih
        rw [Submodule.span_singleton_le_iff_mem]
        by_cases hJ : J m
        · by_cases hmn : m < n
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, ⟨hkm, hmn, hJ⟩, rfl⟩)
          · have : v m = 0 := by simp [v, hmn]
            rw [this]; exact zero_mem _
        · exact ih (notJ m hJ)
    rw [eq_top_iff, ← Ptop]
    exact le_trans (Pmono (Nat.le_add_right n k)) (key (n + k) (Nat.le_add_left k n))
  have Wlow : ∀ k, N ≤ a k + finrank K (W k) := by
    intro k
    have := Submodule.finrank_add_le_finrank_add_finrank (P k) (W k)
    rw [Wsup, finrank_top, hN] at this
    exact this
  have Wn : W n = ⊥ := by
    have : v '' {p : ℕ | n ≤ p ∧ p < n ∧ J p} = ∅ := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, ⟨h1, h2, -⟩, -⟩; omega
    simp only [W, this, Submodule.span_empty]
  have Wup : ∀ t, t ≤ n → finrank K (W (n - t)) + a (n - t) ≤ N := by
    intro t
    induction t with
    | zero => intro _; simp [Wn, an]
    | succ t ih =>
      intro ht
      set k := n - (t + 1) with hk
      have e : n - t = k + 1 := by omega
      have ih' := ih (by omega)
      rw [e] at ih'
      by_cases hJ : J k
      · have hle : W k ≤ (K ∙ v k) ⊔ W (k + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
          rcases Nat.lt_or_ge k p with hkp | hkp
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨p, ⟨hkp, hp2, hp3⟩, rfl⟩)
          · have : p = k := le_antisymm hkp hp1
            subst this
            exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        have h1 := Submodule.finrank_mono hle
        have h2 := Submodule.finrank_add_le_finrank_add_finrank (K ∙ v k) (W (k + 1))
        have h3 : finrank K (K ∙ v k) ≤ 1 := by
          simpa using finrank_span_le_card (R := K) ({v k} : Set (ι → K))
        have h4 := yesJ k hJ
        omega
      · have hle : W k ≤ W (k + 1) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
          refine ⟨p, ⟨?_, hp2, hp3⟩, rfl⟩
          rcases Nat.lt_or_ge k p with hkp | hkp
          · exact hkp
          · have : p = k := le_antisymm hkp hp1
            subst this
            exact absurd hp3 hJ
        have h1 := Submodule.finrank_mono hle
        have h4 := amono (Nat.le_succ k)
        omega
  have Wdim : ∀ k, k ≤ n → finrank K (W k) = N - a k := by
    intro k hk
    have h1 := Wlow k
    have h2 := Wup (n - k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk] at h2
    omega
  -- the cut after the `j`-th selection
  have hex : ∀ j, ∃ k, min j N ≤ a k := fun j => ⟨n, by rw [an]; exact min_le_right _ _⟩
  let kk : ℕ → ℕ := fun j => Nat.find (hex j)
  have kk_le : ∀ j, kk j ≤ n := fun j => Nat.find_min' (hex j) (by rw [an]; exact min_le_right _ _)
  have kk_mono : ∀ i j, i ≤ j → kk i ≤ kk j := by
    intro i j hij
    exact Nat.find_mono fun k hk => le_trans (min_le_min_right N hij) hk
  have a_kk : ∀ j, j ≤ N → a (kk j) = j := by
    intro j hj
    have hspec : min j N ≤ a (kk j) := Nat.find_spec (hex j)
    rw [min_eq_left hj] at hspec
    rcases Nat.eq_zero_or_pos (kk j) with h0 | hpos
    · rw [h0, a0] at hspec ⊢; omega
    · obtain ⟨k', hk'⟩ : ∃ k', kk j = k' + 1 := ⟨kk j - 1, by omega⟩
      have hlt : ¬ min j N ≤ a k' := Nat.find_min (hex j) (by simp only [kk] at hk'; omega)
      rw [min_eq_left hj] at hlt
      have := astep k'
      rw [hk'] at hspec ⊢
      omega
  -- the cut inclusions
  have Psub : ∀ k, P k ≤ Submodule.span K (LK '' (H.order '' {i | i.val < k})) := by
    intro k
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpn : p < n
    · have : v p = LK (H.order ⟨p, hpn⟩) := by simp [v, hpn]
      rw [this]
      exact Submodule.subset_span ⟨H.order ⟨p, hpn⟩, ⟨⟨p, hpn⟩, hp, rfl⟩, rfl⟩
    · have : v p = 0 := by simp [v, hpn]
      rw [this]; exact zero_mem _
  have Wsub : ∀ k, W k ≤ Submodule.span K (LK '' (H.order '' {i | i.val < k})ᶜ) := by
    intro k
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, ⟨hp1, hp2, -⟩, rfl⟩
    have : v p = LK (H.order ⟨p, hp2⟩) := by simp [v, hp2]
    rw [this]
    refine Submodule.subset_span ⟨H.order ⟨p, hp2⟩, ?_, rfl⟩
    rintro ⟨i, hi, hi'⟩
    have := H.order.injective hi'
    subst this
    simp only [Set.mem_ofPred_eq] at hi
    omega
  refine ⟨fun j => P (kk j), fun j => W (kk j), fun j hj => a_kk j hj, fun j hj => ?_,
    fun i j hij _ => Pmono (kk_mono i j hij), fun i j hij _ => Wanti (kk_mono i j hij),
    fun j _ => ?_⟩
  · show finrank K (W (kk j)) = N - j
    rw [Wdim _ (kk_le j), a_kk j hj]
  · exact (cutLE_prefix K f Z0 L hL H hH (kk j)).restrict (Psub (kk j)) (Wsub (kk j))

omit [DecidableEq σ] in
/-- **Lemma `le:translated` (single cut).**  Let `H` be an ROABP of width `w` over a field `F`
computing `f (Z₀ + Σ_s x_s L_s)`, where the columns `L_s` span `ι → F`, and let
`K = AlgebraicClosure F`.  For every `m` with `2m ≤ |ι|` there are subspaces `U`, `V` of
`ι → K` of dimension `m` with `CutLE fK U V w`. -/
theorem exists_cut_pair {n w : ℕ} (f : MvPolynomial ι F) (Z0 : ι → F) (L : σ → ι → F)
    (hL : Submodule.span F (Set.range L) = ⊤) (H : Roabp F σ n w)
    (hH : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f)
    (m : ℕ) (hm : 2 * m ≤ Fintype.card ι) :
    ∃ U V : Submodule (AlgebraicClosure F) (ι → AlgebraicClosure F),
      finrank (AlgebraicClosure F) U = m ∧ finrank (AlgebraicClosure F) V = m ∧
      CutLE (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) U V w := by
  obtain ⟨U, V, hU, hV, -, hVa, hcut⟩ := exists_nested_cuts f Z0 L hL H hH
  refine ⟨U m, V (Fintype.card ι - m), hU m (by omega), ?_, ?_⟩
  · rw [hV _ (by omega)]; omega
  · exact (hcut m (by omega)).restrict le_rfl (hVa m _ (by omega) (by omega))

end Scan

end DetOrbit
