module

public import RecoverFit

@[expose] public section

/-!
# Theorem 8: the recovery algorithm

Given only `W`, `d`, `γ`, `recover` returns the low-rank part and the sparse part. For
each rank cap `0, 1, …, min(s, v)` in increasing order it tries the orientation of `W`
and then the transposed orientation with the budgets interchanged. An attempt scans the
columns with the fitting search (`u = γ (t + 1)`), aborting when the cap would be
exceeded, computes the coordinate matrix `B` by fits on the selected columns, fits every
row against `Bᵀ` with `u = d`, and accepts only after checking both sparsity bounds of the
proposed decomposition (the rank cap holds by construction: the proposal is `X B` with
at most `cap` rows in `B`). If an error budget is zero the answer is `(W, 0)`.

`recover_correct`: under the hypotheses of Theorem 8 the output is exactly `(L, E)`.
Neither the rank, the distances, the orientation nor the error positions are inputs.
-/


namespace ThresholdCounting.Recover
open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {s v : ℕ}

/-- The columns of `W` listed by `J`, in that order. -/
def colsOf (W : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) : Matrix (Fin s) (Fin J.length) ℚ :=
  Matrix.of fun i k => W i (J.get k)

/-- The capped column scan, right to left as in `greedy`. -/
def colScan (W : Matrix (Fin s) (Fin v) ℚ) (γ cap : ℕ) : List (Fin v) → Option (List (Fin v))
  | [] => some []
  | j :: js =>
    match colScan W γ cap js with
    | none => none
    | some J =>
      if (fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).isSome then some J
      else if J.length < cap then some (j :: J) else none

/-- The coordinate matrix: one fit per column on the selected columns. -/
def coords (W : Matrix (Fin s) (Fin v) ℚ) (γ : ℕ) (J : List (Fin v)) :
    Option (Matrix (Fin J.length) (Fin v) ℚ) :=
  if h : ∀ j, (fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).isSome then
    some (Matrix.of fun k j => ((fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).get (h j)) k)
  else none

/-- The row fits against the computed coordinates. -/
def rowFits {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d : ℕ) (B : Matrix (Fin t) (Fin v) ℚ) :
    Option (Matrix (Fin s) (Fin t) ℚ) :=
  if h : ∀ i, (fitSearch Bᵀ (W i) d).isSome then
    some (Matrix.of fun i => (fitSearch Bᵀ (W i) d).get (h i))
  else none

/-- Both sparsity bounds, counting actual nonzero entries. -/
def sparseOK (E : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) : Bool :=
  decide (∀ i, hammingNorm (E.row i) ≤ d) && decide (∀ j, hammingNorm (E.col j) ≤ γ)

/-- One attempt in the given orientation at the given cap. -/
def attempt (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    Option (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ) :=
  match colScan W γ cap (List.finRange v) with
  | none => none
  | some J =>
    match coords W γ J with
    | none => none
    | some B =>
      match rowFits W d B with
      | none => none
      | some X => if sparseOK (W - X * B) d γ then some (X * B, W - X * B) else none

/-- Both orientations at one cap; the transposed one interchanges the budgets. -/
def attemptBoth (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    Option (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ) :=
  match attempt W d γ cap with
  | some LE => some LE
  | none => (attempt Wᵀ γ d cap).map fun LE => (LE.1ᵀ, LE.2ᵀ)

/-- **The recovery algorithm of Theorem 8.** Inputs: `W`, `d`, `γ` only. -/
def recover (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) :
    Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ :=
  if d = 0 ∨ γ = 0 then (W, 0) else
    ((List.range (min s v + 1)).findSome? fun cap => attemptBoth W d γ cap).getD (W, 0)

/-! ### Soundness of an accepted attempt -/

theorem colScan_length {W : Matrix (Fin s) (Fin v) ℚ} {γ cap : ℕ} :
    ∀ {js : List (Fin v)} {J : List (Fin v)}, colScan W γ cap js = some J → J.length ≤ cap
  | [], J, h => by simp [colScan] at h; subst h; simp
  | j :: js, J, h => by
    unfold colScan at h
    split at h
    · cases h
    · next J' hJ' =>
      have ih := colScan_length hJ'
      split at h
      · cases h; exact ih
      · split at h
        · next hlt => cases h; simp; omega
        · cases h

theorem attempt_sound {W L' E' : Matrix (Fin s) (Fin v) ℚ} {d γ cap : ℕ}
    (h : attempt W d γ cap = some (L', E')) :
    W = L' + E' ∧ L'.rank ≤ cap ∧ (∀ i, hammingNorm (E'.row i) ≤ d) ∧
      (∀ j, hammingNorm (E'.col j) ≤ γ) := by
  unfold attempt at h
  split at h
  · cases h
  · next J hJ =>
    split at h
    · cases h
    · next B hB =>
      split at h
      · cases h
      · next X hX =>
        split at h
        · next hok =>
          cases h
          simp only [sparseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
          refine ⟨(add_sub_cancel _ _).symm, ?_, hok.1, hok.2⟩
          exact (rank_mul_le_right X B).trans ((rank_le_height B).trans (colScan_length hJ))
        · cases h

theorem attemptBoth_sound {W L' E' : Matrix (Fin s) (Fin v) ℚ} {d γ cap : ℕ}
    (h : attemptBoth W d γ cap = some (L', E')) :
    W = L' + E' ∧ L'.rank ≤ cap ∧ (∀ i, hammingNorm (E'.row i) ≤ d) ∧
      (∀ j, hammingNorm (E'.col j) ≤ γ) := by
  unfold attemptBoth at h
  split at h
  · next LE hLE => cases h; exact attempt_sound hLE
  · obtain ⟨⟨L₀, E₀⟩, hLE, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨hW, hr, hrow, hcol⟩ := attempt_sound hLE
    refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
    · rw [← transpose_add, ← hW, transpose_transpose]
    · rw [rank_transpose]; exact hr
    · rw [row_transpose]; exact hcol i
    · rw [col_transpose]; exact hrow j

/-! ### Completeness in a favourable orientation -/

section Complete
variable {W L E : Matrix (Fin s) (Fin v) ℚ} {d γ : ℕ}

theorem colsOf_range (L : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) :
    (colsOf L J).mulVecLin.range = span ℚ (Set.range (colsOf L J).col) := by
  rw [range_mulVecLin]

theorem colsOf_col_le (L : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) :
    span ℚ (Set.range (colsOf L J).col) ≤ span ℚ (Set.range L.col) :=
  span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨J.get k, rfl⟩)

theorem indep_length_le {L : Matrix (Fin s) (Fin v) ℚ} {J : List (Fin v)}
    (hi : LinearIndependent ℚ (colsOf L J).col) : J.length ≤ L.rank := by
  have h1 := finrank_span_eq_card hi
  rw [Fintype.card_fin] at h1
  rw [← h1, L.rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (colsOf_col_le L J)

/-- A fitting guarantee turns the search into an exact membership test. -/
theorem fitSearch_isSome_iff {m t : ℕ} {M A : Matrix (Fin m) (Fin t) ℚ} {f b : Fin m → ℚ} {u : ℕ}
    (G : FitGuarantee M f u A b) : (fitSearch M f u).isSome ↔ ∃ x, A *ᵥ x = b := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    exact ⟨y, (G.correct y).mp (fitSearch_pass hy)⟩
  · rintro ⟨x, hx⟩
    rw [fitSearch_complete ((G.correct x).mpr hx) (G.outside x hx)]
    rfl

theorem fitSearch_get {m t : ℕ} {M A : Matrix (Fin m) (Fin t) ℚ} {f b : Fin m → ℚ} {u : ℕ}
    (G : FitGuarantee M f u A b) (h : (fitSearch M f u).isSome) :
    A *ᵥ (fitSearch M f u).get h = b :=
  (G.correct _).mp (fitSearch_pass (Option.some_get h).symm)

/-- The first fit for a listed independent set of true columns. -/
theorem col_fit_list (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    {J : List (Fin v)} (hi : LinearIndependent ℚ (colsOf L J).col) (j : Fin v) :
    FitGuarantee (colsOf W J) (W.col j) (γ * (J.length + 1)) (colsOf L J) (L.col j) := by
  classical
  let S (k : Fin v) := univ.filter fun i => E i k ≠ 0
  let I := (j :: J).toFinset.biUnion S
  have hI : I.card ≤ γ * (J.length + 1) := by
    rw [mul_comm]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ (fun k => (S k).card) γ
      (fun k _ => he k)).trans (Nat.mul_le_mul_right γ ?_))
    exact (List.toFinset_card_le _).trans (by simp)
  have clean (i : Fin s) (h : i ∉ I) (k : Fin v) (hk : k ∈ j :: J) : W i k = L i k := by
    have hz : E i k = 0 := by
      by_contra hn
      exact h (mem_biUnion.mpr ⟨k, List.mem_toFinset.mpr hk, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
    rw [hW, Matrix.add_apply, hz, add_zero]
  have hle : 2 * (γ * (J.length + 1)) ≤ 2 * γ * (L.rank + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (indep_length_le hi) 1)
  refine fit_on_clean_rows (U := span ℚ (Set.range L.col))
    (fun x hx hn => lt_of_le_of_lt hle (hd x hx hn)) (mulVec_injective_iff.mpr hi)
    ?_ (subset_span (Set.mem_range_self j)) I hI ?_ ?_
  · rw [colsOf_range]; exact colsOf_col_le L J
  · intro i h
    funext k
    exact clean i h _ (List.mem_cons_of_mem _ (List.get_mem _ _))
  · exact fun i h => clean i h j List.mem_cons_self

theorem mem_range_mulVecLin_iff' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∃ x, A *ᵥ x = b) ↔ b ∈ A.mulVecLin.range := by
  simp [LinearMap.mem_range]

theorem colsOf_cons_col (L : Matrix (Fin s) (Fin v) ℚ) (j : Fin v) (J : List (Fin v)) :
    (colsOf L (j :: J)).col = (Fin.cons (L.col j) (colsOf L J).col : Fin (J.length + 1) → _) := by
  funext k
  refine Fin.cases rfl (fun k => rfl) k

/-- The scan selects independent true columns spanning every scanned column, never
exceeding a cap at least the true rank. -/
theorem colScan_spec (hW : W = L + E) (he : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    {cap : ℕ} (hcap : L.rank ≤ cap) :
    ∀ js : List (Fin v), ∃ J, colScan W γ cap js = some J ∧
      LinearIndependent ℚ (colsOf L J).col ∧
      ∀ j ∈ js, L.col j ∈ span ℚ (Set.range (colsOf L J).col)
  | [] => by
    have : IsEmpty (Fin ([] : List (Fin v)).length) := by simp only [List.length_nil]; infer_instance
    exact ⟨[], rfl, linearIndependent_empty_type, by simp⟩
  | j :: js => by
    obtain ⟨J, hJ, hi, hspan⟩ := colScan_spec hW he hd hcap js
    have htest := fitSearch_isSome_iff (col_fit_list hW he hd hi j)
    rw [mem_range_mulVecLin_iff', colsOf_range] at htest
    by_cases hin : L.col j ∈ span ℚ (Set.range (colsOf L J).col)
    · refine ⟨J, ?_, hi, ?_⟩
      · simp only [colScan, hJ, htest.mpr hin, ite_true]
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hin
        · exact hspan k hk
    · have hi' : LinearIndependent ℚ (colsOf L (j :: J)).col := by
        rw [colsOf_cons_col, linearIndependent_finCons]
        exact ⟨hi, hin⟩
      have hlen := indep_length_le hi'
      simp only [List.length_cons] at hlen
      refine ⟨j :: J, ?_, hi', ?_⟩
      · have hf : (fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).isSome = false := by
          simpa using mt htest.mp hin
        simp only [colScan, hJ, hf, Bool.false_eq_true, ite_false,
          show J.length < cap by omega, ite_true]
      · have hsub : span ℚ (Set.range (colsOf L J).col) ≤
            span ℚ (Set.range (colsOf L (j :: J)).col) := by
          apply span_mono
          rintro _ ⟨k, rfl⟩
          exact ⟨k.succ, rfl⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact subset_span ⟨⟨0, by simp⟩, rfl⟩
        · exact hsub (hspan k hk)

/-- **Completeness.** In a favourable orientation, at any cap at least the true rank,
the attempt returns exactly the true decomposition. -/
theorem attempt_complete (hW : W = L + E) (her : ∀ i, hammingNorm (E.row i) ≤ d)
    (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (L.rank + 1)))
    {cap : ℕ} (hcap : L.rank ≤ cap) :
    attempt W d γ cap = some (L, E) := by
  classical
  obtain ⟨J, hJ, hi, hspan⟩ := colScan_spec hW hec hcol hcap (List.finRange v)
  have G (j : Fin v) := col_fit_list hW hec hcol hi j
  have hall (j : Fin v) : (fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).isSome := by
    rw [fitSearch_isSome_iff (G j), mem_range_mulVecLin_iff', colsOf_range]
    exact hspan j (List.mem_finRange j)
  set B : Matrix (Fin J.length) (Fin v) ℚ :=
    Matrix.of fun k j => ((fitSearch (colsOf W J) (W.col j) (γ * (J.length + 1))).get (hall j)) k
  have hcoords : coords W γ J = some B := by rw [coords, dite_eq_left hall]
  have hBcol (j : Fin v) : colsOf L J *ᵥ B.col j = L.col j := fitSearch_get (G j) (hall j)
  have hfact : L = colsOf L J * B := by
    ext i j
    exact (congrFun (hBcol j) i).symm
  have hunit (k : Fin J.length) : B.col (J.get k) = Pi.single k 1 := by
    apply mulVec_injective_iff.mpr hi
    rw [hBcol, mulVec_single_one]
    rfl
  -- the row space of `B` is that of `L`
  have hrowB : span ℚ (Set.range B.row) = span ℚ (Set.range L.row) := by
    have hle : span ℚ (Set.range L.row) ≤ span ℚ (Set.range B.row) := by
      rw [← col_transpose B, ← range_mulVecLin]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(colsOf L J).row i, ?_⟩
      rw [mulVecLin_apply, mulVec_transpose]
      exact congrArg (fun A : Matrix (Fin s) (Fin v) ℚ => A.row i) hfact.symm
    symm
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← col_transpose B, ← col_transpose L, ← rank_eq_finrank_span_cols,
      ← rank_eq_finrank_span_cols, rank_transpose, rank_transpose]
    exact (rank_le_height B).trans (indep_length_le hi)
  -- the row fits
  have hrange : Bᵀ.mulVecLin.range = span ℚ (Set.range L.row) := by
    rw [range_mulVecLin, col_transpose, hrowB]
  have hinj : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    funext k
    have hk := congrFun hxy (J.get k)
    change B.col (J.get k) ⬝ᵥ x = B.col (J.get k) ⬝ᵥ y at hk
    simpa only [hunit k, single_dotProduct, one_mul] using hk
  have R (i : Fin s) : FitGuarantee Bᵀ (W i) d Bᵀ (L i) := by
    refine fit_on_clean_rows hrow hinj hrange.le (subset_span (Set.mem_range_self i))
      (univ.filter fun j => E i j ≠ 0) (her i) (fun _ _ => rfl) ?_
    intro j hj
    have hz : E i j = 0 := by simpa using hj
    change W i j = L i j
    rw [hW, Matrix.add_apply, hz, add_zero]
  have hrows (i : Fin s) : (fitSearch Bᵀ (W i) d).isSome := by
    rw [fitSearch_isSome_iff (R i), mem_range_mulVecLin_iff', hrange]
    exact subset_span (Set.mem_range_self i)
  set X : Matrix (Fin s) (Fin J.length) ℚ := Matrix.of fun i => (fitSearch Bᵀ (W i) d).get (hrows i)
  have hrowfits : rowFits W d B = some X := by
    rw [rowFits, dite_eq_left hrows]
  have hXB : X * B = L := by
    ext i j
    have h := fitSearch_get (R i) (hrows i)
    rw [mulVec_transpose] at h
    exact congrFun h j
  have hE : W - X * B = E := by rw [hXB, hW, add_sub_cancel_left]
  have hok : sparseOK (W - X * B) d γ = true := by
    rw [hE]
    simp only [sparseOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨her, hec⟩
  unfold attempt
  rw [hJ]
  simp only
  rw [hcoords]
  simp only
  rw [hrowfits]
  simp only
  rw [ite_eq_left hok, hE, hXB]

end Complete

/-! ### The theorem -/

theorem findSome?_range_le {α : Type*} {F : ℕ → Option α} {r : ℕ} :
    ∀ {n : ℕ}, r < n → (F r).isSome →
      ∃ c ≤ r, (List.range n).findSome? F = F c ∧ (F c).isSome
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hF => by
    rw [List.range_succ, List.findSome?_append]
    by_cases hr : r < n
    · obtain ⟨c, hc, heq, hs⟩ := findSome?_range_le hr hF
      refine ⟨c, hc, ?_, hs⟩
      rw [heq]
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      rw [ha]; rfl
    · have hrn : r = n := by omega
      subst hrn
      cases hfs : (List.range r).findSome? F with
      | none =>
        refine ⟨r, le_rfl, ?_, hF⟩
        simp
      | some a =>
        obtain ⟨c, hc, hca⟩ := List.exists_of_findSome?_eq_some hfs
        refine ⟨c, (List.mem_range.mp hc).le, ?_, by rw [hca]; rfl⟩
        rw [hca]; rfl

/-- **Theorem 8 (implicit recovery), the algorithm.** Under the hypotheses of the theorem,
`recover W d γ` returns exactly `(L, E)`. -/
theorem recover_correct {W L E : Matrix (Fin s) (Fin v) ℚ} {d γ r : ℕ}
    (hW : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1)))) :
    recover W d γ = (L, E) := by
  unfold recover
  by_cases h0 : d = 0 ∨ γ = 0
  · rw [ite_eq_left h0]
    have hE : E = 0 := by
      rcases h0 with rfl | rfl
      · ext i j
        have := hammingNorm_eq_zero.mp (Nat.le_zero.mp (her i))
        exact congrFun this j
      · ext i j
        have := hammingNorm_eq_zero.mp (Nat.le_zero.mp (hec j))
        exact congrFun this i
    rw [hW, hE, add_zero]
  rw [ite_eq_right h0]
  -- success at the true cap
  have hsucc : (attemptBoth W d γ r).isSome := by
    unfold attemptBoth
    rcases hd with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
    · rw [attempt_complete hW her hec hrow (hr ▸ hcol) hr.le]
      rfl
    · cases h : attempt W d γ r with
      | some LE => rfl
      | none =>
        have hWt : Wᵀ = Lᵀ + Eᵀ := by rw [hW, transpose_add]
        have hrt : Lᵀ.rank = r := (rank_transpose L).trans hr
        have := attempt_complete (d := γ) (γ := d) hWt
          (fun i => by rw [row_transpose]; exact hec i)
          (fun j => by rw [col_transpose]; exact her j)
          (by rw [row_transpose]; exact hcol)
          (by rw [col_transpose, hrt]; exact hrow) hrt.le
        simp only [this, Option.map_some, transpose_transpose]
        rfl
  have hrle : r < min s v + 1 := by
    have h1 := rank_le_height L
    have h2 := rank_le_width L
    rw [hr] at h1 h2
    omega
  obtain ⟨c, hc, heq, hs⟩ := findSome?_range_le (F := fun cap => attemptBoth W d γ cap) hrle hsucc
  rw [heq]
  obtain ⟨⟨L', E'⟩, hLE⟩ := Option.isSome_iff_exists.mp hs
  rw [hLE, Option.getD_some]
  obtain ⟨hW', hr', hrow', hcol'⟩ := attemptBoth_sound hLE
  obtain ⟨h1, h2⟩ := global_uniqueness hW hr her hec hd hW' (hr'.trans hc) hrow' hcol'
  rw [h1, h2]

end ThresholdCounting.Recover
