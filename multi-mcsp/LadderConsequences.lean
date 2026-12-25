module

public import Counting
public import TwistedLadder
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace Multi.LadderConsequences
open Finset Classical Multi.ParityEdges Multi.QueryTail Multi.TwistedLadder

/-! ### 1. Small-table output counting (`small-table` in Paper.typ) -/

/-- Number of `(scalar truth table on u inputs, v budget bits)` outputs whose scalar
    table has circuit cost at most `s` is at most `2^v * (s + 1) * (u + s) * (3 * (u + s)^2)^s`. -/
theorem small_table_count (u v s : ℕ) (hu : 1 ≤ u)
    (S : Finset (Table (Fin (u - 1)) × (Fin v → Bool)))
    (hS : ∀ p ∈ S, Fits {p.1} s) :
    S.card ≤ 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s := by
  let A : Finset (Table (Fin (u - 1))) := S.image Prod.fst
  have hsub : S ⊆ A ×ˢ (univ : Finset (Fin v → Bool)) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_univ _⟩
  have hcard_prod : S.card ≤ A.card * 2 ^ v := by
    have h1 := card_le_card hsub
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  have hA_real : ∀ f ∈ A, Fits {f} s := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
    exact hS p hp
  have hsingle := Multi.Counting.single A s hA_real
  have hu_eq : Fintype.card (Fin (u - 1)) + 1 = u := by
    rw [Fintype.card_fin]
    omega
  have hA_bound : A.card ≤ (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s := by
    refine hsingle.trans ?_
    calc
      ∑ j ∈ range (s + 1),
          (Fintype.card (Fin (u - 1)) + 1 + j) *
            (3 * (Fintype.card (Fin (u - 1)) + 1 + j) ^ 2) ^ j / j.factorial
          ≤ ∑ _j ∈ range (s + 1), (u + s) * (3 * (u + s) ^ 2) ^ s := by
            apply sum_le_sum
            intro j hj
            have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [hu_eq]
            refine (Nat.div_le_self _ _).trans ?_
            have h1 : u + j ≤ u + s := Nat.add_le_add_left hjs u
            have h2 : 3 * (u + j) ^ 2 ≤ 3 * (u + s) ^ 2 := by
              exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h1 2)
            have hbase : 1 ≤ 3 * (u + s) ^ 2 := by nlinarith
            have h3 : (3 * (u + j) ^ 2) ^ j ≤ (3 * (u + s) ^ 2) ^ s :=
              (Nat.pow_le_pow_left h2 j).trans (Nat.pow_le_pow_right hbase hjs)
            exact Nat.mul_le_mul h1 h3
      _ = (s + 1) * ((u + s) * (3 * (u + s) ^ 2) ^ s) := by
            rw [sum_const, card_range, smul_eq_mul]
      _ = (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s := by ring
  calc
    S.card ≤ A.card * 2 ^ v := hcard_prod
    _ ≤ ((s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s) * 2 ^ v := Nat.mul_le_mul_right _ hA_bound
    _ = 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s := by ring

theorem card_row_eq (u : ℕ) (hu : 1 ≤ u) :
    Fintype.card (Bool × Finset (Fin (u - 1))) = 2 ^ u := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
  conv_rhs => rw [show u = (u - 1) + 1 by omega, pow_succ']

/-- Canonical encoding of a `u`-input scalar truth table and `v` budget bits
    as a bit string of length `2^u + v`. -/
def encodeScalarOutput {u : ℕ} (hu : 1 ≤ u) (v : ℕ)
    (p : Table (Fin (u - 1)) × (Fin v → Bool)) : List Bool :=
  let e : (Bool × Finset (Fin (u - 1))) ≃ Fin (2 ^ u) :=
    Fintype.equivFinOfCardEq (card_row_eq u hu)
  List.ofFn (fun i : Fin (2 ^ u) => decide (p.1 (e.symm i).1 (e.symm i).2)) ++
    List.ofFn p.2

theorem encodeScalarOutput_length {u : ℕ} (hu : 1 ≤ u) (v : ℕ)
    (p : Table (Fin (u - 1)) × (Fin v → Bool)) :
    (encodeScalarOutput hu v p).length = 2 ^ u + v := by
  simp [encodeScalarOutput]

theorem encodeScalarOutput_injective {u : ℕ} (hu : 1 ≤ u) (v : ℕ) :
    Function.Injective (encodeScalarOutput hu v) := by
  intro p q h
  unfold encodeScalarOutput at h
  have hlen : (List.ofFn (fun i : Fin (2 ^ u) =>
      decide (p.1 ((Fintype.equivFinOfCardEq (card_row_eq u hu)).symm i).1
                  ((Fintype.equivFinOfCardEq (card_row_eq u hu)).symm i).2))).length =
    (List.ofFn (fun i : Fin (2 ^ u) =>
      decide (q.1 ((Fintype.equivFinOfCardEq (card_row_eq u hu)).symm i).1
                  ((Fintype.equivFinOfCardEq (card_row_eq u hu)).symm i).2))).length := by
    simp
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  have hf1 := List.ofFn_injective h1
  have hf2 := List.ofFn_injective h2
  apply Prod.ext
  · funext b R
    have hi := congrFun hf1 (Fintype.equivFinOfCardEq (card_row_eq u hu) (b, R))
    simp only [Equiv.symm_apply_apply] at hi
    exact propext (decide_eq_decide.mp hi)
  · exact hf2

/-- An encoded output bit-string `y` represents a `u`-input scalar table of cost `≤ s`
    together with `v` budget bits. -/
def HasSmallScalarCost {u : ℕ} (hu : 1 ≤ u) (v s : ℕ) (y : List Bool) : Prop :=
  ∃ p : Table (Fin (u - 1)) × (Fin v → Bool), Fits {p.1} s ∧ encodeScalarOutput hu v p = y

/-- Encoded bit-string form of `small_table_count`. -/
theorem small_encoded_output_count (u v s : ℕ) (hu : 1 ≤ u)
    (S : Finset (List Bool)) (hS : ∀ y ∈ S, HasSmallScalarCost hu v s y) :
    S.card ≤ 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s := by
  let P : Finset (Table (Fin (u - 1)) × (Fin v → Bool)) :=
    univ.filter fun p => Fits {p.1} s ∧ encodeScalarOutput hu v p ∈ S
  have hsub : S ⊆ P.image (encodeScalarOutput hu v) := by
    intro y hy
    obtain ⟨p, hfit, rfl⟩ := hS y hy
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hfit, hy⟩, rfl⟩
  calc
    S.card ≤ (P.image (encodeScalarOutput hu v)).card := card_le_card hsub
    _ ≤ P.card := card_image_le
    _ ≤ 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s :=
      small_table_count u v s hu P fun p hp => (mem_filter.mp hp).2.1

/-! ### 2. Single-output budget lower bound and randomized coin averaging -/

private lemma bias_rhs_nonneg {b p K M : ℕ} (hb : 0 < b) (hp : 1 ≤ p) (hpb : p ≤ b)
    (hK : 1 ≤ K) (hM : 1 ≤ M) :
    0 ≤ (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / b := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hKR : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hMR : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hpbR : (p : ℝ) ≤ b := Nat.cast_le.mpr hpb
  have harg : (1 : ℝ) ≤ 2 * K * b / p := by
    rw [le_div_iff₀ hpR]
    nlinarith
  have hlog1 : 0 ≤ Real.logb 2 (2 * K * b / p) :=
    Real.logb_nonneg (by norm_num) harg
  have hlog2 : 0 ≤ Real.logb 2 M :=
    Real.logb_nonneg (by norm_num) hMR
  positivity

private lemma adaptive_query_bias_le_KM {b : ℕ} (hb : 0 < b) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ b)
    (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (ts : List (QueryTree b p)) (hts_ne : ts ≠ []) (hts_len : ts.length ≤ M)
    (S : Finset (List Bool)) (hS_card : S.card ≤ K) :
    let rs := ts.map compileTree
    |prob false (accepted rs S) - prob true (accepted rs S)| ≤
      (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / b := by
  intro rs
  by_cases hS : S.Nonempty
  · have hbias := adaptive_query_bias hb p hp hpb ts hts_ne S hS
    refine hbias.trans ?_
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hSK : (S.card : ℝ) ≤ K := Nat.cast_le.mpr hS_card
    have hlen_pos : (0 : ℝ) < ts.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hts_ne)
    have hlen_le : (ts.length : ℝ) ≤ M := Nat.cast_le.mpr hts_len
    have hlogK : Real.logb 2 (2 * S.card * b / p) ≤ Real.logb 2 (2 * K * b / p) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      gcongr
    have hlogM : Real.logb 2 ts.length ≤ Real.logb 2 M :=
      Real.logb_le_logb_of_le (by norm_num) hlen_pos hlen_le
    apply div_le_div_of_nonneg_right _ hbR.le
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hacc : accepted rs ∅ = ∅ := by
      ext x; simp [accepted]
    rw [hacc]
    simp only [prob, inter_empty, card_empty, Nat.cast_zero, zero_div, sub_self, abs_zero]
    exact bias_rhs_nonneg hb hp hpb hK hM

/-- Single-output budget lower bound (`Paper.typ`, "Single-output budgets"):
    if an adaptive depth-`p` OR-query reduction outputs a `u`-input scalar table and `v` budget
    bits (`M = 2^u + v`), and no odd switch lands in a set `S` of outputs with scalar cost `≤ s`,
    then the fraction of even switches landing in `S` is at most
    `(16 p log₂(2 K b / p) + 9 p + 8 log₂ M) / b` where `K = 2^v (s+1)(u+s)(3(u+s)^2)^s`. -/
theorem adaptive_budget_fraction_lower {b : ℕ} (hb : 0 < b) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ b)
    (u v s : ℕ) (hu : 1 ≤ u)
    (ts : List (QueryTree b p)) (hts : ts.length = 2 ^ u + v)
    (S : Finset (List Bool)) (hS_small : ∀ y ∈ S, HasSmallScalarCost hu v s y)
    (hodd : prob true (accepted (ts.map compileTree) S) = 0) :
    let K : ℕ := 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s
    let M : ℕ := 2 ^ u + v
    prob false (accepted (ts.map compileTree) S) ≤
      (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / b := by
  intro K M
  have hK : 1 ≤ K := by
    dsimp only [K]
    have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
    have h2 : 1 ≤ s + 1 := Nat.succ_pos s
    have h3 : 1 ≤ u + s := by omega
    have h4 : 1 ≤ (3 * (u + s) ^ 2) ^ s := Nat.one_le_pow s _ (by nlinarith)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hM : 1 ≤ M := by
    dsimp only [M]
    have : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
    omega
  have hts_ne : ts ≠ [] := by
    intro h
    rw [h, List.length_nil] at hts
    omega
  have hS_card : S.card ≤ K := small_encoded_output_count u v s hu S hS_small
  have hbias := adaptive_query_bias_le_KM hb p hp hpb K M hK hM ts hts_ne (le_of_eq hts) S hS_card
  dsimp only at hbias
  have hprob_nn : 0 ≤ prob false (accepted (ts.map compileTree) S) := by
    unfold prob; positivity
  rw [hodd, sub_zero, abs_of_nonneg hprob_nn] at hbias
  exact hbias

/-- Twisted-ladder corollary of `adaptive_budget_fraction_lower` using `EdgeORTree`
    (combining `small_encoded_output_count` with `TwistedLadder.theorem12_adaptive_ladder_bias`). -/
theorem ladder_budget_fraction_lower (P : TwistedLadder.Params) (p : ℕ)
    (hp : 1 ≤ p) (hpb : p ≤ P.b) (u v s : ℕ) (hu : 1 ≤ u)
    (ts : List (TwistedLadder.EdgeORTree P p)) (hts : ts.length = 2 ^ u + v)
    (S : Finset (List Bool)) (hS_small : ∀ y ∈ S, HasSmallScalarCost hu v s y)
    (hodd : prob true (univ.filter fun x =>
      (ts.map fun t => TwistedLadder.evalEdgeORTree P t x) ∈ S) = 0) :
    let K : ℕ := 2 ^ v * (s + 1) * (u + s) * (3 * (u + s) ^ 2) ^ s
    let M : ℕ := 2 ^ u + v
    prob false (univ.filter fun x =>
      (ts.map fun t => TwistedLadder.evalEdgeORTree P t x) ∈ S) ≤
      (16 * p * Real.logb 2 (2 * K * P.b / p) + 9 * p + 8 * Real.logb 2 M) / P.b := by
  intro K M
  let qts : List (QueryTree P.b p) := ts.map (TwistedLadder.compileEdgeORTree P)
  have hqts_len : qts.length = 2 ^ u + v := by simp [qts, hts]
  have hAeq : accepted (qts.map compileTree) S =
      univ.filter fun x => (ts.map fun t => TwistedLadder.evalEdgeORTree P t x) ∈ S := by
    ext x
    simp only [accepted, mem_filter, mem_univ, true_and, output_compileTree]
    simp [qts, Function.comp_def, TwistedLadder.evalTree_compileEdgeORTree]
  rw [← hAeq] at hodd ⊢
  exact adaptive_budget_fraction_lower P.b_pos p hp hpb u v s hu qts hqts_len S hS_small hodd

/-- Success probability of an acceptance set `A ⊆ Cube b` on uniform switches `x ∈ {0, 1}^b`,
    where even switches (`parity x = false`) should be accepted and odd switches rejected. -/
def switchSuccessProb {b : ℕ} (A : Finset (Cube b)) : ℝ :=
  (((side b false ∩ A).card : ℝ) + ((side b true \ A).card : ℝ)) / (2 : ℝ) ^ b

theorem switchSuccessProb_eq {b : ℕ} (hb : 0 < b) (A : Finset (Cube b)) :
    switchSuccessProb A = 1 / 2 + (prob false A - prob true A) / 2 := by
  unfold switchSuccessProb prob
  have hcardF : ((side b false).card : ℝ) = (2 : ℝ) ^ (b - 1) := by
    exact_mod_cast side_card hb false
  have hcardT : ((side b true).card : ℝ) = (2 : ℝ) ^ (b - 1) := by
    exact_mod_cast side_card hb true
  have htwo : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hsdiff : ((side b true \ A).card : ℝ) =
      ((side b true).card : ℝ) - ((side b true ∩ A).card : ℝ) := by
    have hnat : (side b true \ A).card + (side b true ∩ A).card = (side b true).card :=
      card_sdiff_add_card_inter (side b true) A
    have hreal : ((side b true \ A).card : ℝ) + ((side b true ∩ A).card : ℝ) =
        ((side b true).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hpos : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
  rw [hsdiff, hcardF, hcardT, htwo]
  field_simp
  ring

/-- Deterministic single-seed advantage bound on uniform switches. -/
theorem adaptive_deterministic_advantage {b : ℕ} (hb : 0 < b) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ b)
    (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (ts : List (QueryTree b p)) (hts_ne : ts ≠ []) (hts_len : ts.length ≤ M)
    (S : Finset (List Bool)) (hS_card : S.card ≤ K) :
    switchSuccessProb (accepted (ts.map compileTree) S) ≤
      1 / 2 + (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / (2 * b) := by
  rw [switchSuccessProb_eq hb]
  have hbias := adaptive_query_bias_le_KM hb p hp hpb K M hK hM ts hts_ne hts_len S hS_card
  have hle : prob false (accepted (ts.map compileTree) S) -
      prob true (accepted (ts.map compileTree) S) ≤
      (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / b :=
    (le_abs_self _).trans hbias
  have hdiv : (prob false (accepted (ts.map compileTree) S) -
      prob true (accepted (ts.map compileTree) S)) / 2 ≤
      (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / (2 * b) := by
    have := div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)
    simpa [div_div, mul_comm] using this
  linarith

/-- Randomized coin averaging (`Paper.typ`, "Single-output budgets"):
    for any probability distribution over deterministic seeds `ω ∈ seeds`, if every seed's
    adaptive depth-`p` reduction has `1 ≤ length ≤ M` and accepted set of size `≤ K`, then
    the overall success probability on uniform switches `x ∈ {0, 1}^b` is at most
    `1/2 + (16 p log₂(2 K b / p) + 9 p + 8 log₂ M) / (2 b)`. -/
theorem adaptive_randomized_advantage {b : ℕ} (hb : 0 < b) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ b)
    {Ω : Type*} (seeds : Finset Ω) (w : Ω → ℝ)
    (hw_nonneg : ∀ ω ∈ seeds, 0 ≤ w ω) (hw_sum : ∑ ω ∈ seeds, w ω = 1)
    (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (ts : Ω → List (QueryTree b p)) (S : Ω → Finset (List Bool))
    (hts_ne : ∀ ω ∈ seeds, ts ω ≠ []) (hts_len : ∀ ω ∈ seeds, (ts ω).length ≤ M)
    (hS_card : ∀ ω ∈ seeds, (S ω).card ≤ K) :
    ∑ ω ∈ seeds, w ω * switchSuccessProb (accepted ((ts ω).map compileTree) (S ω)) ≤
      1 / 2 + (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / (2 * b) := by
  let B : ℝ :=
    1 / 2 + (16 * p * Real.logb 2 (2 * K * b / p) + 9 * p + 8 * Real.logb 2 M) / (2 * b)
  calc
    ∑ ω ∈ seeds, w ω * switchSuccessProb (accepted ((ts ω).map compileTree) (S ω))
        ≤ ∑ ω ∈ seeds, w ω * B := by
          apply sum_le_sum
          intro ω hω
          exact mul_le_mul_of_nonneg_left
            (adaptive_deterministic_advantage hb p hp hpb K M hK hM
              (ts ω) (hts_ne ω hω) (hts_len ω hω) (S ω) (hS_card ω hω))
            (hw_nonneg ω hω)
    _ = (∑ ω ∈ seeds, w ω) * B := by rw [← sum_mul]
    _ = B := by rw [hw_sum, one_mul]

/-! ### 3. Finite-field hitting list (`Paper.typ`, "Uniform consequence") -/

private lemma poly_sum_X_pow_coeff {F : Type*} [Semiring F] (b m : ℕ) :
    (∑ j : Fin b, (Polynomial.X : Polynomial F) ^ (j : ℕ)).coeff m =
      if m < b then 1 else 0 := by
  change (Polynomial.lcoeff F m) (∑ j : Fin b, (Polynomial.X : Polynomial F) ^ (j : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hne
      have : m ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  · apply Finset.sum_eq_zero
    intro j _
    have : m ≠ (j : ℕ) := by omega
    simp [this]

private lemma poly_subset_coeff {F : Type*} [Semiring F] {b : ℕ}
    (I : Finset (Fin b)) (a : I → F) (m : ℕ) :
    (∑ i : I, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ ((i : Fin b) : ℕ)).coeff m =
      if h : ∃ hi : m < b, (⟨m, hi⟩ : Fin b) ∈ I then a ⟨⟨m, h.1⟩, h.2⟩ else 0 := by
  change (Polynomial.lcoeff F m)
      (∑ i : I, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ ((i : Fin b) : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with h
  · obtain ⟨hm, hmem⟩ := h
    rw [Finset.sum_eq_single ⟨⟨m, hm⟩, hmem⟩]
    · simp
    · intro i _ hne
      have : m ≠ ((i : Fin b) : ℕ) := fun heq => hne (Subtype.ext (Fin.ext heq.symm))
      simp [this]
    · intro h'; exact absurd (mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro i _
    have : m ≠ ((i : Fin b) : ℕ) := by
      intro heq
      apply h
      refine ⟨heq ▸ i.1.isLt, ?_⟩
      convert i.2
    simp [this]

/-- Finite-field hitting list (`Paper.typ`, "Uniform consequence"):
    In any finite field `F` of characteristic 2 with `b * 2^(k + 1) < |F|` and `k < b`,
    for every subset `I` of at most `k` coordinates, every target assignment on `I`, and
    every target parity `par : ZMod 2`, there exist `z : F` and a `ZMod 2`-linear form
    `lam : F →ₗ[ZMod 2] ZMod 2` such that `lam (z^i) = target i` for all `i ∈ I` and
    `∑ i : Fin b, lam (z^i) = par`. -/
theorem gf2_hitting_list {b k : ℕ} (hk : k < b)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : b * 2 ^ (k + 1) < Fintype.card F)
    (I : Finset (Fin b)) (hI : I.card ≤ k)
    (target : Fin b → ZMod 2) (par : ZMod 2) :
    ∃ (z : F) (lam : F →ₗ[ZMod 2] ZMod 2),
      (∀ i ∈ I, lam (z ^ (i : ℕ)) = target i) ∧
      (∑ i : Fin b, lam (z ^ (i : ℕ)) = par) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- For each coefficient vector `c : Option I → ZMod 2`, form the corresponding polynomial over `F`.
  let P : (Option I → ZMod 2) → Polynomial F := fun c =>
    Polynomial.C (algebraMap (ZMod 2) F (c none)) *
      (∑ j : Fin b, Polynomial.X ^ (j : ℕ)) +
    ∑ i : I, Polynomial.C (algebraMap (ZMod 2) F (c (some i))) *
      Polynomial.X ^ ((i : Fin b) : ℕ)
  -- Every nonzero `c` yields a nonzero polynomial `P c`.
  have hP_ne : ∀ c : Option I → ZMod 2, c ≠ 0 → P c ≠ 0 := by
    intro c hc hzero
    by_cases hnone : c none ≠ 0
    · -- Since `I.card ≤ k < b`, pick `j ∉ I`.
      have hne_univ : I ≠ univ := by
        intro h
        have hcI : I.card = b := by rw [h, card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, _, hj⟩ : ∃ j ∈ (univ : Finset (Fin b)), j ∉ I := by
        by_contra! hall
        exact hne_univ (Subset.antisymm (subset_univ I) hall)
      have hcoeff : (P c).coeff (j : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
      dsimp only [P] at hcoeff
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, poly_sum_X_pow_coeff,
        poly_subset_coeff] at hcoeff
      simp only [j.isLt, ↓reduceIte, mul_one, exists_true_left, Fin.eta, hj, ↓reduceDIte,
        add_zero] at hcoeff
      have hinj := (algebraMap (ZMod 2) F).injective
      have : c none = 0 := hinj (by simpa [map_zero] using hcoeff)
      exact hnone this
    · push Not at hnone
      have hex : ∃ i : I, c (some i) ≠ 0 := by
        by_contra! hall
        apply hc
        funext x
        cases x with
        | none => exact hnone
        | some i => exact hall i
      obtain ⟨i, hi⟩ := hex
      have hcoeff : (P c).coeff ((i : Fin b) : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
      dsimp only [P] at hcoeff
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hnone, map_zero, zero_mul, zero_add,
        poly_subset_coeff] at hcoeff
      have hexI : ∃ hlt : ((i : Fin b) : ℕ) < b, (⟨((i : Fin b) : ℕ), hlt⟩ : Fin b) ∈ I :=
        ⟨i.1.isLt, i.2⟩
      rw [dite_eq_left hexI] at hcoeff
      have hinj := (algebraMap (ZMod 2) F).injective
      have : c (some i) = 0 := hinj (by simpa [map_zero] using hcoeff)
      exact hi this
  -- Every `P c` has `natDegree < b`, hence at most `b` roots in `F`.
  have hP_roots : ∀ c : Option I → ZMod 2, c ≠ 0 →
      (univ.filter fun z : F => (P c).eval z = 0).card ≤ b := by
    intro c hc
    have hne := hP_ne c hc
    have hdeg_le : (P c).natDegree ≤ b - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hmb : ¬ (m < b) := by omega
      dsimp only [P]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, poly_sum_X_pow_coeff, poly_subset_coeff]
      simp [hmb]
    have hsub : (univ.filter fun z : F => (P c).eval z = 0) ⊆ (P c).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact (mem_filter.mp hz).2
    calc
      (univ.filter fun z : F => (P c).eval z = 0).card
          ≤ (P c).roots.toFinset.card := card_le_card hsub
      _ ≤ (P c).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P c).natDegree := Polynomial.card_roots' (P c)
      _ ≤ b := hdeg_le.trans (Nat.sub_le b 1)
  -- Union bound over all nonzero `c : Option I → ZMod 2`.
  let bad : Finset F :=
    (univ.filter fun c : Option I → ZMod 2 => c ≠ 0).biUnion fun c =>
      univ.filter fun z : F => (P c).eval z = 0
  have hbad_lt : bad.card < (univ : Finset F).card := by
    have hcard_c : (univ.filter fun c : Option I → ZMod 2 => c ≠ 0).card ≤ 2 ^ (k + 1) := by
      calc
        (univ.filter fun c : Option I → ZMod 2 => c ≠ 0).card
            ≤ (univ : Finset (Option I → ZMod 2)).card := card_filter_le _ _
        _ = 2 ^ (I.card + 1) := by
              rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_option, Fintype.card_coe]
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hI 1)
    calc
      bad.card ≤ ∑ c ∈ univ.filter fun c : Option I → ZMod 2 => c ≠ 0,
            (univ.filter fun z : F => (P c).eval z = 0).card := card_biUnion_le
      _ ≤ ∑ _c ∈ univ.filter fun c : Option I → ZMod 2 => c ≠ 0, b :=
            sum_le_sum fun c hc => hP_roots c (mem_filter.mp hc).2
      _ = (univ.filter fun c : Option I → ZMod 2 => c ≠ 0).card * b := by
            rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ (k + 1) * b := Nat.mul_le_mul_right b hcard_c
      _ = b * 2 ^ (k + 1) := Nat.mul_comm _ _
      _ < Fintype.card F := hcard
      _ = (univ : Finset F).card := (card_univ).symm
  -- Pick `z ∉ bad`.
  have hne_univ : bad ≠ univ := fun h => by rw [h] at hbad_lt; exact lt_irrefl _ hbad_lt
  obtain ⟨z, _, hz⟩ : ∃ z ∈ (univ : Finset F), z ∉ bad := by
    by_contra! hall
    exact hne_univ (Subset.antisymm (subset_univ bad) hall)
  have hz_eval : ∀ c : Option I → ZMod 2, c ≠ 0 → (P c).eval z ≠ 0 := by
    intro c hc hev
    apply hz
    exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, hev⟩⟩
  -- The evaluation vectors `v : Option I → F` are `ZMod 2`-linearly independent.
  let v : Option I → F := fun x =>
    match x with
    | none => ∑ j : Fin b, z ^ (j : ℕ)
    | some i => z ^ ((i : Fin b) : ℕ)
  have hv_lin : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    by_contra hx
    have hne : c ≠ 0 := fun h0 => hx (by simp [h0])
    apply hz_eval c hne
    have hsum : ∑ y : Option I, c y • v y = (P c).eval z := by
      rw [Fintype.sum_option]
      dsimp only [v]
      simp only [Algebra.smul_def]
      change (algebraMap (ZMod 2) F) (c none) * ∑ j : Fin b, z ^ (j : ℕ) +
          ∑ i : I, (algebraMap (ZMod 2) F) (c (some i)) * z ^ ((i : Fin b) : ℕ) =
        Polynomial.evalRingHom z (P c)
      dsimp only [P]
      simp only [map_add, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [← hsum, hc]
  -- Construct a `ZMod 2`-linear functional `lam : F →ₗ[ZMod 2] ZMod 2` taking the exact target values.
  let w : Option I → ZMod 2 := fun x =>
    match x with
    | none => par
    | some i => target i.1
  let S : Submodule (ZMod 2) F := Submodule.span (ZMod 2) (Set.range v)
  let bS : Module.Basis (Option I) (ZMod 2) S := Module.Basis.span hv_lin
  let f₀ : S →ₗ[ZMod 2] ZMod 2 := bS.constr (ZMod 2) w
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let lam : F →ₗ[ZMod 2] ZMod 2 := f₀.comp (Submodule.projectionOnto S T hT)
  have hlam_v : ∀ x : Option I, lam (v x) = w x := by
    intro x
    have hmem : v x ∈ S := Submodule.subset_span ⟨x, rfl⟩
    change f₀ (Submodule.projectionOnto S T hT (v x)) = w x
    rw [Submodule.projectionOnto_apply_left hT ⟨v x, hmem⟩]
    have hbx : (⟨v x, hmem⟩ : S) = bS x := (Module.Basis.span_apply hv_lin x).symm
    rw [hbx]
    exact bS.constr_basis (ZMod 2) w x
  refine ⟨z, lam, ?_, ?_⟩
  · intro i hi
    exact hlam_v (some ⟨i, hi⟩)
  · rw [← map_sum]
    exact hlam_v none

#check small_table_count
#check small_encoded_output_count
#check adaptive_budget_fraction_lower
#check ladder_budget_fraction_lower
#check adaptive_deterministic_advantage
#check adaptive_randomized_advantage
#check gf2_hitting_list
#print axioms small_table_count
#print axioms small_encoded_output_count
#print axioms adaptive_budget_fraction_lower
#print axioms ladder_budget_fraction_lower
#print axioms adaptive_deterministic_advantage
#print axioms adaptive_randomized_advantage
#print axioms gf2_hitting_list
end Multi.LadderConsequences
