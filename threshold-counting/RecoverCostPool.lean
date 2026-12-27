module

public import RecoverCostSolve
public import FitPool
public import RecoverFit

@[expose] public section

/-!
# The instrumented pool extraction (`predictorBasis`, `extractPredictors`, `poolList`)

Index sets are stored as duplicate-free lists. A Gram determinant is computed from a stored
table by expansion. The extraction loop runs at most `2u+1` rounds and stops at the first
empty round, so at most `m+1` rounds are performed even when `u` is large in binary.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

variable {m t : ℕ}

/-! ### Gram determinants of listed rows -/

/-- The stored Gram table of the rows listed by `L`. -/
def cgramTable (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) :
    Counted (Fin L.length → Fin L.length → ℚ) :=
  cmat fun k l => csum (fun c : Fin t => do
    tick (2 * L.length + 2 * (m * t))
    cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t)

/-- The Gram determinant of the rows listed by `L`. -/
def cgramDet (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) : Counted ℚ := do
  let G ← cgramTable M L
  cdet (L.length * L.length) L.length G

/-- The listed rows, reindexed. -/
def listEquiv (L : List (Fin m)) (hL : L.Nodup) : Fin L.length ≃ {y // y ∈ L.toFinset} :=
  (List.Nodup.getEquiv L hL).trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)

lemma cgramDet_val (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) (hL : L.Nodup) :
    (cgramDet M L).val = predictorGram M L.toFinset := by
  rw [predictorGram, ← det_submatrix_equiv_self (listEquiv L hL)]
  simp only [cgramDet, bind_val]
  refine (cdet_val _ _ _).trans ?_
  congr 1
  ext k l
  simp only [cgramTable, cmat_val, csum_val, bind_val, cmul_val, list_sum_finRange, submatrix_apply,
    Matrix.mul_apply, transpose_apply, id]
  rfl

lemma gramList_fits {M : Matrix (Fin m) (Fin t) ℚ} {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (L : List (Fin m)) (k l : Fin L.length) :
    Fits ((cgramTable M L).val k l) (gramBits t e) := by
  simp only [cgramTable, cmat_val]
  have := csum_fits (fun c : Fin t => do
      tick (2 * L.length + 2 * (m * t))
      cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t) (s := 2 * e)
    (fun c _ => by simpa [two_mul] using (hM _ c).mul (hM _ c))
  simpa [gramBits] using this

lemma cgramDet_fits {M : Matrix (Fin m) (Fin t) ℚ} {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (L : List (Fin m)) : Fits (cgramDet M L).val (detBits L.length (gramBits t e)) := by
  simp only [cgramDet, bind_val]
  exact cdet_fits _ _ _ (gramList_fits hM L)

/-- Explicit bound for one Gram determinant of at most `t+1` rows. -/
abbrev gramDetB (m t e G : ℕ) : ℕ :=
  (t + 1) * ((t + 1) * (sumB t (2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (2 * e) + 1) + 1) +
  (t + 2) ^ (t + 2) * ((t + 1) * (t + 1) + 3 * detOver (t + 1) (gramBits t e))

lemma cgramDet_cost {M : Matrix (Fin m) (Fin t) ℚ} {e G : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (heG : e ≤ G) (L : List (Fin m)) (hn : L.length ≤ t + 1) :
    (cgramDet M L).cost ≤ gramDetB m t e G := by
  have h1 : (cgramTable M L).cost ≤ L.length * (L.length * (sumB t (2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (2 * e) + 1) + 1) := cmat_cost _
    (c := sumB t (2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (2 * e)) (fun k l => by
      have := csum_cost (fun c : Fin t => do
          tick (2 * L.length + 2 * (m * t))
          cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t)
        (c := 2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (s := 2 * e)
        (fun c _ => by
          simp only [bind_cost, tick_cost, cmul_cost]
          have := opCost_le' (hM (L.get k) c) (hM (L.get l) c) heG heG
          omega)
        (fun c _ => by simpa [two_mul] using (hM _ c).mul (hM _ c))
      simpa using this)
  have h2 := cdet_cost (L.length * L.length) (n0 := t + 1) L.length (cgramTable M L).val
    (gramList_fits hM L) hn
  have h3 : (L.length + 1) ^ (L.length + 1) ≤ (t + 2) ^ (t + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : L.length * L.length ≤ (t + 1) * (t + 1) := Nat.mul_le_mul hn hn
  simp only [cgramDet, bind_cost, gramDetB]
  have h5 : L.length * (L.length * (sumB t (2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (2 * e) + 1) + 1)
      ≤ (t + 1) * ((t + 1) * (sumB t (2 * (t + 1) + 2 * (m * t) + (4 * G + 5) ^ 2) (2 * e) + 1) + 1) := by
    gcongr
  have h6 : (L.length + 1) ^ (L.length + 1) * (L.length * L.length + 3 * detOver (t + 1) (gramBits t e))
      ≤ (t + 2) ^ (t + 2) * ((t + 1) * (t + 1) + 3 * detOver (t + 1) (gramBits t e)) := by
    gcongr
  omega

/-! ### The basis scan -/

/-- Membership in a stored list, one cell per comparison. -/
def cmem (i : Fin m) (L : List (Fin m)) : Counted Bool := ⟨decide (i ∈ L), L.length + 1⟩

/-- The counted `predictorBasis`, returning a duplicate-free list. -/
def cbasis (M : Matrix (Fin m) (Fin t) ℚ) : List (Fin m) → Counted (List (Fin m))
  | [] => pure []
  | i :: is => do
    let L ← cbasis M is
    let b ← cmem i L
    let L' := if b then L else i :: L
    let g ← cgramDet M L'
    let z ← cisZero g
    pure (if z then L else L')

theorem cbasis_spec (M : Matrix (Fin m) (Fin t) ℚ) :
    ∀ is : List (Fin m), (cbasis M is).val.Nodup ∧ (cbasis M is).val.toFinset = predictorBasis M is
  | [] => by simp [cbasis, predictorBasis]
  | i :: is => by
    obtain ⟨hnd, heq⟩ := cbasis_spec M is
    have hL' : (if decide (i ∈ (cbasis M is).val) = true then (cbasis M is).val
        else i :: (cbasis M is).val).Nodup ∧
        (if decide (i ∈ (cbasis M is).val) = true then (cbasis M is).val
        else i :: (cbasis M is).val).toFinset = insert i (predictorBasis M is) := by
      by_cases hi : i ∈ (cbasis M is).val
      · simp only [hi, decide_true, ite_true]
        refine ⟨hnd, ?_⟩
        rw [← heq, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hi)]
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨List.nodup_cons.mpr ⟨hi, hnd⟩, by rw [List.toFinset_cons, heq]⟩
    have key : (cisZero (cgramDet M (if decide (i ∈ (cbasis M is).val) = true then (cbasis M is).val
        else i :: (cbasis M is).val)).val).val =
        decide (predictorGram M (insert i (predictorBasis M is)) = 0) := by
      rw [cisZero_val, cgramDet_val M _ hL'.1, hL'.2]
    rw [cbasis, predictorBasis]
    simp only [bind_val, pure_val, cmem]
    simp only [key]
    by_cases hz : predictorGram M (insert i (predictorBasis M is)) = 0
    · simp only [hz, decide_true, ite_true, ne_eq, not_true_eq_false, ite_false]
      exact ⟨hnd, heq⟩
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true,
        ite_true]
      exact hL'

lemma cbasis_val (M : Matrix (Fin m) (Fin t) ℚ) (is : List (Fin m)) :
    (cbasis M is).val.toFinset = predictorBasis M is := (cbasis_spec M is).2

lemma cbasis_nodup (M : Matrix (Fin m) (Fin t) ℚ) (is : List (Fin m)) :
    (cbasis M is).val.Nodup := (cbasis_spec M is).1

/-- An independent set of predictors has at most `t` members. -/
lemma predictorBasis_card_le (M : Matrix (Fin m) (Fin t) ℚ) (is : List (Fin m)) :
    (predictorBasis M is).card ≤ t := by
  have hind := (predictorBasis_spec M is).2.1
  have h := (show LinearIndependent ℚ (fun i : predictorBasis M is => M.row i.val) from hind).fintype_card_le_finrank
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using h

lemma cbasis_length (M : Matrix (Fin m) (Fin t) ℚ) (is : List (Fin m)) :
    (cbasis M is).val.length ≤ t := by
  rw [← List.toFinset_card_of_nodup (cbasis_nodup M is), cbasis_val]
  exact predictorBasis_card_le M is

lemma cbasis_sub (M : Matrix (Fin m) (Fin t) ℚ) (is : List (Fin m)) :
    ∀ i ∈ (cbasis M is).val, i ∈ is := by
  intro i hi
  have := (predictorBasis_spec M is).1 i
  rw [← cbasis_val] at this
  exact this (List.mem_toFinset.mpr hi)

/-- Explicit bound for one step of the basis scan. -/
abbrev basisStepB (m t e G : ℕ) : ℕ := t + 1 + gramDetB m t e G + (4 * G + 5) ^ 2

theorem cbasis_cost (M : Matrix (Fin m) (Fin t) ℚ) {e G : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (heG : e ≤ G) (hG : detBits (t + 1) (gramBits t e) ≤ G) :
    ∀ is : List (Fin m), (cbasis M is).cost ≤ is.length * basisStepB m t e G
  | [] => by simp [cbasis]
  | i :: is => by
    have ih := cbasis_cost M hM heG hG is
    have hlen := cbasis_length M is
    set L := (cbasis M is).val
    have hL' : (if decide (i ∈ L) = true then L else i :: L).length ≤ t + 1 := by
      split
      · omega
      · simp only [List.length_cons]; omega
    have hg := cgramDet_cost hM heG _ hL'
    have hgf := cgramDet_fits hM (if decide (i ∈ L) = true then L else i :: L)
    have hz : opCost (cgramDet M (if decide (i ∈ L) = true then L else i :: L)).val 0 ≤
        (4 * G + 5) ^ 2 :=
      opCost_le' hgf Fits.zero ((detBits_mono hL' le_rfl).trans hG) (Nat.zero_le _)
    simp only [cbasis, bind_cost, cisZero_cost, pure_cost, cmem, List.length_cons, basisStepB]
    rw [← show L = (cbasis M is).val from rfl] at *
    simp only [basisStepB] at ih
    nlinarith

/-! ### The extraction loop -/

/-- Remove the listed indices, one membership test per item. -/
def cfilterOut (is L : List (Fin m)) : Counted (List (Fin m)) :=
  ⟨is.filter fun i => decide (i ∉ L), is.length * (L.length + 1)⟩

/-- The counted `extractPredictors`. Each round decrements the binary round counter. -/
def cextract (M : Matrix (Fin m) (Fin t) ℚ) : ℕ → List (Fin m) → Counted (List (Fin m))
  | 0, _ => pure []
  | n + 1, is => do
    let _ ← cnat (· - ·) (n + 1) 1
    let L ← cbasis M is
    tick 1
    if L = [] then pure [] else do
      let rest ← cfilterOut is L
      let P ← cextract M n rest
      tick L.length
      pure (L ++ P)

theorem cextract_spec (M : Matrix (Fin m) (Fin t) ℚ) :
    ∀ (n : ℕ) (is : List (Fin m)), (cextract M n is).val.Nodup ∧
      (∀ i ∈ (cextract M n is).val, i ∈ is) ∧
      (cextract M n is).val.toFinset = extractPredictors M n is
  | 0, is => by simp [cextract, extractPredictors]
  | n + 1, is => by
    have hb := cbasis_val M is
    have hnd := cbasis_nodup M is
    have hsub := cbasis_sub M is
    rw [cextract, extractPredictors]
    simp only [bind_val, tick]
    by_cases hL : (cbasis M is).val = []
    · have hS : predictorBasis M is = ∅ := by rw [← hb, hL]; rfl
      simp only [hL, ite_true, hS, pure_val]
      simp
    · have hS : predictorBasis M is ≠ ∅ := by
        rw [← hb]; intro h; exact hL (List.toFinset_eq_empty_iff _ |>.mp h)
      simp only [hL, ite_false, hS, bind_val, pure_val, cfilterOut]
      obtain ⟨h1, h2, h3⟩ := cextract_spec M n (is.filter fun i => decide (i ∉ (cbasis M is).val))
      have hfilt : (is.filter fun i => decide (i ∉ (cbasis M is).val)) =
          is.filter fun i => decide (i ∉ predictorBasis M is) := by
        apply List.filter_congr
        intro i _
        rw [← hb]
        simp only [List.mem_toFinset]
      refine ⟨?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hnd, h1, ?_⟩
        intro a ha b hb' hab
        subst hab
        have := (List.mem_filter.mp (h2 a hb')).2
        simp only [decide_eq_true_eq] at this
        exact this ha
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hsub i hi
        · exact (List.mem_filter.mp (h2 i hi)).1
      · rw [List.toFinset_append, hb, h3, hfilt]

lemma cextract_length_le (M : Matrix (Fin m) (Fin t) ℚ) (n : ℕ) (is : List (Fin m)) :
    (cextract M n is).val.length ≤ m := by
  have := (cextract_spec M n is).1.length_le_card
  simpa using this

/-- Explicit bound for one extraction round on at most `m` listed indices. -/
abbrev roundB (m t e G : ℕ) : ℕ := (4 * G + 5) ^ 2 + m * basisStepB m t e G + 1 + m * (t + 1) + t

theorem cextract_cost (M : Matrix (Fin m) (Fin t) ℚ) {e G : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (heG : e ≤ G) (hG : detBits (t + 1) (gramBits t e) ≤ G) :
    ∀ (n : ℕ) (is : List (Fin m)), is.length ≤ m → n ≤ 2 ^ G →
      (cextract M n is).cost ≤ (is.length + 1) * roundB m t e G
  | 0, is, _, _ => by simp [cextract]
  | n + 1, is, hlen, hn => by
    have hb := cbasis_cost M hM heG hG is
    have hbl := cbasis_length M is
    have hop : opCost ((n + 1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
      opCost_nat_le hn (Nat.one_le_two_pow)
    simp only [cextract, bind_cost, cnat_cost, tick_cost]
    have hb' : (cbasis M is).cost ≤ m * basisStepB m t e G :=
      hb.trans (Nat.mul_le_mul_right _ hlen)
    have hR : (4 * G + 5) ^ 2 + m * basisStepB m t e G + 1 + m * (t + 1) + t = roundB m t e G := rfl
    have hdist : (is.length + 1) * roundB m t e G = is.length * roundB m t e G + roundB m t e G := by
      ring
    by_cases hL : (cbasis M is).val = []
    · simp only [hL, ite_true, pure_cost]
      omega
    · simp only [hL, ite_false, bind_cost, pure_cost, tick_cost, cfilterOut]
      set L := (cbasis M is).val
      set rest := is.filter fun i => decide (i ∉ L)
      have hrest : rest.length < is.length := by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hL
        have hai : a ∈ is := cbasis_sub M is a ha
        have : rest.length + 1 ≤ is.length := by
          exact (List.length_filter_lt_length_iff_exists (p := fun i => decide (i ∉ L))
            (l := is)).mpr ⟨a, hai, by simp [ha]⟩
        omega
      have ih := cextract_cost M hM heG hG n rest (by omega) (by omega)
      have hfo : is.length * (L.length + 1) ≤ m * (t + 1) := Nat.mul_le_mul hlen (by omega)
      have hih : (rest.length + 1) * roundB m t e G ≤ is.length * roundB m t e G :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-! ### The retained pool -/

/-- Keep the listed indices, one membership test per item. -/
def cfilterIn (is P : List (Fin m)) : Counted (List (Fin m)) :=
  ⟨is.filter fun i => decide (i ∈ P), is.length * (P.length + 1)⟩

/-- The counted `poolList A u`: the extraction with `2u+1` rounds, then the indices in order. -/
def cpoolList (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : Counted (List (Fin m)) := do
  let u2 ← cnat (· * ·) 2 u
  let n ← cnat (· + ·) u2 1
  let P ← cextract A n (List.finRange m)
  cfilterIn (List.finRange m) P

theorem cpoolList_val (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) :
    (cpoolList A u).val = poolList A u := by
  simp only [cpoolList, bind_val, cnat_val, cfilterIn, poolList, retainedPool]
  apply List.filter_congr
  intro i _
  have h := (cextract_spec A (2 * u + 1) (List.finRange m)).2.2
  simp only [← h, List.mem_toFinset]

/-- Explicit bound for the pool. -/
abbrev poolB (m t e G : ℕ) : ℕ := 2 * (4 * G + 5) ^ 2 + (m + 1) * roundB m t e G + m * (m + 1)

theorem cpoolList_cost (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) {e G : ℕ}
    (hM : ∀ i k, Fits (A i k) e) (heG : e ≤ G) (hG : detBits (t + 1) (gramBits t e) ≤ G)
    (hu : scalarBits u + 1 ≤ G) :
    (cpoolList A u).cost ≤ poolB m t e G := by
  have hub : u + 1 ≤ 2 ^ scalarBits (u : ℚ) := by
    have := scalarBits_bound (u : ℚ)
    simpa using this
  have h2u : 2 * u + 1 ≤ 2 ^ G := by
    have : 2 ^ (scalarBits (u : ℚ) + 1) ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) hu
    rw [pow_succ] at this
    omega
  have h1 : opCost ((2 : ℕ) : ℚ) ((u : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by have : 2 ^ 1 ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) (by omega)
                      simpa using this) (by omega)
  have h2 : opCost ((2 * u : ℕ) : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
    opCost_nat_le (by omega) Nat.one_le_two_pow
  have h3 := cextract_cost A hM heG hG (2 * u + 1) (List.finRange m) (by simp) h2u
  have h4 := cextract_length_le A (2 * u + 1) (List.finRange m)
  simp only [cpoolList, bind_cost, cnat_cost, cnat_val, cfilterIn, List.length_finRange, poolB]
  simp only [List.length_finRange] at h3
  have h5 : m * ((cextract A (2 * u + 1) (List.finRange m)).val.length + 1) ≤ m * (m + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma poolList_length_le (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : (poolList A u).length ≤ m := by
  rw [poolList]; exact (List.length_filter_le _ _).trans (by simp)

end ThresholdCounting.Recover
