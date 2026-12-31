module

public import RecoverCostSolve
public import FitPool
public import RecoverFit

@[expose] public section

/-!
# The instrumented pool extraction (`predictorBasis`, `extractPredictors`, `poolList`)

Index sets are stored as duplicate-free lists. Test the stored Gram table by charged
row elimination. The extraction loop runs at most `2u+1` rounds and stops at the first
empty round, so at most `m+1` rounds are performed even when `u` is large in binary.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

variable {m t : ℕ}

/-! ### Independence of listed rows -/

/-- The stored Gram table of the rows listed by `L`. Each summand pays
for constructing and visiting one column index, as well as both pairs of reads. -/
def cgramTable (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) :
    Counted (Fin L.length → Fin L.length → ℚ) :=
  cmat fun k l => csum (fun c : Fin t => do
    tick (2 * L.length + 2 * (m * t) + indexStep t)
    cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t)

/-- Test the stored Gram table by elimination, including the branch on the result. -/
noncomputable def cgramIndependent (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) : Counted Bool := do
  let G ← cgramTable M L
  let ok ← crowIndependent G
  tick 1
  pure ok

/-- The listed rows, reindexed. -/
def listEquiv (L : List (Fin m)) (hL : L.Nodup) : Fin L.length ≃ {y // y ∈ L.toFinset} :=
  (List.Nodup.getEquiv L hL).trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)

lemma cgramIndependent_val (M : Matrix (Fin m) (Fin t) ℚ) (L : List (Fin m)) (hL : L.Nodup) :
    (cgramIndependent M L).val = true ↔ predictorGram M L.toFinset ≠ 0 := by
  let G : Matrix (Fin L.length) (Fin L.length) ℚ := (cgramTable M L).val
  have heq : G.det = predictorGram M L.toFinset := by
    rw [predictorGram, ← det_submatrix_equiv_self (listEquiv L hL)]
    congr 1
    ext k l
    simp only [G, cgramTable, cmat_val, csum_val, bind_val, cmul_val, list_sum_finRange,
      submatrix_apply, Matrix.mul_apply, transpose_apply, id]
    rfl
  rw [← heq]
  exact rowTest_iff G

lemma gramList_fits {M : Matrix (Fin m) (Fin t) ℚ} {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (L : List (Fin m)) (k l : Fin L.length) :
    Fits ((cgramTable M L).val k l) (gramBits t e) := by
  simp only [cgramTable, cmat_val]
  have := csum_fits (fun c : Fin t => do
      tick (2 * L.length + 2 * (m * t) + indexStep t)
      cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t) (s := 2 * e)
    (fun c _ => by simpa [two_mul] using (hM _ c).mul (hM _ c))
  simpa [gramBits] using this

/-- Charge for the Gram table, the full independence scan and the branch. -/
abbrev gramTestB (m t e : ℕ) : ℕ :=
  (t + 1) * ((t + 1) * (sumB t (2 * (t + 1) + 2 * (m * t) + indexStep t + (4 * e + 5) ^ 2) (2 * e) + 1) + 1) +
  (rejectCost (gramBits t e) (t + 1) (t + 1) + 1)

lemma cgramIndependent_cost {M : Matrix (Fin m) (Fin t) ℚ} {e : ℕ} (hM : ∀ i k, Fits (M i k) e)
    (L : List (Fin m)) (hn : L.length ≤ t + 1) :
    (cgramIndependent M L).cost ≤ gramTestB m t e := by
  have h1 : (cgramTable M L).cost ≤ L.length * (L.length * (sumB t (2 * (t + 1) + 2 * (m * t) + indexStep t + (4 * e + 5) ^ 2) (2 * e) + 1) + 1) := cmat_cost _
    (c := sumB t (2 * (t + 1) + 2 * (m * t) + indexStep t + (4 * e + 5) ^ 2) (2 * e)) (fun k l => by
      have := csum_cost (fun c : Fin t => do
          tick (2 * L.length + 2 * (m * t) + indexStep t)
          cmul (M (L.get k) c) (M (L.get l) c)) (List.finRange t)
        (c := 2 * (t + 1) + 2 * (m * t) + indexStep t + (4 * e + 5) ^ 2) (s := 2 * e)
        (fun c _ => by
          simp only [bind_cost, tick_cost, cmul_cost]
          have := opCost_le' (hM (L.get k) c) (hM (L.get l) c) le_rfl le_rfl
          omega)
        (fun c _ => by simpa [two_mul] using (hM _ c).mul (hM _ c))
      simpa using this)
  have h2 := (crowIndependent_cost (cgramTable M L).val (gramList_fits hM L)).trans
    (rejectCost_mono le_rfl hn hn)
  simp only [cgramIndependent, bind_cost, tick_cost, pure_cost, Nat.add_zero, gramTestB]
  refine Nat.add_le_add (h1.trans ?_) (Nat.add_le_add_right h2 1)
  gcongr

/-- Even a failed extension costs only polynomially many bits, without the search multiplier. -/
theorem cgramIndependent_polynomial {M : Matrix (Fin m) (Fin t) ℚ} {e : ℕ}
    (hM : ∀ i k, Fits (M i k) e) (L : List (Fin m)) (hn : L.length ≤ t + 1) :
    (cgramIndependent M L).cost ≤ (gramBits t e + (t+1) + (t+1) + 2 + m + e)^160 := by
  set T := gramBits t e + (t+1) + (t+1) + 2 + m + e
  have ht : 2 ≤ T := by omega
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 m 1 0 := ⟨by simpa using (show m ≤ T by omega)⟩
  have : Pw T 1 e 1 0 := ⟨by simpa using (show e ≤ T by omega)⟩
  have : Pw T 1 t 1 0 := ⟨by simpa using (show t ≤ T by omega)⟩
  have : Pw T 1 (rejectCost (gramBits t e) (t+1) (t+1)) 155 0 := ⟨by
    rw [one_pow, mul_one]
    exact rejectCost_square_poly (by omega)⟩
  refine (cgramIndependent_cost hM L hn).trans ?_
  have : Pw T 1 (indexStep t) 11 0 := ⟨by
    rw [one_pow, mul_one]
    unfold indexStep
    exact Pw.bound1 T _ ht (by decide)⟩
  unfold gramTestB
  exact Pw.bound1 T _ ht (by decide)

#print axioms cgramIndependent_val
#print axioms cgramIndependent_polynomial

/-! ### The basis scan -/

/-- Each comparison reads a stored index. Reserve a visit to the input and
space for its possible insertion in the output, even for a failed test. -/
abbrev memberB (m k : ℕ) := k * (1 + (4 * m + 5)^2) + 2

lemma memberB_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : memberB m a ≤ memberB m b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl

def cmem (i : Fin m) (L : List (Fin m)) : Counted Bool := ⟨decide (i ∈ L), memberB m L.length⟩

/-- The counted `predictorBasis`, returning a duplicate-free list. -/
noncomputable def cbasis (M : Matrix (Fin m) (Fin t) ℚ) : List (Fin m) → Counted (List (Fin m))
  | [] => pure []
  | i :: is => do
    let L ← cbasis M is
    let b ← cmem i L
    let L' := if b then L else i :: L
    let ok ← cgramIndependent M L'
    pure (if ok then L' else L)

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
    have key := cgramIndependent_val M _ hL'.1
    rw [hL'.2] at key
    rw [cbasis, predictorBasis]
    simp only [bind_val, pure_val, cmem, key]
    split
    · exact hL'
    · exact ⟨hnd, heq⟩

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
abbrev basisStepB (m t e : ℕ) : ℕ := memberB m t + gramTestB m t e

theorem cbasis_cost (M : Matrix (Fin m) (Fin t) ℚ) {e : ℕ} (hM : ∀ i k, Fits (M i k) e) :
    ∀ is : List (Fin m), (cbasis M is).cost ≤ is.length * basisStepB m t e
  | [] => by simp [cbasis]
  | i :: is => by
    have ih := cbasis_cost M hM is
    have hlen := cbasis_length M is
    set L := (cbasis M is).val
    have hL' : (if decide (i ∈ L) = true then L else i :: L).length ≤ t + 1 := by
      split
      · omega
      · simp only [List.length_cons]; omega
    have hm := memberB_mono m hlen
    have hg := cgramIndependent_cost hM _ hL'
    simp only [cbasis, bind_cost, pure_cost, cmem, List.length_cons, basisStepB]
    rw [← show L = (cbasis M is).val from rfl] at *
    simp only [basisStepB] at ih
    nlinarith

/-! ### The extraction loop -/

/-- Remove the listed indices, one membership test per item. -/
def cfilterOut (is L : List (Fin m)) : Counted (List (Fin m)) :=
  ⟨is.filter fun i => decide (i ∉ L), is.length * memberB m L.length⟩

/-- The counted `extractPredictors`. Each round decrements the binary round counter. -/
noncomputable def cextract (M : Matrix (Fin m) (Fin t) ℚ) : ℕ → List (Fin m) → Counted (List (Fin m))
  | 0, _ => pure []
  | n + 1, is => do
    let _ ← cnat (· - ·) (n + 1) 1
    let L ← cbasis M is
    tick 1
    if L = [] then pure [] else do
      let rest ← cfilterOut is L
      let P ← cextract M n rest
      tick (2 * L.length)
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
abbrev roundB (m t e G : ℕ) : ℕ := (4 * G + 5) ^ 2 + m * basisStepB m t e + 1 + m * memberB m t + 2 * t

theorem cextract_cost (M : Matrix (Fin m) (Fin t) ℚ) {e G : ℕ} (hM : ∀ i k, Fits (M i k) e) :
    ∀ (n : ℕ) (is : List (Fin m)), is.length ≤ m → n ≤ 2 ^ G →
      (cextract M n is).cost ≤ (is.length + 1) * roundB m t e G
  | 0, is, _, _ => by simp [cextract]
  | n + 1, is, hlen, hn => by
    have hb := cbasis_cost M hM is
    have hbl := cbasis_length M is
    have hop : opCost ((n + 1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
      opCost_nat_le hn (Nat.one_le_two_pow)
    simp only [cextract, bind_cost, cnat_cost, tick_cost]
    have hb' : (cbasis M is).cost ≤ m * basisStepB m t e :=
      hb.trans (Nat.mul_le_mul_right _ hlen)
    have hR : (4 * G + 5) ^ 2 + m * basisStepB m t e + 1 + m * memberB m t + 2 * t = roundB m t e G := rfl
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
      have ih := cextract_cost (G := G) M hM n rest (by omega) (by omega)
      have hfo : is.length * memberB m L.length ≤ m * memberB m t :=
        Nat.mul_le_mul hlen (memberB_mono m hbl)
      have hih : (rest.length + 1) * roundB m t e G ≤ is.length * roundB m t e G :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-! ### The retained pool -/

/-- Keep the listed indices, one membership test per item. -/
def cfilterIn (is P : List (Fin m)) : Counted (List (Fin m)) :=
  ⟨is.filter fun i => decide (i ∈ P), is.length * memberB m P.length⟩

/-- The counted `poolList A u`: the extraction with `2u+1` rounds, then the indices in order. -/
noncomputable def cpoolList (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : Counted (List (Fin m)) := do
  let u2 ← cnat (· * ·) 2 u
  let n ← cnat (· + ·) u2 1
  tick (2 * (m * indexStep m))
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
abbrev poolB (m t e G : ℕ) : ℕ := 2 * (4 * G + 5) ^ 2 + 2 * (m * indexStep m) +
  (m + 1) * roundB m t e G + m * memberB m m

theorem cpoolList_cost (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) {e G : ℕ}
    (hM : ∀ i k, Fits (A i k) e)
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
  have h3 := cextract_cost A hM (2 * u + 1) (List.finRange m) (by simp) h2u
  have h4 := cextract_length_le A (2 * u + 1) (List.finRange m)
  simp only [cpoolList, bind_cost, cnat_cost, cnat_val, tick_cost, cfilterIn, List.length_finRange, poolB]
  simp only [List.length_finRange] at h3
  have h5 : m * memberB m (cextract A (2 * u + 1) (List.finRange m)).val.length ≤ m * memberB m m :=
    Nat.mul_le_mul_left _ (memberB_mono m (by omega))
  omega

lemma poolList_length_le (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : (poolList A u).length ≤ m := by
  rw [poolList]; exact (List.length_filter_le _ _).trans (by simp)

end ThresholdCounting.Recover
