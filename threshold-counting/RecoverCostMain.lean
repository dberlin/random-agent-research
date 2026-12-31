module

public import RecoverCostFitPw
public import RecoverMain

@[expose] public section

/-!
# The instrumented recovery algorithm

Counted twins of `colScan`, `coords`, `rowFits`, the final check, `attempt`, `attemptBoth`
and `recover`, with value theorems (`crecover_val`) and generic cost bounds.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

variable {s v : ℕ}

/-! ### Sizes of the fits -/

theorem fitSearch_fits {m t : ℕ} {A : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ} {u e : ℕ}
    (hA : ∀ i k, Fits (A i k) e) (hf : ∀ i, Fits (f i) e) {x : Fin t → ℚ}
    (h : fitSearch A f u = some x) : ∀ k, Fits (x k) (solBits t e) := by
  unfold fitSearch at h
  split at h
  · next ht => subst ht; intro k; exact k.elim0
  · split at h
    · rw [walkPhase_eq] at h
      obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hn
      exact walkCandidate_fits hA hf hr
    · obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
      exact walkCandidate_fits hA hf hi

theorem coords_fits {W : Matrix (Fin s) (Fin v) ℚ} {γ e : ℕ} {J : List (Fin v)}
    (hW : ∀ i j, Fits (W i j) e) {B : Matrix (Fin J.length) (Fin v) ℚ}
    (h : coords W γ J = some B) : ∀ k j, Fits (B k j) (solBits J.length e) := by
  unfold coords at h
  split at h
  · next hall =>
    cases h
    intro k j
    exact fitSearch_fits (fun i k => hW i (J.get k)) (fun i => hW i j)
      (Option.some_get (hall j)).symm k
  · cases h

theorem rowFits_fits {t : ℕ} {W : Matrix (Fin s) (Fin v) ℚ} {d e : ℕ}
    {B : Matrix (Fin t) (Fin v) ℚ} (hW : ∀ i j, Fits (W i j) e) (hB : ∀ k j, Fits (B k j) e)
    {X : Matrix (Fin s) (Fin t) ℚ} (h : rowFits W d B = some X) :
    ∀ i k, Fits (X i k) (solBits t e) := by
  unfold rowFits at h
  split at h
  · next hall =>
    cases h
    intro i k
    exact fitSearch_fits (fun j k => hB k j) (fun j => hW i j) (Option.some_get (hall i)).symm k
  · cases h

/-! ### Small operations -/

/-- A comparison of two natural numbers, charged as one operation. -/
def cnatB (p : ℕ → ℕ → Bool) (a b : ℕ) : Counted Bool := ⟨p a b, opCost a b⟩

@[simp] lemma cnatB_val (p : ℕ → ℕ → Bool) (a b : ℕ) : (cnatB p a b).val = p a b := rfl
@[simp] lemma cnatB_cost (p : ℕ → ℕ → Bool) (a b : ℕ) : (cnatB p a b).cost = opCost a b := rfl

/-- The column budget `γ (t + 1)`. -/
def cbudget (γ t : ℕ) : Counted ℕ := do
  let t1 ← cnat (· + ·) t 1
  cnat (· * ·) γ t1

@[simp] lemma cbudget_val (γ t : ℕ) : (cbudget γ t).val = γ * (t + 1) := rfl

lemma cbudget_cost {γ t Z : ℕ} (hγ : scalarBits (γ : ℚ) ≤ Z) (ht : t + 1 ≤ Z) :
    (cbudget γ t).cost ≤ 2 * (4 * Z + 5) ^ 2 := by
  have h1 : opCost (t : ℚ) ((1 : ℕ) : ℚ) ≤ (4 * Z + 5) ^ 2 :=
    opCost_le' (Fits.natLe (show t ≤ Z by omega)) (Fits.natLe (show 1 ≤ Z by omega)) le_rfl le_rfl
  have h2 : opCost (γ : ℚ) ((t + 1 : ℕ) : ℚ) ≤ (4 * Z + 5) ^ 2 :=
    opCost_le' (Fits.ofBits hγ) (Fits.natLe ht) le_rfl le_rfl
  simp only [cbudget, bind_cost, cnat_cost, cnat_val]
  omega

/-! ### The column scan -/

/-- Materialize the predictor and target tables before fitting. Each selected
column access follows its list index and reads the original input matrix. -/
noncomputable def ccolFit (W : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) (j : Fin v) (u : ℕ) :
    Counted (Option (Fin J.length → ℚ)) := do
  let A ← cmat fun (i : Fin s) (k : Fin J.length) => do
    let l ← cget J k
    tick (s * v)
    pure (W i l)
  let f ← cvec fun i => do
    tick (s * v)
    pure (W i j)
  cfitSearch (Matrix.of A) f u

theorem ccolFit_val (W : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) (j : Fin v) (u : ℕ) :
    (ccolFit W J j u).val = fitSearch (colsOf W J) (W.col j) u := by
  simp only [ccolFit, bind_val, cmat_val, cvec_val, cget_val, pure_val, cfitSearch_val]
  rfl

abbrev colPrep (N : ℕ) := N * (N * (N + N * N + 1) + 1) + N * (N * N + 1)

theorem ccolFit_cost (W : Matrix (Fin s) (Fin v) ℚ) (J : List (Fin v)) (j : Fin v) (u : ℕ)
    {N F : ℕ} (hs : s ≤ N) (hv : v ≤ N) (ht : J.length ≤ N)
    (hf : (cfitSearch (colsOf W J) (W.col j) u).cost ≤ F) :
    (ccolFit W J j u).cost ≤ colPrep N + F := by
  have ha := cmat_cost (fun (i : Fin s) (k : Fin J.length) => do
    let l ← cget J k
    tick (s * v)
    pure (W i l)) (c := N + N * N) (fun i k => by
      simp only [bind_cost, cget_cost, tick_cost, pure_cost, add_zero]
      exact Nat.add_le_add ht (Nat.mul_le_mul hs hv))
  have hb := cvec_cost (fun i => do
    tick (s * v)
    pure (W i j)) (c := N * N) (fun i => by
      simp only [bind_cost, tick_cost, pure_cost, add_zero]
      exact Nat.mul_le_mul hs hv)
  unfold ccolFit
  rw [bind_cost, bind_cost, ← add_assoc]
  apply Nat.add_le_add _ hf
  exact (Nat.add_le_add ha hb).trans (by unfold colPrep; gcongr)

/-- Instrumented `colScan`. -/
noncomputable def ccolScan (W : Matrix (Fin s) (Fin v) ℚ) (γ cap : ℕ) :
    List (Fin v) → Counted (Option (List (Fin v)))
  | [] => pure (some [])
  | j :: js => do
    -- Create and visit this scan cell; reserve one cell for a possible insertion.
    tick 3
    let r ← ccolScan W γ cap js
    match r with
    | none => pure none
    | some J => do
      tick (2 * J.length)
      let u ← cbudget γ J.length
      let o ← ccolFit W J j u
      if o.isSome then pure (some J) else do
        let b ← cnatB (fun a c => decide (a < c)) J.length cap
        pure (if b then some (j :: J) else none)

theorem ccolScan_val (W : Matrix (Fin s) (Fin v) ℚ) (γ cap : ℕ) (js : List (Fin v)) :
    (ccolScan W γ cap js).val = colScan W γ cap js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [ccolScan, colScan, bind_val, ih]
    cases colScan W γ cap js with
    | none => rfl
    | some J =>
      simp only [bind_val, cbudget_val, ccolFit_val]
      split_ifs <;> simp_all

theorem ccolScan_cost (W : Matrix (Fin s) (Fin v) ℚ) (γ cap : ℕ) {Z F : ℕ}
    (hZ : cap + 1 ≤ Z) (hγ : scalarBits (γ : ℚ) ≤ Z)
    (hF : ∀ (J : List (Fin v)) (j : Fin v), J.length ≤ cap →
      (ccolFit W J j (γ * (J.length + 1))).cost ≤ F) (js : List (Fin v)) :
    (ccolScan W γ cap js).cost ≤ js.length * (F + 3 * (4 * Z + 5) ^ 2 + 3 + 2 * Z) := by
  induction js with
  | nil => simp [ccolScan]
  | cons j js ih =>
    simp only [ccolScan, bind_cost, tick_cost, List.length_cons]
    have hv := ccolScan_val W γ cap js
    cases hr : (ccolScan W γ cap js).val with
    | none => simp only [pure_cost]; nlinarith
    | some J =>
      have hJ : J.length ≤ cap := colScan_length (by rw [← hv, hr])
      have h1 := cbudget_cost (γ := γ) (t := J.length) hγ (by omega)
      have h2 := hF J j hJ
      have h3 : opCost (J.length : ℚ) (cap : ℚ) ≤ (4 * Z + 5) ^ 2 :=
        opCost_le' (Fits.natLe (show J.length ≤ Z by omega)) (Fits.natLe (show cap ≤ Z by omega))
          le_rfl le_rfl
      simp only [bind_cost, tick_cost, cbudget_val]
      split
      · simp only [pure_cost]; nlinarith
      · simp only [bind_cost, cnatB_cost, pure_cost]; nlinarith

/-! ### Coordinates and row fits -/

/-- Instrumented `coords`: all `v` fits are computed. -/
noncomputable def ccoords (W : Matrix (Fin s) (Fin v) ℚ) (γ : ℕ) (J : List (Fin v)) :
    Counted (Option (Matrix (Fin J.length) (Fin v) ℚ)) := do
  tick J.length
  let u ← cbudget γ J.length
  let fs ← cvec fun j => ccolFit W J j u
  tick (v * v + v)
  pure (if h : ∀ j, (fs j).isSome then some (Matrix.of fun k j => (fs j).get (h j) k) else none)

theorem allSome_congr {ι : Type} {n : ℕ} (F G : ι → Option (Fin n → ℚ)) (h : F = G)
    [Decidable (∀ j, (F j).isSome)] [Decidable (∀ j, (G j).isSome)] :
    (if h : ∀ j, (F j).isSome then some (Matrix.of fun k j => (F j).get (h j) k) else none) =
      (if h : ∀ j, (G j).isSome then some (Matrix.of fun k j => (G j).get (h j) k) else none) := by
  subst h; congr

theorem allSome_congr' {ι : Type} {n : ℕ} (F G : ι → Option (Fin n → ℚ)) (h : F = G)
    [Decidable (∀ i, (F i).isSome)] [Decidable (∀ i, (G i).isSome)] :
    (if h : ∀ i, (F i).isSome then some (Matrix.of fun i => (F i).get (h i)) else none) =
      (if h : ∀ i, (G i).isSome then some (Matrix.of fun i => (G i).get (h i)) else none) := by
  subst h; congr

theorem ccoords_val (W : Matrix (Fin s) (Fin v) ℚ) (γ : ℕ) (J : List (Fin v)) :
    (ccoords W γ J).val = coords W γ J := by
  simp only [ccoords, coords, bind_val, cvec_val, cbudget_val, pure_val]
  exact allSome_congr (ι := Fin v) _ _ (funext fun j => ccolFit_val _ _ _ _)

theorem ccoords_cost (W : Matrix (Fin s) (Fin v) ℚ) (γ : ℕ) (J : List (Fin v)) {Z F : ℕ}
    (hZ : J.length + 1 ≤ Z) (hγ : scalarBits (γ : ℚ) ≤ Z)
    (hF : ∀ j, (ccolFit W J j (γ * (J.length + 1))).cost ≤ F) :
    (ccoords W γ J).cost ≤ 2 * (4 * Z + 5) ^ 2 + v * (F + 1) + Z + (v * v + v) := by
  have h1 := cbudget_cost (γ := γ) (t := J.length) hγ hZ
  have h2 := cvec_cost (fun j => ccolFit W J j (cbudget γ J.length).val)
    (c := F) (fun j => by rw [cbudget_val]; exact hF j)
  simp only [ccoords, bind_cost, tick_cost, pure_cost]
  omega

/-- Instrumented `rowFits`: all `s` fits are computed. -/
noncomputable def crowFits {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d : ℕ) (B : Matrix (Fin t) (Fin v) ℚ) :
    Counted (Option (Matrix (Fin s) (Fin t) ℚ)) := do
  -- Copy responses before fitting, even if this orientation is rejected.
  tick (s * (v * (s * v + 1)))
  let fs ← cvec fun i => cfitSearch Bᵀ (W i) d
  tick (s * s + s)
  pure (if h : ∀ i, (fs i).isSome then some (Matrix.of fun i => (fs i).get (h i)) else none)

theorem crowFits_val {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d : ℕ) (B : Matrix (Fin t) (Fin v) ℚ) :
    (crowFits W d B).val = rowFits W d B := by
  simp only [crowFits, rowFits, bind_val, cvec_val, pure_val]
  exact allSome_congr' (ι := Fin s) _ _ (funext fun i => cfitSearch_val _ _ _)

theorem crowFits_cost {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d : ℕ) (B : Matrix (Fin t) (Fin v) ℚ)
    {F : ℕ} (hF : ∀ i, (cfitSearch Bᵀ (W i) d).cost ≤ F) :
    (crowFits W d B).cost ≤ s * (v * (s * v + 1)) + (s * (F + 1) + (s * s + s)) := by
  have := cvec_cost (fun i => cfitSearch Bᵀ (W i) d) hF
  simp only [crowFits, bind_cost, tick_cost, pure_cost]
  omega

/-! ### The final check -/

/-- Instrumented final check: residual rows, the proposed parts, and both sparsity counts. -/
def ccheck {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) (B : Matrix (Fin t) (Fin v) ℚ)
    (X : Matrix (Fin s) (Fin t) ℚ) :
    Counted (Option (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ)) := do
  -- Materialize the rows of W and X used by the residual solver.
  tick (s * (v * (s * v + 1) + t * (s * t + 1)))
  let R ← cvec fun i => cresidual Bᵀ (W i) (X i)
  -- One read of R per negation; one each of W and E per subtraction.
  tick (3 * (s * v) * (s * v))
  let E ← cmat fun i j => cneg (R i j)
  let L ← cmat fun i j => csub (W i j) (E i j)
  let rows ← cvec fun i => do
    let h ← chamming (s * v) (E i)
    cnatB (fun a b => decide (a ≤ b)) h d
  tick (s * s)
  let cols ← cvec fun j => do
    let h ← chamming (s * v) (fun i => E i j)
    cnatB (fun a b => decide (a ≤ b)) h γ
  tick (v * v)
  pure (if (decide (∀ i, rows i = true) && decide (∀ j, cols j = true)) then
    some (Matrix.of L, Matrix.of E) else none)

theorem ccheck_val {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) (B : Matrix (Fin t) (Fin v) ℚ)
    (X : Matrix (Fin s) (Fin t) ℚ) :
    (ccheck W d γ B X).val =
      if sparseOK (W - X * B) d γ then some (X * B, W - X * B) else none := by
  have hE : ∀ i j, -((Bᵀ *ᵥ X i - W i) j) = (W - X * B : Matrix (Fin s) (Fin v) ℚ) i j := by
    intro i j
    simp only [Pi.sub_apply, neg_sub, Matrix.sub_apply, mulVec, dotProduct,
      transpose_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hL : ∀ i j, W i j - (W - X * B : Matrix (Fin s) (Fin v) ℚ) i j = (X * B) i j := by
    intro i j
    simp
  simp only [ccheck, bind_val, cvec_val, cmat_val, cresidual_val, cneg_val, csub_val,
    chamming_val, cnatB_val, pure_val, hE, hL, sparseOK, decide_eq_true_eq]
  rfl

/-- Explicit bound for the final check. -/
abbrev checkB (s v t e D G : ℕ) : ℕ :=
  s * (v * (s * v + 1) + t * (s * t + 1)) + 3 * (s * v) * (s * v) +
  s * (v * (sumB t (v * t + t + indexStep t + (4 * G + 5) ^ 2) (e + D) + v + (4 * G + 5) ^ 2 + 1) + 1) +
  2 * (s * (v * ((4 * G + 5) ^ 2 + 1) + 1)) +
  s * (v * (s * v + 2 + 2 * (4 * G + 5) ^ 2) + (4 * G + 5) ^ 2 + 1) + s * s +
  v * (s * (s * v + 2 + 2 * (4 * G + 5) ^ 2) + (4 * G + 5) ^ 2 + 1) + v * v

theorem ccheck_cost {t : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) (B : Matrix (Fin t) (Fin v) ℚ)
    (X : Matrix (Fin s) (Fin t) ℚ) {e D G : ℕ} (hW : ∀ i j, Fits (W i j) e)
    (hB : ∀ k j, Fits (B k j) e) (hX : ∀ i k, Fits (X i k) D)
    (hG : resBits t e D + D + s + v + scalarBits (d : ℚ) + scalarBits (γ : ℚ) ≤ G) :
    (ccheck W d γ B X).cost ≤ checkB s v t e D G := by
  have hR : ∀ i j, Fits ((cvec fun i => cresidual Bᵀ (W i) (X i)).val i j) (resBits t e D) :=
    fun i j => cresidual_fits (M := Bᵀ) (fun j k => hB k j) (fun j => hW i j) (fun k => hX i k) j
  have hEf : ∀ i j, Fits ((cmat fun i j =>
      cneg ((cvec fun i => cresidual Bᵀ (W i) (X i)).val i j)).val i j) (resBits t e D) :=
    fun i j => by simpa using (hR i j).neg
  have heG : e ≤ G := by simp only [resBits] at hG; omega
  have hrG : resBits t e D ≤ G := by omega
  have hvG : v ≤ 2 ^ G := (show v ≤ G by omega).trans Nat.lt_two_pow_self.le
  have hsG : s ≤ 2 ^ G := (show s ≤ G by omega).trans Nat.lt_two_pow_self.le
  have c1 := cvec_cost (fun i => cresidual Bᵀ (W i) (X i))
    (c := v * (sumB t (v * t + t + indexStep t + (4 * G + 5) ^ 2) (e + D) + v + (4 * G + 5) ^ 2 + 1))
    (fun i => cresidual_cost (M := Bᵀ) (fun j k => hB k j) (fun j => hW i j) (fun k => hX i k)
      (by omega))
  have c2 := cmat_cost (fun i j => cneg ((cvec fun i => cresidual Bᵀ (W i) (X i)).val i j))
    (c := (4 * G + 5) ^ 2) (fun i j => by
      simp only [cneg_cost]
      exact opCost_le' (hR i j) Fits.zero hrG (Nat.zero_le _))
  have c3 := cmat_cost (fun i j => csub (W i j) ((cmat fun i j =>
      cneg ((cvec fun i => cresidual Bᵀ (W i) (X i)).val i j)).val i j))
    (c := (4 * G + 5) ^ 2) (fun i j => by
      simp only [csub_cost]
      exact opCost_le' (hW i j) (hEf i j) heG hrG)
  set E := (cmat fun i j => cneg ((cvec fun i => cresidual Bᵀ (W i) (X i)).val i j)).val with hEdef
  have c4 := cvec_cost (fun i => do
      let h ← chamming (s * v) (E i)
      cnatB (fun a b => decide (a ≤ b)) h d)
    (c := v * (s * v + 2 + 2 * (4 * G + 5) ^ 2) + (4 * G + 5) ^ 2) (fun i => by
      have k1 := chamming_cost (s * v) (E i) (fun j => hEf i j) hrG hvG
      have k2 : opCost ((chamming (s * v) (E i)).val : ℚ) (d : ℚ) ≤ (4 * G + 5) ^ 2 := by
        refine opCost_le' (Fits.natLe (show (chamming (s * v) (E i)).val ≤ G from ?_))
          (Fits.of_bits _) le_rfl (by omega)
        rw [chamming_val]
        have := hammingNorm_le_card_fintype (x := E i)
        simp only [Fintype.card_fin] at this
        omega
      simp only [bind_cost, cnatB_cost]
      omega)
  have c5 := cvec_cost (fun j => do
      let h ← chamming (s * v) (fun i => E i j)
      cnatB (fun a b => decide (a ≤ b)) h γ)
    (c := s * (s * v + 2 + 2 * (4 * G + 5) ^ 2) + (4 * G + 5) ^ 2) (fun j => by
      have k1 := chamming_cost (s * v) (fun i => E i j) (fun i => hEf i j) hrG hsG
      have k2 : opCost ((chamming (s * v) (fun i => E i j)).val : ℚ) (γ : ℚ) ≤ (4 * G + 5) ^ 2 := by
        refine opCost_le' (Fits.natLe (show (chamming (s * v) (fun i => E i j)).val ≤ G from ?_))
          (Fits.of_bits _) le_rfl (by omega)
        rw [chamming_val]
        have := hammingNorm_le_card_fintype (x := fun i => E i j)
        simp only [Fintype.card_fin] at this
        omega
      simp only [bind_cost, cnatB_cost]
      omega)
  simp only [ccheck, bind_cost, tick_cost, pure_cost, checkB]
  rw [← hEdef]
  omega

/-! ### Attempts -/

/-- Instrumented `attempt`. -/
noncomputable def cattempt (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    Counted (Option (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ)) := do
  let oJ ← ccolScan W γ cap (List.finRange v)
  match oJ with
  | none => pure none
  | some J => do
    let oB ← ccoords W γ J
    match oB with
    | none => pure none
    | some B => do
      let oX ← crowFits W d B
      match oX with
      | none => pure none
      | some X => ccheck W d γ B X

theorem cattempt_val (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    (cattempt W d γ cap).val = attempt W d γ cap := by
  unfold cattempt attempt
  simp only [bind_val, ccolScan_val]
  cases colScan W γ cap (List.finRange v) with
  | none => rfl
  | some J =>
    simp only [bind_val, ccoords_val]
    cases coords W γ J with
    | none => rfl
    | some B =>
      simp only [bind_val, crowFits_val]
      cases rowFits W d B with
      | none => rfl
      | some X => exact ccheck_val W d γ B X

/-- Instrumented `attemptBoth`; transposition is re-indexing and costs nothing. -/
noncomputable def cattemptBoth (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    Counted (Option (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ)) := do
  let a ← cattempt W d γ cap
  match a with
  | some LE => pure (some LE)
  | none => do
    let b ← cattempt Wᵀ γ d cap
    pure (b.map fun LE => (LE.1ᵀ, LE.2ᵀ))

theorem cattemptBoth_val (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) :
    (cattemptBoth W d γ cap).val = attemptBoth W d γ cap := by
  unfold cattemptBoth attemptBoth
  simp only [bind_val, cattempt_val]
  cases attempt W d γ cap with
  | some LE => rfl
  | none => simp only [bind_val, cattempt_val, pure_val]

theorem cattemptBoth_cost (W : Matrix (Fin s) (Fin v) ℚ) (d γ cap : ℕ) {C : ℕ}
    (h1 : (cattempt W d γ cap).cost ≤ C) (h2 : (cattempt Wᵀ γ d cap).cost ≤ C) :
    (cattemptBoth W d γ cap).cost ≤ 2 * C := by
  simp only [cattemptBoth, bind_cost]
  split
  · simp only [pure_cost]; omega
  · simp only [bind_cost, pure_cost]; omega

/-! ### The algorithm -/

/-- **The instrumented recovery algorithm.** -/
noncomputable def crecover (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) :
    Counted (Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ) := do
  let z1 ← cisZero (d : ℚ)
  let z2 ← cisZero (γ : ℚ)
  if z1 || z2 then pure (W, 0) else do
    let n ← cnat min s v
    let n1 ← cnat (· + ·) n 1
    tick n1
    let r ← cfindSome (fun cap => cattemptBoth W d γ cap) (List.range n1)
    pure (r.getD (W, 0))

theorem crecover_val (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) :
    (crecover W d γ).val = recover W d γ := by
  unfold crecover recover
  simp only [bind_val, cisZero_val, Nat.cast_eq_zero]
  by_cases h : d = 0 ∨ γ = 0
  · rw [ite_eq_left h]
    have : (decide (d = 0) || decide (γ = 0)) = true := by
      rcases h with h | h <;> simp [h]
    rw [this]; rfl
  · rw [ite_eq_right h]
    have : (decide (d = 0) || decide (γ = 0)) = false := by
      simp only [not_or] at h; simp [h.1, h.2]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_val, cnat_val, cfindSome_val,
      cattemptBoth_val, pure_val]

/-- A scan stopping inside a prefix costs only that prefix. -/
theorem cfindSome_append_cost {α β : Type} (f : α → Counted (Option β)) (l₁ l₂ : List α)
    (h : (l₁.findSome? fun a => (f a).val).isSome) :
    (cfindSome f (l₁ ++ l₂)).cost = (cfindSome f l₁).cost := by
  induction l₁ with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.cons_append, cfindSome, bind_cost, tick_cost]
    simp only [List.findSome?_cons] at h
    cases hfa : (f a).val with
    | some b => simp only []
    | none =>
      rw [hfa] at h
      simp only [] at h ⊢
      rw [ih h]

/-- The scan over the caps stops by cap `r` when an attempt at a cap `≤ r` succeeds. -/
theorem cfindSome_range_cost {β : Type} (f : ℕ → Counted (Option β)) {n r C : ℕ}
    (hrn : r < n) (hs : ∃ c ≤ r, ((f c).val).isSome) (hC : ∀ c ≤ r, (f c).cost ≤ C) :
    (cfindSome f (List.range n)).cost ≤ (r + 1) * (C + 1) := by
  obtain ⟨c, hc, hsc⟩ := hs
  have hsplit : List.range n = List.range (r + 1) ++ (List.range (n - (r + 1))).map (r + 1 + ·) := by
    rw [← List.range_add]; congr 1; omega
  have hpre : ((List.range (r + 1)).findSome? fun a => (f a).val).isSome := by
    cases hfs : (List.range (r + 1)).findSome? fun a => (f a).val with
    | some _ => rfl
    | none =>
      rw [List.findSome?_eq_none_iff] at hfs
      have := hfs c (List.mem_range.mpr (by omega))
      rw [this] at hsc
      exact absurd hsc (by simp)
  rw [hsplit, cfindSome_append_cost f _ _ hpre]
  have := cfindSome_cost f (List.range (r + 1)) (c := C)
    (fun a ha => hC a (by have := List.mem_range.mp ha; omega))
  simpa using this

end ThresholdCounting.Recover
