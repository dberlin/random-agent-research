module

public import GcostMainSolve
public import Guard7Proj

@[expose] public section

/-!
# Clocked sign reading

The construction of Theorem 7 never chooses a numerical perturbation: every
sign it needs is the sign of the first nonzero coefficient of an explicit
rational polynomial in the parameter. This file clocks that reading rule. The
scan compares each coefficient with zero, in increasing order, and stops at the
first nonzero one, so its cost is two comparisons per coefficient and nothing
is charged that is not performed. The value of the scan is `Guard7.polySign`
whenever the supplied list carries every coefficient that can be nonzero.
-/

namespace ThresholdCounting.Gcost
open Finset Counted Polynomial ThresholdCounting.Guard7

/-! ### The first nonzero entry of a list -/

/-- The first nonzero entry of a list, or zero if there is none. -/
def nzHead : List ℚ → ℚ
  | [] => 0
  | c :: rest => if c = 0 then nzHead rest else c

/-- The sign read off the first nonzero entry. -/
def signList : List ℚ → Bool
  | [] => false
  | c :: rest => if 0 < c then true else if c < 0 then false else signList rest

theorem signList_eq (l : List ℚ) : signList l = decide (0 < nzHead l) := by
  induction l with
  | nil => simp [signList, nzHead]
  | cons c rest ih =>
      by_cases h1 : 0 < c
      · have hne : c ≠ 0 := ne_of_gt h1
        simp [signList, nzHead, h1, hne]
      · by_cases h2 : c < 0
        · have hne : c ≠ 0 := ne_of_lt h2
          simp [signList, nzHead, h2, hne]
        · have hc : c = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
          simp [signList, nzHead, hc, ih]

/-! ### The clocked scan -/

/-- Scan the coefficients in increasing order, charging each comparison that is
actually made, and stop at the first nonzero one. -/
noncomputable def csign : List ℚ → Counted Bool
  | [] => pure false
  | c :: rest => do
      let pos ← clt 0 c
      if pos then pure true
      else do
        let neg ← clt c 0
        if neg then pure false
        else csign rest

theorem csign_val (l : List ℚ) : (csign l).val = signList l := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
      rw [csign, signList]
      by_cases h1 : 0 < c
      · simp [h1]
      · by_cases h2 : c < 0
        · simp [h1, h2]
        · simp [h1, h2, ih]

theorem csign_cost {g : ℕ} : ∀ (l : List ℚ), (∀ c ∈ l, Fits c g) →
    (csign l).cost ≤ l.length * (2 * (4 * g + 5) ^ 2)
  | [], _ => by simp [csign]
  | c :: rest, h => by
      have hc : Fits c g := h c (by simp)
      have hz : Fits (0 : ℚ) g := Fits.zero
      have ho : opCost (0 : ℚ) c ≤ (4 * g + 5) ^ 2 := opCost_le' hz hc le_rfl le_rfl
      have ho' : opCost c (0 : ℚ) ≤ (4 * g + 5) ^ 2 := opCost_le' hc hz le_rfl le_rfl
      have hr := csign_cost rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hsplit : (rest.length + 1) * (2 * (4 * g + 5) ^ 2)
          = rest.length * (2 * (4 * g + 5) ^ 2) + 2 * (4 * g + 5) ^ 2 := by ring
      rw [List.length_cons]
      by_cases h1 : 0 < c
      · have he : (csign (c :: rest)).cost = opCost (0 : ℚ) c := by
          rw [csign]; simp [h1]
        omega
      · by_cases h2 : c < 0
        · have he : (csign (c :: rest)).cost = opCost (0 : ℚ) c + opCost c (0 : ℚ) := by
            rw [csign]; simp [h1, h2]
          omega
        · have he : (csign (c :: rest)).cost
              = opCost (0 : ℚ) c + (opCost c (0 : ℚ) + (csign rest).cost) := by
            rw [csign]; simp [h1, h2]
          omega

/-! ### Building a coefficient list -/

/-- Compute the entries of a list, charging each computation. -/
noncomputable def clistMap {α : Type} (f : α → Counted ℚ) : List α → Counted (List ℚ)
  | [] => pure []
  | a :: rest => do
      let x ← f a
      let xs ← clistMap f rest
      pure (x :: xs)

theorem clistMap_val {α : Type} (f : α → Counted ℚ) (l : List α) :
    (clistMap f l).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a rest ih => rw [clistMap]; simpa using ih

theorem clistMap_cost {α : Type} (f : α → Counted ℚ) {c : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).cost ≤ c) → (clistMap f l).cost ≤ l.length * c
  | [], _ => by simp [clistMap]
  | a :: rest, h => by
      have h1 : (f a).cost ≤ c := h a (by simp)
      have h2 := clistMap_cost f rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [clistMap, List.length_cons]
      have he : (rest.length + 1) * c = rest.length * c + c := by ring
      simp only [Counted.bind_cost, Counted.pure_cost, Nat.add_zero]
      omega

/-! ### Reading a polynomial -/

/-- The first nonzero coefficient listed is the trailing coefficient, as soon
as the window `[s, s+N)` carries every coefficient that can be nonzero. -/
theorem nzHead_coeff (P : ℚ[X]) : ∀ (N s : ℕ), (∀ k, k < s → P.coeff k = 0) →
    (∀ k, s + N ≤ k → P.coeff k = 0) →
    nzHead ((List.range N).map (fun i => P.coeff (s + i))) = P.trailingCoeff := by
  intro N
  induction N with
  | zero =>
      intro s hlow hhigh
      have hP : P = 0 := by
        ext k
        by_cases hk : k < s
        · exact hlow k hk
        · exact hhigh k (by omega)
      simp [hP, nzHead]
  | succ N ih =>
      intro s hlow hhigh
      have hfun : ((fun i => P.coeff (s + i)) ∘ Nat.succ) = fun i => P.coeff (s + 1 + i) := by
        funext i
        have hi : s + Nat.succ i = s + 1 + i := by omega
        simp only [Function.comp_apply, hi]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hfun, nzHead, Nat.add_zero]
      by_cases hne : P.coeff s = 0
      · simp only [hne, ↓reduceIte]
        exact ih (s + 1)
          (fun k hk => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
            · exact hlow k h
            · rw [h]; exact hne)
          (fun k hk => hhigh k (by omega))
      · simp only [hne, ↓reduceIte]
        have hP : P ≠ 0 := fun h => hne (by rw [h]; simp)
        have h1 : P.natTrailingDegree ≤ s := natTrailingDegree_le_of_ne_zero hne
        have h2 : ¬ P.natTrailingDegree < s := fun hlt =>
          (trailingCoeff_ne_zero.mpr hP) (by rw [trailingCoeff]; exact hlow _ hlt)
        rw [trailingCoeff, show P.natTrailingDegree = s by omega]

/-- The clocked scan of a sufficiently long coefficient window reads exactly
`Guard7.polySign`. -/
theorem csign_polySign (P : ℚ[X]) (N : ℕ) (hN : ∀ k, N ≤ k → P.coeff k = 0) :
    (csign ((List.range N).map P.coeff)).val = polySign P := by
  have hlist : (List.range N).map P.coeff
      = (List.range N).map (fun i => P.coeff (0 + i)) := by
    simp
  rw [csign_val, signList_eq, polySign, hlist,
    nzHead_coeff P N 0 (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simpa using hN)]

/-! ### The multiplier polynomials -/

section Multipliers
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel

variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable (L E : ι → D → ℚ) (θ : ι → ℚ)

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
theorem num_lt (i : ι) : num i < Fintype.card ι := (Fintype.equivFin ι i).isLt

variable {L E θ}

/-- The constant coefficient of a multiplier polynomial. -/
theorem lamP_coeff0 (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j' : ↥I.val) :
    (lamP L E θ I a j').coeff 0 = solve L I.val (keyOff L E θ I a) j' := by
  unfold lamP
  rw [coeff_sub, coeff_C, Polynomial.finsetSum_coeff]
  have hz : ∀ i : ↥I.val,
      (C (solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j') * X ^ (num i.val + 1)).coeff 0 = 0 := by
    intro i
    rw [coeff_C_mul, coeff_X_pow]
    simp
  rw [Finset.sum_congr rfl fun i _ => hz i]
  simp

/-- Beyond the number of rows the multiplier polynomials vanish. -/
theorem lamP_coeff_high (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j' : ↥I.val) (k : ℕ) (hk : Fintype.card ι + 1 ≤ k) :
    (lamP L E θ I a j').coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [lamP_coeff, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnum := num_lt i.val
  simp only [ite_eq_right_iff]
  exact fun h => absurd hk (by omega)

/-- The clocked coefficients of a multiplier polynomial, read off the stored
dual coefficients of the clocked solver. -/
noncomputable def clamCo (L : ι → D → ℚ) (I : IndependentSet (realRows L))
    (offsets : ↥I.val → ℚ) (st : State ι D) (j' : ↥I.val) : ℕ → Counted ℚ
  | 0 => csumFin (fun p : ↥I.val => cmul (offsets p) (st.2 p.val j'.val)) univ
  | m + 1 => do
      let t ← csumFin (fun i : ↥I.val => do
        tick 1
        if m = num i.val then pure (st.2 i.val j'.val) else pure 0) univ
      cneg t

theorem clamCo_val (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j' : ↥I.val) (k : ℕ) :
    (clamCo L I (keyOff L E θ I a) (gsolve L I.val.toList).val j' k).val
      = (lamP L E θ I a j').coeff k := by
  have ind : LinearIndependent ℚ (fun i : I.val => L i) := indep_rat I.property
  cases k with
  | zero =>
      rw [clamCo, csumFin_val, lamP_coeff0, gsolve_val I.val ind]
      exact Finset.sum_congr rfl fun p _ => rfl
  | succ m =>
      rw [clamCo, lamP_coeff]
      simp only [bind_val, cneg_val, csumFin_val, tick]
      rw [neg_inj]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Nat.add_right_cancel_iff]
      by_cases h : m = num i.val
      · simp only [h, ↓reduceIte]
        exact gsolve_single I.val ind i j'
      · simp [h]

/-- One multiplier coefficient visits at most `m` selected rows. Each visit
    can read an offset, both levels of the stored dual, and compare indices.
    Reserve four more cells for the range, list construction and sign scan. -/
abbrev multiplierReads (m : ℕ) := m * (3*m + (4*(m+1)+5)^2 + 3) + 4

abbrev orientationReads (m : ℕ) := (m + 1) * multiplierReads m

abbrev answerReads (m v : ℕ) :=
  (m + 1) * (m * (multiplierReads m + v + 3) + 3 * (4*(m+1)+5)^2 + m + 4)

/-- The clocked guard orientation. -/
noncomputable def corient (L : ι → D → ℚ) (I : IndependentSet (realRows L))
    (offsets : ↥I.val → ℚ) (st : State ι D) (j' : ↥I.val) : Counted Bool := do
  tick (orientationReads (Fintype.card ι))
  let cs ← clistMap (clamCo L I offsets st j') (List.range (Fintype.card ι + 1))
  csign cs

/-- The clocked orientation reads exactly `Guard7.orientX`. -/
theorem corient_val (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j' : ↥I.val) :
    (corient L I (keyOff L E θ I a) (gsolve L I.val.toList).val j').val = orientX L E θ I a j' := by
  have hmap : (List.range (Fintype.card ι + 1)).map
      (fun k => (clamCo L I (keyOff L E θ I a) (gsolve L I.val.toList).val j' k).val)
      = (List.range (Fintype.card ι + 1)).map (lamP L E θ I a j').coeff :=
    List.map_congr_left fun k _ => clamCo_val I a j' k
  rw [corient, orientX]
  simp only [bind_val, clistMap_val, hmap]
  exact csign_polySign _ _ fun k hk => lamP_coeff_high I a j' k hk

/-! ### The residual answer polynomials -/

/-- The coefficients of the residual polynomial, from the multiplier
coefficients and the row data. -/
theorem ansP_coeff (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (x : D → Bool) (j : ι) (k : ℕ) :
    (dotP L E θ I a j - rhoP E θ x j).coeff k =
      (∑ j' : ↥I.val, (lamP L E θ I a j').coeff k * (L j ⬝ᵥ L j'.val))
        - (if k = 0 then offQ E θ x j else 0) + (if k = num j + 1 then 1 else 0) := by
  unfold dotP rhoP
  rw [coeff_sub, Polynomial.finsetSum_coeff, coeff_sub, coeff_C, coeff_X_pow]
  simp only [coeff_mul_C]
  ring

/-- Beyond the number of rows the residual polynomial vanishes. -/
theorem ansP_coeff_high (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (x : D → Bool) (j : ι) (k : ℕ) (hk : Fintype.card ι + 1 ≤ k) :
    (dotP L E θ I a j - rhoP E θ x j).coeff k = 0 := by
  have hnum := num_lt j
  rw [ansP_coeff, Finset.sum_eq_zero fun j' _ => by
    rw [lamP_coeff_high I a j' k hk, zero_mul]]
  have h0 : ¬ k = 0 := by omega
  have h1 : ¬ k = num j + 1 := by omega
  simp [h0, h1]

/-- The clocked coefficients of the residual polynomial. -/
noncomputable def cansCo (L : ι → D → ℚ) (I : IndependentSet (realRows L))
    (offsets : ↥I.val → ℚ) (st : State ι D) (off : ℚ) (j : ι) (k : ℕ) :
    Counted ℚ := do
  let s ← csumFin (fun j' : ↥I.val => do
      let c ← clamCo L I offsets st j' k
      let d ← cdot (L j) (L j'.val)
      cmul c d) univ
  let s2 ← csub s (if k = 0 then off else 0)
  cadd s2 (if k = num j + 1 then 1 else 0)

theorem cansCo_val (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (x : D → Bool) (j : ι) (k : ℕ) :
    (cansCo L I (keyOff L E θ I a) (gsolve L I.val.toList).val (offQ E θ x j) j k).val
      = (dotP L E θ I a j - rhoP E θ x j).coeff k := by
  rw [cansCo, ansP_coeff]
  simp only [bind_val, cadd_val, csub_val, cmul_val, cdot_val, csumFin_val]
  congr 2
  exact Finset.sum_congr rfl fun j' _ => by rw [clamCo_val I a j' k]

/-- The clocked residual answer. -/
noncomputable def cans (L : ι → D → ℚ) (I : IndependentSet (realRows L))
    (offsets : ↥I.val → ℚ) (st : State ι D) (off : ℚ) (j : ι) :
    Counted Bool := do
  tick (answerReads (Fintype.card ι) (Fintype.card D))
  let cs ← clistMap (cansCo L I offsets st off j) (List.range (Fintype.card ι + 1))
  csign cs

theorem cans_val (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (x : D → Bool) (j : ι) :
    (cans L I (keyOff L E θ I a) (gsolve L I.val.toList).val (offQ E θ x j) j).val
      = polySign (dotP L E θ I a j - rhoP E θ x j) := by
  have hmap : (List.range (Fintype.card ι + 1)).map
      (fun k => (cansCo L I (keyOff L E θ I a) (gsolve L I.val.toList).val (offQ E θ x j) j k).val)
      = (List.range (Fintype.card ι + 1)).map (dotP L E θ I a j - rhoP E θ x j).coeff :=
    List.map_congr_left fun k _ => cansCo_val I a x j k
  rw [cans]
  simp only [bind_val, clistMap_val, hmap]
  exact csign_polySign _ _ fun k hk => ansP_coeff_high I a x j k hk

/-- The clocked residual answer reads exactly `Guard7.ansX`. -/
theorem cans_ansX (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j : ι) (u : rowSupport (realRows E) j → Bool) :
    (cans L I (keyOff L E θ I a) (gsolve L I.val.toList).val
        (offQ E θ (extendBits (rowSupport (realRows E) j) u) j) j).val = ansX L E θ I a j u :=
  cans_val I a _ j


/-! ### Sizes and costs of the sign readers -/

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
theorem card_sub_le (I : IndependentSet (realRows L)) :
    (univ : Finset ↥I.val).card ≤ Fintype.card ι := by
  rw [Finset.card_univ, Fintype.card_coe]
  exact (Finset.card_le_univ I.val).trans_eq Finset.card_univ

variable {g : ℕ}

omit [DecidableEq ι] in
theorem clamCo_fits (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (st : State ι D) (j' : ↥I.val) (k : ℕ)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g) :
    Fits (clamCo L I (keyOff L E θ I a) st j' k).val ((2 * g + 1) * Fintype.card ι) := by
  have hc := card_sub_le I
  cases k with
  | zero =>
      rw [clamCo]
      refine (csumFin_fits _ _ (g := 2 * g) fun p _ => ?_).mono (Nat.mul_le_mul (by omega) hc)
      simpa [two_mul] using (hk p).mul (hst p.val j'.val)
  | succ m =>
      rw [clamCo]
      simp only [bind_val, cneg_val]
      refine (Fits.neg (csumFin_fits _ _ (g := g) fun i _ => ?_)).mono
        (Nat.mul_le_mul (by omega) hc)
      by_cases h : m = num i.val
      · simpa [h] using hst i.val j'.val
      · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)

omit [DecidableEq ι] in
theorem clamCo_cost {G W : ℕ} (I : IndependentSet (realRows L))
    (a : SparseKey (realRows E) I.val) (st : State ι D) (j' : ↥I.val) (k : ℕ)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g)
    (h2g : 2 * g ≤ G) (hcf : (2 * g + 1) * Fintype.card ι ≤ G) (hw : Fintype.card ι ≤ W) :
    (clamCo L I (keyOff L E θ I a) st j' k).cost
      ≤ Fintype.card ι * (chg G W + chg G W + 1) + chg G W := by
  have hc := card_sub_le I
  have hgG : g ≤ G := by omega
  cases k with
  | zero =>
      rw [clamCo]
      refine le_trans (csumFin_cost _ _ (c := chg G W) (g := 2 * g)
        (fun p _ => op_le_chg ((hk p).mono hgG) ((hst p.val j'.val).mono hgG))
        (fun p _ => ((hk p).mul (hst p.val j'.val)).mono (by omega)) hc)
        (le_trans (sumB_le_chg h2g hw) ?_)
      have h := Nat.mul_le_mul_left (Fintype.card ι)
        (show chg G W + chg G W ≤ chg G W + chg G W + 1 by omega)
      omega
  | succ m =>
      rw [clamCo]
      have hsum : Fits (csumFin (fun i : ↥I.val => do
          tick 1
          if m = num i.val then pure (st.2 i.val j'.val) else pure 0) univ).val G :=
        (csumFin_fits _ _ (g := g) fun i _ => by
            by_cases h : m = num i.val
            · simpa [h] using hst i.val j'.val
            · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)).mono
          (le_trans (Nat.mul_le_mul (show g + 1 ≤ 2 * g + 1 by omega) hc) hcf)
      refine le_trans (bind_add_le (c1 := Fintype.card ι * (1 + chg G W))
        (c2 := chg G W) _ _ ?_ (op_le_chg hsum (Fits.zero))) ?_
      · refine le_trans (csumFin_cost _ _ (c := 1) (g := g) (fun i _ => ?_) (fun i _ => ?_) hc)
          (sumB_le_chg hgG hw)
        · by_cases h : m = num i.val <;> simp [h]
        · by_cases h : m = num i.val
          · simpa [h] using hst i.val j'.val
          · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)
      · have h := Nat.mul_le_mul_left (Fintype.card ι)
          (show 1 + chg G W ≤ chg G W + chg G W + 1 by omega)
        omega

/-- The length of a residual coefficient. -/
def ansBits (g m dc : ℕ) : ℕ := ((2 * g + 1) * m + (2 * g + 1) * dc + 1) * m + 2 * g + 2

omit [DecidableEq ι] in
theorem cansCo_fits (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (st : State ι D) (x : D → Bool) (j : ι) (k : ℕ)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g) (hL : ∀ p q, Fits (L p q) g)
    (hoff : Fits (offQ E θ x j) g) :
    Fits (cansCo L I (keyOff L E θ I a) st (offQ E θ x j) j k).val
      (ansBits g (Fintype.card ι) (Fintype.card D)) := by
  have hc := card_sub_le I
  have hterm : ∀ j' : ↥I.val, Fits ((clamCo L I (keyOff L E θ I a) st j' k).val * (L j ⬝ᵥ L j'.val))
      ((2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D) := fun j' =>
    (clamCo_fits I a st j' k hk hst).mul (dot_fits (fun q => hL j q) (fun q => hL j'.val q))
  have hs := (Fits.sum univ _ hterm).mono (Nat.mul_le_mul_left _ hc)
  have hz : Fits (if k = 0 then offQ E θ x j else 0) g := by
    by_cases h : k = 0
    · simpa [h] using hoff
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)
  have hone : Fits (if k = num j + 1 then (1 : ℚ) else 0) g := by
    by_cases h : k = num j + 1
    · simpa [h] using (Fits.one : Fits (1 : ℚ) 0).mono (Nat.zero_le g)
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)
  rw [cansCo]
  simp only [bind_val, cadd_val, csub_val, cmul_val, cdot_val, csumFin_val]
  exact ((hs.sub hz).add hone).mono (by rw [ansBits]; omega)

omit [DecidableEq ι] in
theorem cansCo_cost {G W : ℕ} (I : IndependentSet (realRows L))
    (a : SparseKey (realRows E) I.val) (st : State ι D) (x : D → Bool) (j : ι) (k : ℕ)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g) (hL : ∀ p q, Fits (L p q) g)
    (hoff : Fits (offQ E θ x j) g)
    (h2g : 2 * g ≤ G) (hcf : (2 * g + 1) * Fintype.card ι ≤ G)
    (hB1 : (2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D ≤ G)
    (hB : ansBits g (Fintype.card ι) (Fintype.card D) ≤ G)
    (hw : Fintype.card ι ≤ W) (hwd : Fintype.card D ≤ W) :
    (cansCo L I (keyOff L E θ I a) st (offQ E θ x j) j k).cost
      ≤ Fintype.card ι * (Fintype.card ι * (chg G W + chg G W + 1) + chg G W
          + (Fintype.card D * (chg G W + chg G W) + chg G W) + chg G W)
        + (chg G W + chg G W) := by
  have hc := card_sub_le I
  have hgG : g ≤ G := by omega
  have hterm : ∀ j' : ↥I.val, Fits ((clamCo L I (keyOff L E θ I a) st j' k).val * (L j ⬝ᵥ L j'.val))
      ((2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D) := fun j' =>
    (clamCo_fits I a st j' k hk hst).mul (dot_fits (fun q => hL j q) (fun q => hL j'.val q))
  have hz0 : Fits (if k = 0 then offQ E θ x j else 0) g := by
    by_cases h : k = 0
    · simpa [h] using hoff
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) g)
  have hz : Fits (if k = 0 then offQ E θ x j else 0) G := hz0.mono hgG
  have hone : Fits (if k = num j + 1 then (1 : ℚ) else 0) G := by
    by_cases h : k = num j + 1
    · simpa [h] using (Fits.one : Fits (1 : ℚ) 0).mono (Nat.zero_le G)
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) G)
  have hans : ((2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D + 1)
      * Fintype.card ι ≤ ansBits g (Fintype.card ι) (Fintype.card D) := by
    rw [ansBits]; omega
  have hans2 : ((2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D + 1)
      * Fintype.card ι + g + 1 ≤ ansBits g (Fintype.card ι) (Fintype.card D) := by
    rw [ansBits]; omega
  have hsum0 := (Fits.sum univ _ hterm).mono (Nat.mul_le_mul_left _ hc)
  have hsval := hsum0.mono (le_trans hans hB)
  have hs2 : Fits (∑ j' : ↥I.val, (clamCo L I (keyOff L E θ I a) st j' k).val * (L j ⬝ᵥ L j'.val)
      - (if k = 0 then offQ E θ x j else 0)) G := by
    exact (hsum0.sub hz0).mono (le_trans hans2 hB)
  rw [cansCo]
  refine le_trans (bind_add_le
    (c1 := Fintype.card ι * (Fintype.card ι * (chg G W + chg G W + 1) + chg G W
      + (Fintype.card D * (chg G W + chg G W) + chg G W) + chg G W))
    (c2 := chg G W + chg G W) _ _ ?_
    (bind_add_le (c1 := chg G W) (c2 := chg G W) _ _ ?_ ?_)) le_rfl
  · refine le_trans (csumFin_cost _ _
      (g := (2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D)
      (c := Fintype.card ι * (chg G W + chg G W + 1) + chg G W
        + (Fintype.card D * (chg G W + chg G W) + chg G W))
      (fun j' _ => ?_) (fun j' _ => ?_) hc) (sumB_le_chg hB1 hw)
    · refine bind_add_le _ _ (clamCo_cost I a st j' k hk hst h2g hcf hw) ?_
      refine bind_add_le _ _
        (cdot_cost_chg (fun q => hL j q) (fun q => hL j'.val q) h2g hwd) ?_
      rw [cdot_val]
      exact op_le_chg ((clamCo_fits I a st j' k hk hst).mono hcf)
        ((dot_fits (fun q => hL j q) (fun q => hL j'.val q)).mono (by omega))
    · simp only [bind_val, cmul_val, cdot_val]
      exact hterm j'
  · simp only [csumFin_val, bind_val, cmul_val, cdot_val]
    exact op_le_chg hsval hz
  · simp only [bind_val, csub_val, csumFin_val, cmul_val, cdot_val]
    exact op_le_chg hs2 hone

omit [DecidableEq ι] in
/-- The cost of the clocked orientation. -/
theorem corient_cost {G W : ℕ} (I : IndependentSet (realRows L))
    (a : SparseKey (realRows E) I.val) (st : State ι D) (j' : ↥I.val)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g)
    (h2g : 2 * g ≤ G) (hcf : (2 * g + 1) * Fintype.card ι ≤ G) (hw : Fintype.card ι ≤ W) :
    (corient L I (keyOff L E θ I a) st j').cost
      ≤ orientationReads (Fintype.card ι) +
        ((Fintype.card ι + 1) * (Fintype.card ι * (chg G W + chg G W + 1) + chg G W)
        + (Fintype.card ι + 1) * (2 * (4 * ((2 * g + 1) * Fintype.card ι) + 5) ^ 2)) := by
  rw [corient]
  refine bind_add_le _ _ le_rfl ?_
  refine bind_add_le _ _ ?_ ?_
  · exact le_trans (clistMap_cost _ _ (fun k _ =>
      clamCo_cost I a st j' k hk hst h2g hcf hw)) (by rw [List.length_range])
  · rw [clistMap_val]
    refine le_trans (csign_cost _ (fun c hc => ?_)) (by rw [List.length_map, List.length_range])
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact clamCo_fits I a st j' k hk hst

omit [DecidableEq ι] in
/-- The cost of the clocked residual answer. -/
theorem cans_cost {G W : ℕ} (I : IndependentSet (realRows L))
    (a : SparseKey (realRows E) I.val) (st : State ι D) (x : D → Bool) (j : ι)
    (hk : ∀ p : ↥I.val, Fits (keyOff L E θ I a p) g)
    (hst : ∀ p q : ι, Fits (st.2 p q) g) (hL : ∀ p q, Fits (L p q) g)
    (hoff : Fits (offQ E θ x j) g)
    (h2g : 2 * g ≤ G) (hcf : (2 * g + 1) * Fintype.card ι ≤ G)
    (hB1 : (2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D ≤ G)
    (hB : ansBits g (Fintype.card ι) (Fintype.card D) ≤ G)
    (hw : Fintype.card ι ≤ W) (hwd : Fintype.card D ≤ W) :
    (cans L I (keyOff L E θ I a) st (offQ E θ x j) j).cost
      ≤ answerReads (Fintype.card ι) (Fintype.card D) +
        ((Fintype.card ι + 1) * (Fintype.card ι * (Fintype.card ι * (chg G W + chg G W + 1)
            + chg G W + (Fintype.card D * (chg G W + chg G W) + chg G W) + chg G W)
          + (chg G W + chg G W))
        + (Fintype.card ι + 1)
            * (2 * (4 * ansBits g (Fintype.card ι) (Fintype.card D) + 5) ^ 2)) := by
  rw [cans]
  refine bind_add_le _ _ le_rfl ?_
  refine bind_add_le _ _ ?_ ?_
  · exact le_trans (clistMap_cost _ _ (fun k _ =>
      cansCo_cost I a st x j k hk hst hL hoff h2g hcf hB1 hB hw hwd))
      (by rw [List.length_range])
  · rw [clistMap_val]
    refine le_trans (csign_cost _ (fun c hc => ?_)) (by rw [List.length_map, List.length_range])
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact cansCo_fits I a st x j k hk hst hL hoff


end Multipliers


end ThresholdCounting.Gcost
