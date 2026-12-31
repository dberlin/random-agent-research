module

public import GcostExecCore
public import GuardPanel

@[expose] public section

/-!
# The clocked guard panel call (Theorem 7)

`ProjectionGuard.GuardPanel.run` is `ProductPanel.execute` applied to the *substituted*
cleared rows `GuardPanel.tables`.  This file instruments those summands and feeds them to the
generic twin `ProductPanel.CScore.cexecute` of `GcostExecCore.lean`.

A substituted summand is `(clearFractions (row W θ) i j).value (y x)`, where `y` is the
Boolean substitution: the identity on the bottom layer, and `patchBits p z a` on the top
layer.  `patchBits` is defined by real comparisons against the perturbed projected point, so
the Boolean table itself enters here as an *instrumented oracle* `cy` with a value proof and a
charge `cb`; the GUARD track's `t`-free explicit answers (`Guard7Proj.ansX`) are exactly such
an oracle.  Everything else -- the common denominator of the row, the clearing multiplication,
and the summation of the answers -- is charged here.

The main results are `guard_execute_bit_cost` (value equals `GuardPanel.run`'s word list and
the original answers on it; cost at most `(execSize + ⌈1/δ⌉ + PanelCost.size (panelBits ..)) ^
(18620 · 2 ^ max 1 d)`) and `guard_execute_length`.
-/

namespace ThresholdCounting.ProjectionGuard
open Finset Counted ProductPanel GuardPanel
open scoped Classical

namespace Gcost
noncomputable section

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ### Instrumented reads of one cleared rational row -/

section Row
variable {ι' D' X : Type} [Fintype D'] [DecidableEq D']

/-- The common denominator of the cleared row `i`: one multiplication per coordinate. -/
def ccommonDen (o : Order D') (W : ι' → D' → ℚ) (θ : ι' → ℚ) (i : ι') : Counted ℕ := do
  let P ← cprodM (fun r => (pure (W i r).den : Counted ℕ)) o.items
  nmulc (θ i).den P

omit [DecidableEq D'] in
lemma commonDen_eq (W : ι' → D' → ℚ) (θ : ι' → ℚ) (i : ι') :
    commonDen (row W θ) i = (θ i).den * ∏ r, (W i r).den := by
  rw [commonDen, Fintype.prod_option]; rfl

omit [DecidableEq D'] in
lemma ccommonDen_val (o : Order D') (W : ι' → D' → ℚ) (θ : ι' → ℚ) (i : ι') :
    (ccommonDen o W θ i).val = commonDen (row W θ) i := by
  have h : ((o.items.map fun r => (W i r).den).prod) = ∏ r, (W i r).den :=
    o.prod_eq (fun r => (W i r).den)
  simp only [ccommonDen, bind_val, nmulc_val, cprodM_val, pure_val, h]
  rw [commonDen_eq]

variable (W : ι' → D' → ℚ) (θ : ι' → ℚ) {V : ℕ}

omit [DecidableEq D'] in
/-- All the scalars of one row, bounded by the row's own binary length. -/
lemma row_bounds (i : ι') (h : scalarBits (θ i) + ∑ r, scalarBits (W i r) ≤ V) :
    (θ i).den ≤ 2 ^ V ∧ (θ i).num.natAbs ≤ 2 ^ V ∧ (∀ r, (W i r).den ≤ 2 ^ V) ∧
      (∀ r, (W i r).num.natAbs ≤ 2 ^ V) ∧ (∏ r, (W i r).den) ≤ 2 ^ V ∧
      commonDen (row W θ) i ≤ 2 ^ V := by
  have hp : (∏ r, (W i r).den) ≤ 2 ^ (∑ r, scalarBits (W i r)) := by
    calc (∏ r, (W i r).den) ≤ ∏ r, 2 ^ scalarBits (W i r) :=
          Finset.prod_le_prod fun r _ => rat_den_le _
      _ = 2 ^ (∑ r, scalarBits (W i r)) := Finset.prod_pow_eq_pow_sum _ _ _
  have hcd : commonDen (row W θ) i ≤ 2 ^ V := by
    rw [commonDen_eq]
    calc (θ i).den * ∏ r, (W i r).den
        ≤ 2 ^ scalarBits (θ i) * 2 ^ (∑ r, scalarBits (W i r)) :=
          Nat.mul_le_mul (rat_den_le _) hp
      _ = 2 ^ (scalarBits (θ i) + ∑ r, scalarBits (W i r)) := by rw [← pow_add]
      _ ≤ 2 ^ V := pow_le_pow_of h
  have hsb : ∀ r, scalarBits (W i r) ≤ V := fun r =>
    le_trans (le_trans (single_le_sum (f := fun r => scalarBits (W i r))
      (fun _ _ => Nat.zero_le _) (mem_univ r)) (Nat.le_add_left _ _)) h
  refine ⟨(rat_den_le _).trans (pow_le_pow_of (by omega)),
    (rat_num_le _).trans (pow_le_pow_of (by omega)),
    fun r => (rat_den_le _).trans (pow_le_pow_of (hsb r)),
    fun r => (rat_num_le _).trans (pow_le_pow_of (hsb r)),
    hp.trans (pow_le_pow_of (by omega)), hcd⟩

omit [DecidableEq D'] in
lemma ccommonDen_cost (o : Order D') (i : ι')
    (h : scalarBits (θ i) + ∑ r, scalarBits (W i r) ≤ V) :
    (ccommonDen o W θ i).cost ≤ (o.items.length + 1) * opB V := by
  obtain ⟨hd, -, hWd, -, hprod, hcd⟩ := row_bounds W θ i h
  have c1 : (cprodM (fun r => (pure (W i r).den : Counted ℕ)) o.items).cost ≤
      o.items.length * (0 + opB V) :=
    cprodM_cost _ _ (fun _ _ => le_rfl) (fun r _ => (W i r).pos) (fun r _ => hWd r)
      (by simp only [pure_val]; rw [o.prod_eq (fun r => (W i r).den)]; exact hprod)
  have c2 : opCost ((θ i).den : ℚ)
      ((cprodM (fun r => (pure (W i r).den : Counted ℕ)) o.items).val : ℚ) ≤ opB V := by
    refine opCost_nat hd ?_
    simp only [cprodM_val, pure_val]
    rw [o.prod_eq (fun r => (W i r).den)]; exact hprod
  simp only [Nat.zero_add] at c1
  simp only [ccommonDen, bind_cost, nmulc_cost]
  rw [Nat.succ_mul]
  omega

/-- Each denominator scan and the selected coefficient can fetch both
levels of a successive-update matrix. Include the threshold and row visit. -/
abbrev matrixReads (m v : ℕ) := (v + 3) * (m + v + 1)

/-- One instrumented cleared summand: `none` is the threshold, `some r` the `r`-th literal
read through the Boolean substitution `cy`. -/
def csubVal [Fintype ι'] (o : Order D') (cy : (X → Bool) → D' → Counted Bool) (i : ι') :
    Option D' → (X → Bool) → Counted ℤ
  | none, _ => do
      tick (matrixReads (Fintype.card ι') o.items.length)
      let cd ← ccommonDen o W θ i
      let q ← ndivc cd (θ i).den
      tick (opCost ((θ i).num : ℚ) 0)
      imulc (-(θ i).num) (q : ℤ)
  | some r, x => do
      let bit ← cy x r
      tick 1
      tick (matrixReads (Fintype.card ι') o.items.length)
      let cd ← ccommonDen o W θ i
      let q ← ndivc cd (W i r).den
      imulc (if bit then (W i r).num else 0) (q : ℤ)

omit [DecidableEq D'] in
lemma csubVal_val [Fintype ι'] (o : Order D') {y : (X → Bool) → D' → Bool}
    (cy : (X → Bool) → D' → Counted Bool) (hy : ∀ x r, (cy x r).val = y x r)
    (i : ι') (j : Option D') (x : X → Bool) :
    (csubVal W θ o cy i j x).val = (clearFractions (row W θ) i j).value (y x) := by
  cases j with
  | none =>
    simp only [csubVal, bind_val, imulc_val, ndivc_val, ccommonDen_val]
    rfl
  | some r =>
    simp only [csubVal, bind_val, imulc_val, ndivc_val, ccommonDen_val, hy]
    rfl

/-- Charge of one instrumented cleared summand. -/
abbrev subB (n V cb : ℕ) : ℕ := (n + 4) * opB V + (matrixReads V n + cb)

lemma subB_reads (n V cb : ℕ) : matrixReads V n ≤ subB n V cb := by
  unfold subB
  omega

lemma subB_width (n V cb : ℕ) : V+1 ≤ subB n V cb := by
  refine le_trans ?_ (subB_reads n V cb)
  unfold matrixReads
  nlinarith

omit [DecidableEq D'] in
lemma csubVal_cost [Fintype ι'] (o : Order D') (cy : (X → Bool) → D' → Counted Bool) {n cb : ℕ}
    (hm : Fintype.card ι' ≤ V) (hn : o.items.length ≤ n) (hcy : ∀ x r, (cy x r).cost ≤ cb) (i : ι')
    (h : scalarBits (θ i) + ∑ r, scalarBits (W i r) ≤ V) (j : Option D') (x : X → Bool) :
    (csubVal W θ o cy i j x).cost ≤ subB n V cb := by
  obtain ⟨hd, hnum, hWd, hWn, -, hcd⟩ := row_bounds W θ i h
  have hread : matrixReads (Fintype.card ι') o.items.length ≤ matrixReads V n :=
    Nat.mul_le_mul (Nat.add_le_add_right hn _) (Nat.add_le_add_right (Nat.add_le_add hm hn) _)
  have c0 := ccommonDen_cost W θ o i h
  have hc0 : (ccommonDen o W θ i).cost ≤ (n + 1) * opB V :=
    c0.trans (Nat.mul_le_mul_right _ (by omega))
  have hqv : commonDen (row W θ) i / (θ i).den ≤ 2 ^ V := (Nat.div_le_self _ _).trans hcd
  have hone : 1 ≤ opB V := Nat.one_le_pow _ _ (by omega)
  have hexp : (n + 4) * opB V = (n + 1) * opB V + 3 * opB V := by ring
  cases j with
  | none =>
    have e1 : opCost ((ccommonDen o W θ i).val : ℚ) (((θ i).den : ℕ) : ℚ) ≤ opB V := by
      rw [ccommonDen_val]; exact opCost_nat hcd hd
    have e2 : opCost ((-(θ i).num : ℤ) : ℚ)
        (((((ccommonDen o W θ i).val / (θ i).den : ℕ)) : ℤ) : ℚ) ≤ opB V := by
      rw [ccommonDen_val]
      refine opCost_fits (Fits.int ?_) (Fits.int ?_)
      · rw [Int.natAbs_neg]; exact hnum
      · rw [Int.natAbs_natCast]; exact hqv
    have e3 : opCost ((θ i).num : ℚ) 0 ≤ opB V := opCost_fits (Fits.int hnum) Fits.zero
    simp only [csubVal, bind_cost, tick_cost, ndivc_cost, imulc_cost, ndivc_val]
    unfold subB
    omega
  | some r =>
    have hqr : commonDen (row W θ) i / (W i r).den ≤ 2 ^ V := (Nat.div_le_self _ _).trans hcd
    have e1 : opCost ((ccommonDen o W θ i).val : ℚ) (((W i r).den : ℕ) : ℚ) ≤ opB V := by
      rw [ccommonDen_val]; exact opCost_nat hcd (hWd r)
    have e2 : opCost (((if (cy x r).val then (W i r).num else 0 : ℤ)) : ℚ)
        (((((ccommonDen o W θ i).val / (W i r).den : ℕ)) : ℤ) : ℚ) ≤ opB V := by
      rw [ccommonDen_val]
      refine opCost_fits (Fits.int ?_) (Fits.int ?_)
      · split
        · exact hWn r
        · simp
      · rw [Int.natAbs_natCast]; exact hqr
    have e3 := hcy x r
    simp only [csubVal, bind_cost, tick_cost, ndivc_cost, imulc_cost, ndivc_val]
    unfold subB
    omega

omit [DecidableEq D'] in
/-- The absolute value of a cleared summand is bounded by the row's score bound. -/
lemma clear_abs (i : ι') (j : Option D') (v : D' → Bool) :
    ((clearFractions (row W θ) i j).value v).natAbs ≤ scoreBound (row W θ) i := by
  rw [clearFractions, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_right _ ((row W θ i j).bound v)).trans
    (single_le_sum (f := fun o => (row W θ i o).cap *
      (commonDen (row W θ) i / (row W θ i o).den)) (fun _ _ => Nat.zero_le _) (mem_univ j))

omit [DecidableEq D'] in
lemma scoreBound_le (i : ι') (h : scalarBits (θ i) + ∑ r, scalarBits (W i r) ≤ V) :
    scoreBound (row W θ) i ≤ 2 ^ (V + 1) := by
  have hb : bits W θ i ≤ V := by have := bits_le W θ i; omega
  have h1 : scoreBound (row W θ) i < half (bits W θ i) := extraBits_half _
  exact le_of_lt (lt_of_lt_of_le h1 (half_le_pow hb))

end Row

/-! ### The substituted guard scores as a `CScore` -/

variable {ι D K : Type} {d : ℕ} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℝ} {θ : ι → ℚ} {e : ι → ℕ} {t : ℝ} {u : D → ℝ}

/-- Binary length of all the rational data of the two layers. -/
def dataBits (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) : ℕ :=
  (∑ i, (scalarBits (θ i) + ∑ j, scalarBits (W i j))) +
    (∑ l, (scalarBits (τ l) + ∑ i, scalarBits (β l i)))

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
lemma dataBits_bottom (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) (i : ι) :
    scalarBits (θ i) + ∑ j, scalarBits (W i j) ≤ dataBits W θ β τ :=
  le_trans (single_le_sum (f := fun i => scalarBits (θ i) + ∑ j, scalarBits (W i j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_right _ _)

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
lemma dataBits_top (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) (l : K) :
    scalarBits (τ l) + ∑ i, scalarBits (β l i) ≤ dataBits W θ β τ :=
  le_trans (single_le_sum (f := fun l => scalarBits (τ l) + ∑ i, scalarBits (β l i))
    (fun _ _ => Nat.zero_le _) (mem_univ l)) (Nat.le_add_left _ _)

variable (W : ι → D → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (hd : ∀ i, (rowSupport E i).card ≤ d)
    (p : SparseProjections L E (realVec θ) e (fun _ => true) t u)

lemma two_le_scalarBits (q : ℚ) : 2 ≤ scalarBits q := by
  unfold scalarBits; omega

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
/-- The bottom layer alone already pays for the number of compiled factors it contributes. -/
lemma card_mul_le_data (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) :
    Fintype.card ι * (Fintype.card D + 1) + Fintype.card K * (Fintype.card ι + 1) ≤
      dataBits W θ β τ := by
  have h1 : Fintype.card ι * (Fintype.card D + 1) ≤
      ∑ i, (scalarBits (θ i) + ∑ j, scalarBits (W i j)) := by
    refine le_trans ?_ (Finset.sum_le_sum (f := fun _ : ι => 2 + 2 * Fintype.card D)
      (g := fun i => scalarBits (θ i) + ∑ j, scalarBits (W i j)) fun i _ => ?_)
    · rw [Finset.sum_const, card_univ, smul_eq_mul]
      have := Fintype.card D
      nlinarith [Fintype.card_pos_iff (α := ι), Nat.zero_le (Fintype.card ι)]
    · have : (2 * Fintype.card D) ≤ ∑ j, scalarBits (W i j) := by
        calc 2 * Fintype.card D = ∑ _j : D, 2 := by
              rw [Finset.sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ j, scalarBits (W i j) :=
              Finset.sum_le_sum fun j _ => two_le_scalarBits _
      have := two_le_scalarBits (θ i)
      omega
  have h2 : Fintype.card K * (Fintype.card ι + 1) ≤
      ∑ l, (scalarBits (τ l) + ∑ i, scalarBits (β l i)) := by
    refine le_trans ?_ (Finset.sum_le_sum (f := fun _ : K => 2 + 2 * Fintype.card ι)
      (g := fun l => scalarBits (τ l) + ∑ i, scalarBits (β l i)) fun l _ => ?_)
    · rw [Finset.sum_const, card_univ, smul_eq_mul]
      nlinarith [Nat.zero_le (Fintype.card K)]
    · have : (2 * Fintype.card ι) ≤ ∑ i, scalarBits (β l i) := by
        calc 2 * Fintype.card ι = ∑ _i : ι, 2 := by
              rw [Finset.sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i, scalarBits (β l i) :=
              Finset.sum_le_sum fun i _ => two_le_scalarBits _
      have := two_le_scalarBits (τ l)
      omega
  unfold dataBits
  omega

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
lemma rows_le_data (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) :
    Fintype.card ι ≤ dataBits W θ β τ ∧ Fintype.card K ≤ dataBits W θ β τ := by
  have h := card_mul_le_data W θ β τ
  rw [Nat.mul_succ, Nat.mul_succ] at h
  omega

/-- The identity substitution of the bottom layer: charge the word lookup and visit. -/
def cidBits (x : D → Bool) (r : D) : Counted Bool := ⟨x r, Fintype.card D + 1⟩

/-- **The instrumented twin of the substituted guard scores.** `cy` is the instrumented
Boolean table of the patched second layer. -/
def gscore (z : Term L) (a : SparseKey E z.1.val)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = patchBits p z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb)
    (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb) :
    CScore (fun _ : D => Bool) (max 1 d) (column D (I := z.1.val) (K := K))
      (dataBits W θ β τ + 1) (subB n (dataBits W θ β τ) (n + cb)) where
  score := tables W β τ hd p z a
  cscope := fun k => match k with
    | .inl _ => fun j => ⟨j.elim ∅ (fun u => {u}), matrixReads (dataBits W θ β τ) n⟩
    | .inr _ => fun j => ⟨j.elim ∅ (rowSupport E), matrixReads (dataBits W θ β τ) n⟩
  scope_val := by rintro (_ | _) j <;> rfl
  scope_cost := by rintro (_ | _) j <;> exact subB_reads _ _ _
  widthPrice := dataBits W θ β τ + 1
  width_le := subB_width _ _ _
  cval := fun k => match k with
    | .inl i => csubVal W θ (panelOrder D) cidBits i.val
    | .inr l => csubVal β τ (panelOrder ι) cy l
  val_val := by
    rintro (i | l) j x
    · exact csubVal_val W θ (panelOrder D) cidBits (fun _ _ => rfl) i.val j x
    · exact csubVal_val β τ (panelOrder ι) cy hcy l j x
  val_cost := by
    rintro (i | l) j x
    · exact csubVal_cost W θ (panelOrder D) cidBits (rows_le_data W θ β τ).1
        ((panelOrder D).length.le.trans hD) (fun _ _ => Nat.add_le_add hD hcb) i.val
        (dataBits_bottom W θ β τ i.val) j x
    · exact csubVal_cost β τ (panelOrder ι) cy (rows_le_data W θ β τ).2
        ((panelOrder ι).length.le.trans hι) (fun x r => (hcyc x r).trans (Nat.le_add_left _ _)) l
        (dataBits_top W θ β τ l) j x
  val_abs := by
    rintro (i | l) j x
    · exact (clear_abs W θ i.val j x).trans
        (scoreBound_le W θ i.val (dataBits_bottom W θ β τ i.val))
    · exact (clear_abs β τ l j (patchBits p z a x)).trans
        (scoreBound_le β τ l (dataBits_top W θ β τ l))

/-! ### The explicit input size and the closed cost -/

/-- Explicit input size of one substituted panel call: the coordinates, the two layers of
rational data, the marginals and the accuracy. -/
def execSize (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (μ : D → Bool → ℚ) (δ : ℚ) : ℕ :=
  2 + Fintype.card D + Fintype.card ι + Fintype.card K +
    (∑ j, ∑ v, scalarBits (μ j v)) + dataBits W θ β τ + scalarBits δ

/-! ### Counting the index types of one call -/

omit [DecidableEq ι] in
lemma card_coe_le (I : Finset ι) : Fintype.card ↥I ≤ Fintype.card ι := by
  rw [Fintype.card_coe, ← Finset.card_univ]
  exact Finset.card_le_univ I

omit [DecidableEq D] [DecidableEq ι] [Fintype K] [DecidableEq K] in
lemma card_column_inl (I : Finset ι) (i : ↥I) :
    Fintype.card (column D (K := K) (I := I) (Sum.inl i)) = Fintype.card D + 1 :=
  Fintype.card_option

omit [DecidableEq D] [DecidableEq ι] [Fintype K] [DecidableEq K] in
lemma card_column_inr (I : Finset ι) (l : K) :
    Fintype.card (column D (K := K) (I := I) (Sum.inr l)) = Fintype.card ι + 1 :=
  Fintype.card_option

omit [DecidableEq ι] [DecidableEq K] in
lemma card_label (I : Finset ι) :
    Fintype.card (Label I K) ≤ Fintype.card ι + Fintype.card K := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add_right (card_coe_le I) _

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
lemma card_sigma_column_le (I : Finset ι) :
    Fintype.card (Σ k : Label I K, column D k) ≤
      Fintype.card ι * (Fintype.card D + 1) + Fintype.card K * (Fintype.card ι + 1) := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · rw [Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset ↥I)) => card_column_inl I i),
      Finset.sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_coe_le I)
  · rw [Finset.sum_congr rfl (fun l (_ : l ∈ (univ : Finset K)) => card_column_inr (D := D) I l),
      Finset.sum_const, card_univ, smul_eq_mul]

/-! ### The clocked guard panel call -/

variable (μ : D → Bool → ℚ) {δ : ℚ}

/-- **The clocked twin of `GuardPanel.run` on the substituted scores.** -/
def cguard (hδ : 0 < δ) (z : Term L) (a : SparseKey E z.1.val)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = patchBits p z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb) :=
  (gscore W β τ hd p z a cy hcy hcb hD hι hcyc).cexecute μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits W β τ θ z.1.val) hδ

/-- The value of the clocked call: the very word list of `GuardPanel.run`, together with the
original answers of the substituted comparisons on each of those words. -/
theorem cguard_val (hδ : 0 < δ) (z : Term L) (a : SparseKey E z.1.val)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = patchBits p z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb) :
    (cguard W β τ hd p μ hδ z a cy hcy hcb hD hι hcyc).val.1 =
      (run μ (panelBits W β τ θ z.1.val) hδ (tables W β τ hd p z a)).1 ∧
    ∀ j k, (cguard W β τ hd p μ hδ z a cy hcy hcb hD hι hcyc).val.2 j k =
      answers (scores (tables W β τ hd p z a)
        ((run μ (panelBits W β τ θ z.1.val) hδ (tables W β τ hd p z a)).1 j)) k :=
  (gscore W β τ hd p z a cy hcy hcb hD hι hcyc).cexecute_val μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits W β τ θ z.1.val) hδ

section Size
variable (z : Term L)

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
/-- The bits of all comparison widths of one call are paid for by the rational data. -/
lemma sum_panelBits_le :
    (∑ k, panelBits W β τ θ z.1.val k) ≤ dataBits W θ β τ := by
  rw [Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset ↥z.1.val)) =>
      show panelBits W β τ θ z.1.val (Sum.inl i) ≤
        scalarBits (θ i.val) + ∑ j, scalarBits (W i.val j) from
        Nat.le_of_add_le_add_right (bits_le W θ i.val))) ?_
    rw [Finset.sum_coe_sort z.1.val (fun i => scalarBits (θ i) + ∑ j, scalarBits (W i j))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ z.1.val)
  · exact Finset.sum_le_sum (fun l (_ : l ∈ (univ : Finset K)) =>
      show panelBits W β τ θ z.1.val (Sum.inr l) ≤
        scalarBits (τ l) + ∑ i, scalarBits (β l i) from
        Nat.le_of_add_le_add_right (bits_le β τ l))

end Size

/-- **The bit cost of the clocked guard panel call.** -/
theorem guard_execute_bit_cost (hδ : 0 < δ) (z : Term L) (a : SparseKey E z.1.val)
    (cy : (D → Bool) → ι → Counted Bool)
    (hcy : ∀ x i, (cy x i).val = patchBits p z a x i)
    {n cb : ℕ} (hcb : 1 ≤ cb) (hD : Fintype.card D ≤ n) (hι : Fintype.card ι ≤ n)
    (hcyc : ∀ x i, (cy x i).cost ≤ cb)
    (hn : n ≤ execSize W θ β τ μ δ) (hcbL : cb ≤ (execSize W θ β τ μ δ) ^ 5) :
    (cguard W β τ hd p μ hδ z a cy hcy hcb hD hι hcyc).cost ≤
      (execSize W θ β τ μ δ + ⌈1/δ⌉₊ +
        PanelCost.size (panelBits W β τ θ z.1.val)) ^ (18620 * 2 ^ (max 1 d)) := by
  set L := execSize W θ β τ μ δ with hL
  have hdata : dataBits W θ β τ ≤ L := by rw [hL]; unfold execSize; omega
  have hL2 : 2 ≤ L := by rw [hL]; unfold execSize; omega
  have hcardD : Fintype.card D ≤ L := by rw [hL]; unfold execSize; omega
  have hcardi : Fintype.card ι ≤ L := by rw [hL]; unfold execSize; omega
  have hcardK : Fintype.card K ≤ L := by rw [hL]; unfold execSize; omega
  have heps : scalarBits δ ≤ L := by rw [hL]; unfold execSize; omega
  have hD1 : Fintype.card D + 1 ≤ L := by rw [hL]; unfold execSize; omega
  have hi1 : Fintype.card ι + 1 ≤ L := by rw [hL]; unfold execSize; omega
  have hiK : Fintype.card ι + Fintype.card K ≤ L := by rw [hL]; unfold execSize; omega
  have hmu : ∀ j v, scalarBits (μ j v) ≤ L := by
    intro j v
    have h1 : scalarBits (μ j v) ≤ ∑ v', scalarBits (μ j v') :=
      single_le_sum (f := fun v' => scalarBits (μ j v')) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have h2 : (∑ v', scalarBits (μ j v')) ≤ ∑ j', ∑ v', scalarBits (μ j' v') :=
      single_le_sum (f := fun j' => ∑ v', scalarBits (μ j' v')) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
    rw [hL]; unfold execSize; omega
  refine (((gscore W β τ hd p z a cy hcy hcb hD hι hcyc).cexecute_cost_le μ (fun _ => letters)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (fun k => panelOrder (column D k)) (panelBits W β τ θ z.1.val) hδ L hL2 ?_ ?_ ?_ ?_ ?_ ?_
    heps ?_ ?_ ?_)).trans (le_refl _)
  · exact hcardD
  · rw [Order.length]
    exact (card_label (K := K) z.1.val).trans hiK
  · intro _
    rw [Roster.length]
    simpa using hL2
  · exact hmu
  · intro k
    rw [Order.length]
    cases k with
    | inl i => rw [card_column_inl]; omega
    | inr l => rw [card_column_inr]; exact hi1
  · rw [Order.length]
    refine (card_sigma_column_le (D := D) (K := K) z.1.val).trans ?_
    exact (card_mul_le_data W θ β τ).trans hdata
  · refine le_trans (sum_panelBits_le W β τ z) (hdata.trans ?_)
    exact Nat.le_self_pow (by decide) L
  · have : L + 1 ≤ L^2 := by nlinarith
    omega
  · have : Fact (2 ≤ L) := ⟨hL2⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 n 1 0 := ⟨by simpa using hn⟩
    have : Pw L 1 (dataBits W θ β τ) 1 0 := ⟨by simpa using hdata⟩
    have : Pw L 1 cb 5 0 := ⟨by simpa using hcbL⟩
    exact Pw.bound1 L _ hL2 (by decide)

/-- The number of words the clocked guard panel call returns. -/
theorem guard_execute_length (hδ : 0 < δ) (z : Term L) :
    ProductPanel.CScore.ecount (panelOrder D)
        (panelOrder (Label z.1.val K)) (panelBits W β τ θ z.1.val) hδ ≤
      (execSize W θ β τ μ δ + ⌈1/δ⌉₊ +
        PanelCost.size (panelBits W β τ θ z.1.val)) ^ 266 := by
  set L := execSize W θ β τ μ δ with hL
  have hdata : dataBits W θ β τ ≤ L := by rw [hL]; unfold execSize; omega
  have hL2 : 2 ≤ L := by rw [hL]; unfold execSize; omega
  have hcardD : Fintype.card D ≤ L := by rw [hL]; unfold execSize; omega
  have hiK : Fintype.card ι + Fintype.card K ≤ L := by rw [hL]; unfold execSize; omega
  have heps : scalarBits δ ≤ L := by rw [hL]; unfold execSize; omega
  refine ProductPanel.CScore.ecount_le (vb := 0) (cq := 0)
    (panelOrder D) (panelOrder (Label z.1.val K)) (panelOrder (Σ k, column D k))
    (panelBits W β τ θ z.1.val) hδ L hL2 hcardD ?_ ?_ heps ?_ (Nat.zero_le _) (Nat.zero_le _)
  · rw [Order.length]
    exact (card_label (K := K) z.1.val).trans hiK
  · rw [Order.length]
    refine (card_sigma_column_le (D := D) (K := K) z.1.val).trans ?_
    exact (card_mul_le_data W θ β τ).trans hdata
  · refine le_trans (sum_panelBits_le W β τ z) (hdata.trans ?_)
    exact Nat.le_self_pow (by decide) L

end
end Gcost
end ThresholdCounting.ProjectionGuard
