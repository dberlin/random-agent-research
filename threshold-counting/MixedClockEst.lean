module

public import MixedClockTest
public import ClockPhase

@[expose] public section

/-!
# Instrumented estimators of Theorem 6

* `cphase`: the phase precision `log₂ ⌈1/δ⌉ + 1` (one division, one ceiling, halvings);
* `cdround`: dyadic rounding (powers of two, one product, one floor, one division);
* `cempEst`: the empirical estimate of a child mean on a recursive list (the angle at every
  word, the rational phase, the sum, the division and the rounding);
* `ctermEst`: the terminal estimate: the scalar phase and the reduced turns of the request, the
  relabeled request, the call of the mean algorithm (charged its own cost), the rounding.

Each twin returns exactly the value of the mathematical estimator of the represented test.
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

/-! ### Scalars -/

def cphase (δ : ℚ) : Counted ℕ := do
  let a ← cdiv 1 δ
  let c ← cceil a
  let l ← clog2 c c
  naddc l 1

lemma cphase_val (δ : ℚ) : (cphase δ).val = phasePrecision δ := by
  simp [cphase, cceil_val, clog2_val _ _ le_rfl, phasePrecision]

lemma ceil_inv_le {δ : ℚ} {G : ℕ} (hd : Fits δ G) (hp : 0 < δ) : ⌈1 / δ⌉₊ ≤ 2 ^ (G + 1) := by
  have h := (Fits.one.div hd).abs_le
  rw [zero_add, abs_of_pos (by positivity)] at h
  rw [Nat.ceil_le]
  push_cast
  calc 1 / δ ≤ 2 ^ G := h
    _ ≤ 2 ^ (G + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ G)

lemma phasePrecision_bits {δ : ℚ} {G : ℕ} (hd : Fits δ G) (hp : 0 < δ) :
    phasePrecision δ ≤ G + 2 := by
  have h := Nat.log_mono_right (b := 2) (ceil_inv_le hd hp)
  rw [Nat.log_pow (by norm_num)] at h
  unfold phasePrecision; omega

abbrev phaseB (G : ℕ) : ℕ := opB G + (8 * G + 13) ^ 2 + (G + 2) * (3 * opB (G + 1)) + opB (G + 1)

lemma cphase_cost {δ : ℚ} {G : ℕ} (hd : Fits δ G) (hp : 0 < δ) : (cphase δ).cost ≤ phaseB G := by
  have c1 := opCost_fits (Fits.one.mono (Nat.zero_le G)) hd
  have f1 : Fits (1 / δ) G := by simpa using Fits.one.div hd
  have c2 := cceil_cost_le f1
  have hc := ceil_inv_le hd hp
  have c3 := clog2_cost ⌈1 / δ⌉₊ ⌈1 / δ⌉₊ hc
  have hl := Nat.log_mono_right (b := 2) hc
  rw [Nat.log_pow (by norm_num)] at hl
  have c3' : (Nat.log 2 ⌈1 / δ⌉₊ + 1) * (3 * opB (G + 1)) ≤ (G + 2) * (3 * opB (G + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have c4 := opCost_nat (hl.trans (Nat.lt_two_pow_self (n := G + 1)).le)
    (Nat.one_le_two_pow (n := G + 1))
  simp only [cphase, bind_cost, cdiv_cost, cceil_val, naddc_cost, cdiv_val, phaseB]
  rw [clog2_val _ _ le_rfl]
  omega

def cdround (k : ℕ) (q : ℚ) : Counted ℚ := do
  let P ← cpow 2 k
  let a ← cmul q P
  let f ← cfloor a
  cdiv f P

lemma cdround_val (k : ℕ) (q : ℚ) : (cdround k q).val = dround k q := by
  simp [cdround, cpow_val, cfloor_val, dround]

lemma fits_two_pow (k : ℕ) : Fits ((2 : ℚ) ^ k) k := by simpa using Fits.two.pow k

lemma dround_fits {q : ℚ} {b : ℕ} (hq : Fits q b) (k : ℕ) : Fits (dround k q) (b + 2 * k + 1) := by
  have h := (fits_floor (hq.mul (fits_two_pow k))).div (fits_two_pow k)
  unfold dround
  exact h.mono (by omega)

abbrev droundB (b k : ℕ) : ℕ := powB 1 k + opB (b + k) + (8 * (b + k) + 13) ^ 2 + opB (b + k + 1)

lemma cdround_cost {q : ℚ} {b : ℕ} (hq : Fits q b) (k : ℕ) : (cdround k q).cost ≤ droundB b k := by
  have c1 := cpow_cost Fits.two (k := k) (K := k) le_rfl
  have c2 := opCost_fits (hq.mono (Nat.le_add_right b k)) ((fits_two_pow k).mono (Nat.le_add_left k b))
  have c3 := cfloor_cost_le (hq.mul (fits_two_pow k))
  have c4 := opCost_fits (fits_floor (hq.mul (fits_two_pow k)))
    ((fits_two_pow k).mono (by omega : k ≤ b + k + 1))
  simp only [cdround, bind_cost, cpow_val, cmul_cost, cdiv_cost, cfloor_val, cmul_val] at c3 ⊢
  unfold droundB; omega

/-! ### Table sums -/

variable {I J M R0 : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype M] [DecidableEq M]
variable (io : Order I) (jo : Order J) (mo : Order M)

/-- The table part of the angle of a stored test at a word. -/
def ctabSum (reval : R0 → J → Bits I → Counted ℚ) (t : MT R0 I M) (y : Bits I) : Counted ℚ :=
  csum (fun τ => do
      tick (io.items.length * (io.items.length + 1))
      let v ← csum (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items
      cmul (sg τ.1) v) t.terms

omit [Fintype I] [Fintype M] [DecidableEq M] in
lemma ctabSum_val {F0 : R0 → Test I J M} {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (y : Bits I) :
    (ctabSum io jo reval t y).val = ∑ j, (G.tab j).angle y := by
  simp only [ctabSum, bind_val, csum_val, cmul_val, tick, hr, Order.sum_eq', h.1]
  exact list_sum_comm _ _ _

abbrev tabB (n nj len c0 e0 : ℕ) : ℕ :=
  sumB len (chiB n + sumB nj c0 e0 + opB (tangV nj e0)) (tangV nj e0)
abbrev tabS (nj len e0 : ℕ) : ℕ := (tangV nj e0 + 1) * len

omit [Fintype I] [Fintype J] [Fintype M] [DecidableEq M] in
lemma ctabSum_spec {reval : R0 → J → Bits I → Counted ℚ} {c0 e0 : ℕ}
    (hc : ∀ r j y, (reval r j y).cost ≤ c0) (hf : ∀ r j y, Fits (reval r j y).val e0)
    {t : MT R0 I M} {len : ℕ} (hl : t.terms.length ≤ len) (y : Bits I) :
    (ctabSum io jo reval t y).cost ≤ tabB io.items.length jo.items.length len c0 e0 ∧
    Fits (ctabSum io jo reval t y).val (tabS jo.items.length len e0) := by
  have inner := fun (τ : Bool × Finset I × Bits I) =>
    csum_fits' (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items (L := jo.items.length)
      le_rfl (fun j _ => hf _ _ _)
  have innerc := fun (τ : Bool × Finset I × Bits I) =>
    csum_cost' (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items (L := jo.items.length)
      le_rfl (fun j _ => hc _ _ _) (fun j _ => hf _ _ _)
  let tf := fun τ : Bool × Finset I × Bits I => (do
      tick (io.items.length * (io.items.length + 1))
      let v ← csum (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items
      cmul (sg τ.1) v : Counted ℚ)
  have tfits : ∀ τ, Fits (tf τ).val (tangV jo.items.length e0) := fun τ => by
    have := (sg_fits τ.1).mul (inner τ)
    simpa [tf] using this
  have tcost : ∀ τ, (tf τ).cost ≤ chiB io.items.length + sumB jo.items.length c0 e0 +
      opB (tangV jo.items.length e0) := fun τ => by
    have a := innerc τ
    have b := opCost_fits ((sg_fits τ.1).mono (Nat.zero_le _)) (inner τ)
    simp only [tf, bind_cost, tick_cost, cmul_cost, chiB, tangV] at b ⊢
    omega
  exact ⟨csum_cost' tf t.terms hl (fun τ _ => tcost τ) (fun τ _ => tfits τ),
    csum_fits' tf t.terms hl (fun τ _ => tfits τ)⟩

/-! ### Empirical estimate -/

variable {p : I → ℚ}

/-- Instrumented `empEst`. -/
def cempEst (reval : R0 → J → Bits I → Counted ℚ) (γ : ℚ) {m : ℕ} (D : Fin m → Word (Sup p))
    (t : MT R0 I M) : Counted ℚ := do
  tick (SizedRun.storeReads m)
  let g ← cdiv γ 4
  let k ← cphase g
  let s ← csum (fun j => do
      let a ← cangle io jo mo reval t (emb (D j))
      let z ← crationalTurn k a
      pure z.1) (List.finRange m)
  let q ← cdiv s m
  cdround k q

omit [Fintype I] [DecidableEq M] in
lemma cempEst_val {F0 : R0 → Test I J M} {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (γ : ℚ) {m : ℕ} (D : Fin m → Word (Sup p)) :
    (cempEst io jo mo reval γ D t).val = empEst γ D G := by
  simp only [cempEst, bind_val, cdiv_val, cphase_val, csum_val, pure_val, crationalTurn_val,
    cangle_val io jo mo hr h, cdround_val, empEst]

abbrev empB (n nj nm len e c0 e0 rb m k : ℕ) : ℕ :=
  SizedRun.storeReads m + opB (rb + 2) + phaseB (rb + 2) +
    sumB m (tangB n nj nm len e c0 e0 + turnB k (tangS nj nm len e e0))
      (turnS k (tangS nj nm len e e0)) +
    opB ((turnS k (tangS nj nm len e e0) + 1) * m + m) +
    droundB ((turnS k (tangS nj nm len e e0) + 1) * m + m) k
abbrev empS (nj nm len e e0 m k : ℕ) : ℕ :=
  (turnS k (tangS nj nm len e e0) + 1) * m + m + 2 * k + 1

omit [Fintype I] [Fintype J] [Fintype M] [DecidableEq M] in
lemma cempEst_spec {reval : R0 → J → Bits I → Counted ℚ} {c0 e0 : ℕ}
    (hc : ∀ r j y, (reval r j y).cost ≤ c0) (hf : ∀ r j y, Fits (reval r j y).val e0)
    {t : MT R0 I M} {len e : ℕ} (h : MBd t len e) {γ : ℚ} {rb : ℕ} (hγ : Fits γ rb)
    (hp : 0 < γ) {m : ℕ} (D : Fin m → Word (Sup p)) :
    (cempEst io jo mo reval γ D t).cost ≤ empB io.items.length jo.items.length mo.items.length
      len e c0 e0 rb m (phasePrecision (γ / 4)) ∧
    Fits (cempEst io jo mo reval γ D t).val
      (empS jo.items.length mo.items.length len e e0 m (phasePrecision (γ / 4))) := by
  set k := phasePrecision (γ / 4) with hk
  have fg : Fits (γ / 4) (rb + 2) := hγ.div fits_four
  have c1 := opCost_fits (hγ.mono (Nat.le_add_right rb 2)) (fits_four.mono (Nat.le_add_left 2 rb))
  have c2 := cphase_cost fg (by positivity)
  let f := fun j : Fin m => (do
      let a ← cangle io jo mo reval t (emb (D j))
      let z ← crationalTurn k a
      pure z.1 : Counted ℚ)
  have ff : ∀ j, Fits (f j).val (turnS k (tangS jo.items.length mo.items.length len e e0)) := fun j => by
    have := (crationalTurn_fits k (cangle_spec io jo mo hc hf h (emb (D j))).2).1
    simpa [f] using this
  have fc : ∀ j, (f j).cost ≤ tangB io.items.length jo.items.length mo.items.length len e c0 e0 +
      turnB k (tangS jo.items.length mo.items.length len e e0) := fun j => by
    have a := (cangle_spec io jo mo hc hf h (emb (D j))).1
    have b' := crationalTurn_cost k (cangle_spec io jo mo hc hf h (emb (D j))).2
    simp only [f, bind_cost, pure_cost]
    omega
  have hlen : (List.finRange m).length ≤ m := by simp
  have sf := csum_fits' f (List.finRange m) hlen (fun j _ => ff j)
  have sc := csum_cost' f (List.finRange m) hlen (fun j _ => fc j) (fun j _ => ff j)
  have qf := sf.div (Fits.natSelf m)
  have c3 := opCost_fits (sf.mono (Nat.le_add_right _ m))
    ((Fits.natSelf m).mono (Nat.le_add_left m _))
  have c4 := cdround_cost qf k
  have rf := dround_fits qf k
  have ek : (cphase (γ / 4)).val = k := cphase_val _
  constructor
  · simp only [cempEst, bind_cost, tick_cost, cdiv_cost, cdiv_val, ek, empB]
    simp only [f] at sc c3 c4
    omega
  · simp only [cempEst, bind_val, cdiv_val, ek, cdround_val]
    simpa [f, empS] using rf

/-! ### Terminal estimate -/

/-- Instrumented `termConst`. -/
def ctermConst (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M) (t : MT R0 I M) :
    Counted ℚ := do
  let s ← ctabSum io jo reval t (fun _ => false)
  let r ← csum (fun a => (⟨if a ∈ ex then (t.rots a).u / 2 else 0,
      2 * mo.items.length + (if a ∈ ex then opCost (t.rots a).u 2 else 0)⟩ : Counted ℚ)) mo.items
  let x ← cadd s r
  cfract x

omit [Fintype I] in
lemma ctermConst_val {F0 : R0 → Test I J M} {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (ex : Finset M) :
    (ctermConst io jo mo reval ex t).val = termConst ex G := by
  simp only [ctermConst, bind_val, cadd_val, cfract_val, csum_val, ctabSum_val io jo hr h,
    Order.sum_eq', termConst, h.2]
  congr 2
  rw [sum_ite_mem, univ_inter]

/-- Instrumented `redTurn`. -/
def credTurn (u : ℚ) : Counted ℚ := do
  let h ← cdiv u 2
  let f ← cfract h
  cmul 2 f

lemma credTurn_val (u : ℚ) : (credTurn u).val = redTurn u := by
  simp [credTurn, cfract_val, redTurn]

/-- Instrumented `termRots`. -/
def ctermRots (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M) (t : MT R0 I M) :
    Counted (List (Finset I × ℚ)) := do
  let tc ← ctermConst io jo mo reval ex t
  let c2 ← cmul 2 tc
  tick (mo.items.length * (2 * mo.items.length + 1))
  let rs ← cmapM (fun a => do
      let r ← credTurn (t.rots a).u
      pure ((t.rots a).mask, r)) (mo.items.filter fun a => a ∉ ex)
  tick 1
  pure ((∅, c2) :: rs)

omit [Fintype I] in
lemma ctermRots_val {F0 : R0 → Test I J M} {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (ex : Finset M) :
    (ctermRots io jo mo reval ex t).val = termRots mo ex G := by
  simp only [ctermRots, bind_val, cmul_val, ctermConst_val io jo mo hr h, tick, pure_val,
    cmapM_val, credTurn_val, termRots, h.2]

variable {R : ℕ}

/-- Instrumented `termEst`: the request is built (relabeling every mask and the probabilities
through the order, `n (n+1)` per list cell) and the mean algorithm is run, charged its cost. -/
def ctermEst (O : MeanOracle R) (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M)
    (p : I → ℚ) (γ : ℚ) (t : MT R0 I M) : Counted ℚ := do
  let ξ ← cdiv γ 2
  let rots ← ctermRots io jo mo reval ex t
  tick ((rots.length + 1) * (io.items.length * (io.items.length + 1)))
  let z ← O.run _ (orderRequest io p rots ξ)
  let k ← cphase ξ
  cdround k z.1

omit [Fintype I] in
lemma ctermEst_val (O : MeanOracle R) {F0 : R0 → Test I J M}
    {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (ex : Finset M) (p : I → ℚ) (γ : ℚ) :
    (ctermEst io jo mo O reval ex p γ t).val = termEst O io mo ex p γ G := by
  simp only [ctermEst, bind_val, cdiv_val, ctermRots_val io jo mo hr h, tick, cphase_val,
    cdround_val, termEst]

/-! ### Costs of the terminal estimate -/

abbrev tcX (nj nm len e e0 : ℕ) : ℕ := tabS nj len e0 + (e + 2) * nm + 1
abbrev tcB (n nj nm len e c0 e0 : ℕ) : ℕ :=
  tabB n nj len c0 e0 + sumB nm (2 * nm + opB (e + 1)) (e + 1) + opB (tcX nj nm len e e0) +
    2 * (4 * (tcX nj nm len e e0 + 1) + 5) ^ 2

section costs
variable {reval : R0 → J → Bits I → Counted ℚ} {c0 e0 : ℕ}

omit [Fintype I] [Fintype J] [Fintype M] in
lemma ctermConst_spec (hc : ∀ r j y, (reval r j y).cost ≤ c0)
    (hf : ∀ r j y, Fits (reval r j y).val e0) {t : MT R0 I M} {len e : ℕ} (h : MBd t len e)
    (ex : Finset M) :
    (ctermConst io jo mo reval ex t).cost ≤
      tcB io.items.length jo.items.length mo.items.length len e c0 e0 ∧
    Fits (ctermConst io jo mo reval ex t).val (tcX jo.items.length mo.items.length len e e0) := by
  obtain ⟨sc, sf⟩ := ctabSum_spec io jo hc hf h.1 (fun _ => false)
  let rf := fun a : M => (⟨if a ∈ ex then (t.rots a).u / 2 else 0,
      2 * mo.items.length + (if a ∈ ex then opCost (t.rots a).u 2 else 0)⟩ : Counted ℚ)
  have rff : ∀ a, Fits (rf a).val (e + 1) := fun a => by
    simp only [rf]
    split
    · exact (h.2 a).div Fits.two
    · exact Fits.zero
  have rfc : ∀ a, (rf a).cost ≤ 2 * mo.items.length + opB (e + 1) := fun a => by
    simp only [rf]
    split
    · have := opCost_fits ((h.2 a).mono (by omega : e ≤ e + 1)) (Fits.two.mono (by omega))
      omega
    · omega
  have rs := csum_fits' rf mo.items (L := mo.items.length) le_rfl (fun a _ => rff a)
  have rc := csum_cost' rf mo.items (L := mo.items.length) le_rfl (fun a _ => rfc a)
    (fun a _ => rff a)
  have ex2 : (e + 1 + 1) * mo.items.length = (e + 2) * mo.items.length := by ring
  have xf := sf.add rs
  have c3 := opCost_fits (sf.mono (by unfold tcX; omega :
      tabS jo.items.length len e0 ≤ tcX jo.items.length mo.items.length len e e0))
    (rs.mono (by unfold tcX; omega :
      (e + 1 + 1) * mo.items.length ≤ tcX jo.items.length mo.items.length len e e0))
  have xf' : Fits ((ctabSum io jo reval t fun _ => false).val + (csum rf mo.items).val)
      (tcX jo.items.length mo.items.length len e e0) := xf.mono (by unfold tcX; omega)
  have c4 := cfract_cost xf' (G := tcX jo.items.length mo.items.length len e e0 + 1) le_rfl
  constructor
  · simp only [ctermConst, bind_cost, cadd_cost, cadd_val, tcB]
    simp only [rf] at rc c3 c4
    omega
  · simp only [ctermConst, bind_val, cadd_val, cfract_val]
    exact fits_fract xf'

abbrev redB (e : ℕ) : ℕ := 2 * opB (e + 1) + 2 * (4 * (e + 2) + 5) ^ 2

lemma credTurn_spec {u : ℚ} {e : ℕ} (hu : Fits u e) :
    (credTurn u).cost ≤ redB e ∧ Fits (credTurn u).val (e + 2) := by
  have f1 : Fits (u / 2) (e + 1) := hu.div Fits.two
  have c1 := opCost_fits (hu.mono (by omega : e ≤ e + 1)) (Fits.two.mono (by omega))
  have c2 := cfract_cost f1 (G := e + 2) le_rfl
  have c3 := opCost_fits (Fits.two.mono (by omega : 1 ≤ e + 1)) (fits_fract f1)
  constructor
  · simp only [credTurn, bind_cost, cdiv_cost, cmul_cost, cdiv_val, cfract_val, redB] at c2 ⊢
    omega
  · simp only [credTurn, bind_val, cdiv_val, cmul_val, cfract_val]
    exact (Fits.two.mul (fits_fract f1)).mono (by omega)

abbrev rotsB (n nj nm len e c0 e0 : ℕ) : ℕ :=
  tcB n nj nm len e c0 e0 + opB (tcX nj nm len e e0) + nm * (2 * nm + 1) + nm * (redB e + 1) + 1

omit [Fintype I] [Fintype J] [Fintype M] in
lemma ctermRots_cost {t : MT R0 I M} {len e : ℕ} (hc : ∀ r j y, (reval r j y).cost ≤ c0)
    (hf : ∀ r j y, Fits (reval r j y).val e0) (h : MBd t len e) (ex : Finset M) :
    (ctermRots io jo mo reval ex t).cost ≤
      rotsB io.items.length jo.items.length mo.items.length len e c0 e0 := by
  obtain ⟨c1, f1⟩ := ctermConst_spec io jo mo hc hf h ex
  have c2 := opCost_fits (Fits.two.mono (by unfold tcX; omega :
      1 ≤ tcX jo.items.length mo.items.length len e e0)) f1
  have c3 := cmapM_cost (fun a => (do
      let r ← credTurn (t.rots a).u
      pure ((t.rots a).mask, r) : Counted (Finset I × ℚ))) (mo.items.filter fun a => a ∉ ex)
    (c := redB e) (fun a _ => by simpa using (credTurn_spec (h.2 a)).1)
  have hl : (mo.items.filter fun a => a ∉ ex).length ≤ mo.items.length := List.length_filter_le _ _
  have c3' := c3.trans (Nat.mul_le_mul_right _ hl)
  simp only [ctermRots, bind_cost, cmul_cost, tick_cost, pure_cost, rotsB]
  omega

omit [Fintype I] [Fintype J] [Fintype M] in
lemma ctermRots_length (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M) (t : MT R0 I M) :
    (ctermRots io jo mo reval ex t).val.length ≤ mo.items.length + 1 := by
  simp only [ctermRots, bind_val, pure_val, cmapM_val, List.length_cons, List.length_map]
  have := List.length_filter_le (fun a => decide (a ∉ ex)) mo.items
  omega

omit [Fintype I] [Fintype J] [Fintype M] in
lemma ctermRots_fits {t : MT R0 I M} {len e : ℕ} (hc : ∀ r j y, (reval r j y).cost ≤ c0)
    (hf : ∀ r j y, Fits (reval r j y).val e0) (h : MBd t len e) (ex : Finset M) :
    ∀ x ∈ (ctermRots io jo mo reval ex t).val,
      Fits x.2 (tcX jo.items.length mo.items.length len e e0 + e + 2) := by
  obtain ⟨-, f1⟩ := ctermConst_spec io jo mo hc hf h ex
  intro x hx
  simp only [ctermRots, bind_val, pure_val, cmapM_val, List.mem_cons, List.mem_map,
    List.mem_filter] at hx
  rcases hx with rfl | ⟨a, -, rfl⟩
  · simp only [cmul_val]
    exact (Fits.two.mul f1).mono (by omega)
  · exact (credTurn_spec (h.2 a)).2.mono (by omega)

omit [Fintype I] in
/-- Size of the relabeled request. -/
lemma orderRequest_size_le (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ) {pB G Gx L : ℕ}
    (hp : ∀ i, scalarBits (p i) ≤ pB) (hl : rots.length ≤ L) (hr : ∀ x ∈ rots, Fits x.2 G)
    (hx : Fits ξ Gx) :
    (orderRequest io p rots ξ).size ≤
      2 + io.items.length + io.items.length * pB +
        L * (io.items.length * Request.indexBits io.items.length + 2 * (G + 1) + 1) + 2 * (Gx + 1) := by
  unfold Request.size orderRequest
  simp only
  have h1 : (∑ k : Fin io.items.length, scalarBits (p (orderEquiv io k))) ≤
      io.items.length * pB := by
    calc _ ≤ ∑ _k : Fin io.items.length, pB := sum_le_sum fun k _ => hp _
      _ = _ := by simp
  have h2 := List.sum_map_le_mul (rots.map fun t => (t.1.map (orderEquiv io).symm.toEmbedding, t.2))
    (fun t => t.1.card * Request.indexBits io.items.length + scalarBits t.2 + 1)
    (c := io.items.length * Request.indexBits io.items.length + 2 * (G + 1) + 1) (by
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      have c1 : (x.1.map (orderEquiv io).symm.toEmbedding).card ≤ io.items.length := by
        simpa using card_le_univ (x.1.map (orderEquiv io).symm.toEmbedding)
      have c2 := (hr x hx).bits
      have := Nat.mul_le_mul_right (Request.indexBits io.items.length) c1
      simp only
      omega)
  rw [List.length_map] at h2
  have h3 := Nat.mul_le_mul_right (io.items.length * Request.indexBits io.items.length + 2 * (G + 1) + 1) hl
  have h4 := hx.bits
  omega

variable {R : ℕ}

abbrev termB (n nj nm len e c0 e0 rb Ob k : ℕ) : ℕ :=
  opB (rb + 1) + rotsB n nj nm len e c0 e0 + (nm + 2) * chiB n + Ob + phaseB (rb + 1) +
    droundB Ob k

omit [Fintype I] in
lemma ctermEst_spec (O : MeanOracle R) {F0 : R0 → Test I J M}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y)
    (hc : ∀ r j y, (reval r j y).cost ≤ c0) (hf : ∀ r j y, Fits (reval r j y).val e0)
    {t : MT R0 I M} {G : Test I J M} (h : Rep F0 t G) {len e : ℕ} (hb : MBd t len e)
    (ex : Finset M) (p : I → ℚ) {γ : ℚ} {rb : ℕ} (hγ : Fits γ rb) (hp : 0 < γ)
    (hv : (orderRequest io p (termRots mo ex G) (γ / 2)).Valid R) {Ob : ℕ}
    (hOb : ((orderRequest io p (termRots mo ex G) (γ / 2)).size + ⌈1 / (γ / 2)⌉₊) ^ O.expo ≤ Ob) :
    (ctermEst io jo mo O reval ex p γ t).cost ≤
      termB io.items.length jo.items.length mo.items.length len e c0 e0 rb Ob
        (phasePrecision (γ / 2)) ∧
    Fits (ctermEst io jo mo O reval ex p γ t).val (Ob + 2 * phasePrecision (γ / 2) + 1) := by
  set r := orderRequest io p (termRots mo ex G) (γ / 2) with hrq
  have hrots := ctermRots_val io jo mo hr h ex
  have oc : (O.run _ r).cost ≤ Ob := (O.cost _ r hv).trans hOb
  have ob := O.output _ r hv
  have zf : Fits (O.run _ r).val.1 Ob := Fits.ofBits (by omega)
  have f2 : Fits (γ / 2) (rb + 1) := hγ.div Fits.two
  have c1 := opCost_fits (hγ.mono (by omega : rb ≤ rb + 1)) (Fits.two.mono (by omega))
  have c2 := ctermRots_cost io jo mo hc hf hb ex
  have c3 := cphase_cost f2 (by positivity)
  have c4 := cdround_cost zf (phasePrecision (γ / 2))
  have hl := ctermRots_length io jo mo reval ex t
  have c5 : ((ctermRots io jo mo reval ex t).val.length + 1) *
      (io.items.length * (io.items.length + 1)) ≤
      (mo.items.length + 2) * chiB io.items.length := Nat.mul_le_mul_right _ (by omega)
  have ek : (cphase (γ / 2)).val = phasePrecision (γ / 2) := cphase_val _
  constructor
  · simp only [ctermEst, bind_cost, cdiv_cost, tick_cost, cdiv_val, ek, termB]
    rw [hrots] at c5 ⊢
    rw [← hrq]
    omega
  · simp only [ctermEst, bind_val, cdiv_val, ek, cdround_val, hrots]
    rw [← hrq]
    exact dround_fits zf _

end costs

omit [Fintype I] in
lemma termRequest_valid {ex : Finset M} {s g : ℕ} {G : Test I J M} (h : Shape ex R s g G)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {γ : ℚ} (hg : 0 < γ) (hg1 : γ ≤ 1) :
    (orderRequest io p (termRots mo ex G) (γ / 2)).Valid R :=
  ⟨fun k => hp _, fun k => termRots_read io mo h p _ k, by simp only [orderRequest]; positivity,
    by simp only [orderRequest]; linarith⟩

end ThresholdCounting.Mixed
