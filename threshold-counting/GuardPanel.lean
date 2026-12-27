module

public import GuardSparse
public import PanelCost

@[expose] public section

/-! Theorem 7: compile the original selected comparisons and the patched
second layer into one invocation of the integer panel. In particular the
width of a top comparison is fixed *before* replacing bits by tables. -/

namespace ThresholdCounting.ProjectionGuard.GuardPanel
open Finset Filter Topology ProductPanel
open scoped Classical
noncomputable section

variable {ι D K : Type} {d : ℕ}

def realRows (W : ι → D → ℚ) (i : ι) (j : D) : ℝ := W i j

def realVec (θ : ι → ℚ) (i : ι) : ℝ := θ i

def test [Fintype D] (W : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) :=
  originalAnswer (fun _ => true) (realRows W) (realVec θ) (bitVector x)

/-- The single denominator of a coefficient is used even when its Boolean
argument is later replaced by a table with many entries. -/
def literal (W : ι → D → ℚ) (i : ι) (j : D) : LocalFraction (fun _ : D => Bool) 1 where
  num := ⟨{j}, by simp, fun x => if x j then (W i j).num else 0,
    fun x y h => by rw [h j (mem_singleton_self j)]⟩
  den := (W i j).den
  pos := Rat.den_pos _
  cap := (W i j).num.natAbs
  bound x := by dsimp; split <;> simp

def row (W : ι → D → ℚ) (θ : ι → ℚ) := withThreshold (J := fun _ => D) (literal W) θ

section Rows
variable [Fintype D] (W : ι → D → ℚ) (θ : ι → ℚ)

def bits := inputBits (row W θ)

theorem bits_le (i : ι) : bits W θ i + 2 ≤
    scalarBits (θ i) + (∑ j, scalarBits (W i j)) + 2 := by
  let cost : Option D → ℕ := fun j => j.elim (scalarBits (θ i)) (fun r => scalarBits (W i r))
  have h := inputBits_le (row W θ) i cost (by
    rintro (_ | j)
    · exact scalarBits_bound (θ i)
    · exact scalarBits_bound (W i j))
  rw [Fintype.sum_option] at h
  exact Nat.add_le_add_right h _

theorem cleared_bound (x : D → Bool) (i : ι) :
    |scores (clearFractions (row W θ)) x i| < half (bits W θ i) := by
  rw [← Int.natCast_natAbs, Nat.cast_lt]
  exact (scoreBound_valid _ _ _).trans_lt (extraBits_half _)

theorem cleared_test (x : D → Bool) :
    answers (scores (clearFractions (row W θ)) x) = test W θ x := by
  rw [row, threshold_answers]
  funext i
  simp only [comparisons, test, originalAnswer, ite_true]
  apply decide_eq_decide.mpr
  rw [← Rat.cast_le (K := ℝ), Rat.cast_sum]
  have h (j : D) : ((literal W i j).value x : ℝ) = realRows W i j * bitVector x j := by
    cases hx : x j <;> simp [LocalFraction.value, literal, hx, bitVector, realRows,
      Rat.num_div_den]
  simp only [h, dotProduct, realVec]

/-- Substitution acts on the already cleared summands. A constant reads no
bits and each other summand reads just its argument's own scope. -/
def substitute {X : Type} (scope : D → Finset X) (small : ∀ j, (scope j).card ≤ d)
    (y : (X → Bool) → D → Bool)
    (localY : ∀ j x x', (∀ r ∈ scope j, x r = x' r) → y x j = y x' j)
    (i : ι) (j : Option D) : LocalScore (fun _ : X => Bool) d where
  scope := j.elim ∅ scope
  size := by cases j with
    | none => simp
    | some j => exact small j
  value x := (clearFractions (row W θ) i j).value (y x)
  localValue x x' h := by
    apply (clearFractions (row W θ) i j).localValue
    intro k hk
    cases j with
    | none => exact (notMem_empty k hk).elim
    | some j =>
      have e : k = j := mem_singleton.mp hk
      subst k
      exact localY j x x' h

end Rows

/-- The disjoint labels preserve both answers even when tests coincide. -/
abbrev Label (I : Finset ι) (K : Type) := ↥I ⊕ K

def column (D : Type) {I : Finset ι} : Label I K → Type
  | .inl _ => Option D
  | .inr _ => Option ι

instance [Fintype ι] [Fintype D] {I : Finset ι} (k : Label I K) : Fintype (column D k) := by
  cases k <;> unfold column <;> infer_instance

def decode {I : Finset ι} (v : Label I K → Bool) : (I → Bool) × (K → Bool) :=
  (fun i => v (.inl i), fun l => v (.inr l))

def widths (I : Finset ι) (b : ι → ℕ) (c : K → ℕ) : Label I K → ℕ :=
  Sum.elim (fun i => b i) c

variable [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    {L E : ι → D → ℝ} {θ : ι → ℚ} {e : ι → ℕ} {t : ℝ} {u : D → ℝ}
    (W : ι → D → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (hd : ∀ i, (rowSupport E i).card ≤ d)
    (p : SparseProjections L E (realVec θ) e (fun _ => true) t u)

/-- One family of integer tables for one signed term and one key. -/
def tables (z : Term L) (a : SparseKey E z.1.val) :
    ∀ k : Label z.1.val K, column D k → LocalScore (fun _ : D => Bool) (max 1 d)
  | .inl i => substitute W θ (fun j => {j}) (fun _ => by simp) id
      (fun j _ _ h => h j (mem_singleton_self j)) i.val
  | .inr l => substitute β τ (rowSupport E) (fun i => (hd i).trans (le_max_right ..))
      (patchBits p z a) (fun i x y h => by
        have eq : restrictBits (rowSupport E i) x = restrictBits (rowSupport E i) y :=
          funext fun j => h j j.property
        rw [patchBits, patchBits, eq]) l

abbrev panelBits (θ : ι → ℚ) (I : Finset ι) := widths I (bits W θ) (bits β τ)

theorem tables_bound (z : Term L) (a : SparseKey E z.1.val) (x : D → Bool)
    (k : Label z.1.val K) :
    |scores (tables W β τ hd p z a) x k| < half (panelBits W β τ θ z.1.val k) := by
  cases k with
  | inl i => exact cleared_bound W θ x i.val
  | inr l => exact cleared_bound β τ (patchBits p z a x) l

/-- The guards are the original bottom answers (not projected answers).
The top tests are on the patch. Both families accept equality. -/
theorem tables_decode (hW : realRows W = L + E) (z : Term L) (a : SparseKey E z.1.val)
    (x : D → Bool) :
    decode (answers (scores (tables W β τ hd p z a) x)) =
      patchTest p (test β τ) z a x := by
  apply Prod.ext
  · funext i
    have h := congrFun (cleared_test W θ x) i.val
    unfold test at h
    rw [hW] at h
    exact h
  · funext l
    exact congrFun (cleared_test β τ (patchBits p z a x)) l

section Execute

variable {R O : Type} [Fintype R] [DecidableEq R] {J : R → Type} [∀ k, Fintype (J k)]
    {δ : ℚ} [Fintype O] [DecidableEq O]

/-- Use one fixed enumeration of each finite index type, independently of
the event. In particular the order of an empty coordinate type is allowed. -/
def panelOrder (X : Type) [Fintype X] : ProductPanel.Order X :=
  ⟨univ.toList, nodup_toList _, fun _ => by simp⟩

def letters : Roster Bool := ⟨false, [true], by simp, fun b => by cases b <;> simp⟩

def run (μ : D → Bool → ℚ) (b : R → ℕ) (hδ : 0 < δ)
    (f : ∀ k, J k → LocalScore (fun _ : D => Bool) d) :=
  execute (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D) (panelOrder R)
    (panelOrder (Σ k, J k)) b hδ f

def histogram {n : ℕ} (xs : Fin n → D → Bool) (out : (D → Bool) → O) (v : O) : ℚ :=
  ∑ j, if out (xs j) = v then (n : ℚ)⁻¹ else 0

omit [Fintype D] [DecidableEq D] in
theorem histogram_event {n : ℕ} (xs : Fin n → D → Bool) (out : (D → Bool) → O)
    (event : O → Bool) :
    (∑ v, if event v then (histogram xs out v : ℝ) else 0) =
      (eventFrequency (A := fun _ : D => Bool) xs (event ∘ out) : ℝ) := by
  rw [← sum_filter, eventFrequency, ← Rat.cast_sum]
  unfold histogram
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp

/-- The empirical vector is built from the actual output of `execute`,
not from a family of answers to separately chosen event queries. -/
def runLaw (μ : D → Bool → ℚ) (b : R → ℕ) (hδ : 0 < δ)
    (f : ∀ k, J k → LocalScore (fun _ : D => Bool) d) (readout : (R → Bool) → O) :=
  histogram (run μ b hδ f).1 (fun x => readout (answers (scores f x)))

theorem runLaw_error (μ : D → Bool → ℚ) (hw : ∀ j a, 0 ≤ μ j a)
    (total : ∀ j, ∑ a, μ j a = 1) (b : R → ℕ) (hδ : 0 < δ)
    (f : ∀ k, J k → LocalScore (fun _ : D => Bool) d)
    (bound : ∀ x k, |scores f x k| < half (b k)) (readout : (R → Bool) → O)
    (event : O → Bool) :
    |(∑ v, if event v then (runLaw μ b hδ f readout v : ℝ) else 0) -
      ∑ x, if event (readout (answers (scores f x))) then bitLaw (realRows μ) x else 0| ≤
      3 * (δ : ℝ) / 4 := by
  have h := ((execute_spec (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
    (panelOrder R) (panelOrder (Σ k, J k)) b hδ f hw total bound).2 (event ∘ readout)).2
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub, eventMass, Rat.cast_sum] at h
  simp only [Function.comp_apply, apply_ite Rat.cast, Rat.cast_zero, wordMass_cast,
    Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] at h
  rw [runLaw, histogram_event]
  exact h

end Execute

/-- Pinning rational marginals commutes with passage to the real product law. -/
def pinQ (μ : D → Bool → ℚ) (S : Finset D) (a : S → Bool) (j : D) (b : Bool) : ℚ :=
  if h : j ∈ S then (if b = a ⟨j,h⟩ then 1 else 0) else μ j b

omit [Fintype D] in
theorem real_pinQ (μ : D → Bool → ℚ) (S : Finset D) (a : S → Bool) :
    realRows (pinQ μ S a) = pinBits (realRows μ) S a := by
  funext j b
  by_cases hj : j ∈ S <;> simp [realRows, pinQ, pinBits, hj, apply_ite Rat.cast]

variable [Fintype K] [DecidableEq K] {δ : ℚ}

def jointLaw (μ : D → Bool → ℚ) (hδ : 0 < δ) (z : Term L) (a : SparseKey E z.1.val) :=
  runLaw (pinQ μ (keySupport E z.1.val) a) (panelBits W β τ θ z.1.val) hδ
    (tables W β τ hd p z a) decode

theorem jointLaw_error (hW : realRows W = L + E) (μ : D → Bool → ℚ)
    (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1) (hδ : 0 < δ)
    (z : Term L) (a : SparseKey E z.1.val) (event : (z.1.val → Bool) × (K → Bool) → Bool) :
    |(∑ v, if event v then (jointLaw W β τ hd p μ hδ z a v : ℝ) else 0) -
      ∑ x, if event (patchTest p (test β τ) z a x) then
        bitLaw (pinBits (realRows μ) (keySupport E z.1.val) a) x else 0| ≤ 3 * (δ : ℝ) / 4 := by
  let S := keySupport E z.1.val
  have nn (j b) : 0 ≤ pinQ μ S a j b := by
    unfold pinQ
    split
    · split <;> simp
    · exact hw j b
  have mass (j) : ∑ b, pinQ μ S a j b = 1 := by
    by_cases hj : j ∈ S
    · simp [pinQ, hj]
    · simpa only [pinQ, dite_eq_right hj] using total j
  have h := runLaw_error _ nn mass _ hδ _ (tables_bound W β τ hd p z a) decode event
  simp only [tables_decode W β τ hd p hW, real_pinQ] at h
  exact h

/-- Sum the unnormalized successful masses with their signs, then repair. -/
def estimate (μ : D → Bool → ℚ) (hδ : 0 < δ) :=
  SignedLaw.estimate
    (fun (z : Term L) (a : SparseKey E z.1.val) => ∏ j : keySupport E z.1.val, μ j (a j))
    (fun z a => decide ((p z.1 a).weight z.2 = -1))
    (fun z a => SignedLaw.guarded (jointLaw W β τ hd p μ hδ z a) id (patchOK p z a) Prod.snd)

theorem estimate_cast (μ : D → Bool → ℚ) (hδ : 0 < δ) :
    realVec (estimate W β τ hd p μ hδ) = SignedLaw.estimate
      (fun (z : Term L) (a : SparseKey E z.1.val) => keyMass (realRows μ) (keySupport E z.1.val) a)
      (fun z a => decide ((p z.1 a).weight z.2 = -1))
      (fun z a => SignedLaw.guarded (realVec (jointLaw W β τ hd p μ hδ z a)) id
        (patchOK p z a) Prod.snd) := by
  funext o
  simp only [realVec, estimate, SignedLaw.estimate, SignedLaw.repair, SignedLaw.mixture,
    SignedLaw.guarded, keyMass, realRows, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_prod, apply_ite Rat.cast, Rat.cast_neg]

include hd in
/-- The signed reduction with all conditional estimates discharged by the
integer table algorithm. The same projection data works for every precision. -/
theorem estimate_spec (hW : realRows W = L + E) (θ : ι → ℚ) (u : D → ℝ)
    (inj : Function.Injective e) (μ : D → Bool → ℚ) (hw : ∀ j b, 0 ≤ μ j b)
    (total : ∀ j, ∑ b, μ j b = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ q : SparseProjections L E (realVec θ) e (fun _ => true) t u,
      ∀ (δ : ℚ) (hδ : 0 < δ), Fintype.card (Term L) * (3 * (δ : ℝ) / 4) < 1 →
        let v := realVec (estimate W β τ hd q μ hδ)
        (∀ o, 0 ≤ v o) ∧ (∑ o, v o = 1) ∧ SignedLaw.Close v
          (fun o => ∑ x, if test β τ (test W θ x) = o then bitLaw (realRows μ) x else 0)
          (Fintype.card (Term L) * (3 * (δ : ℝ) / 4)) := by
  have nn (j b) : 0 ≤ realRows μ j b := Rat.cast_nonneg.mpr (hw j b)
  have mass (j) : ∑ b, realRows μ j b = 1 := by unfold realRows; exact_mod_cast total j
  filter_upwards [sparseJoint L E (realVec θ) (fun _ => true) u inj (realRows μ) nn mass
    (test β τ)] with t ht
  obtain ⟨q,hq⟩ := ht
  refine ⟨q, fun δ hδ small => ?_⟩
  have h := hq _ (fun z a => realVec (jointLaw W β τ hd q μ hδ z a))
    (fun z a _ => jointLaw_error W β τ hd q hW μ hw total hδ z a) small
  dsimp only at h
  rw [← estimate_cast, ← hW] at h
  exact h

section Cost

/-- `bits` counts only the extra bits beyond two. The product here includes
those two mandatory bits, exactly once per original comparison. -/
def star (L : ι → D → ℝ) (b : ι → ℕ) (c : K → ℕ) :=
  (∏ l, (c l + 2)) * (univ : Finset (IndependentSet L)).sup
    (fun I => ∏ i ∈ I.val, (b i + 2))

omit [Fintype D] [DecidableEq D] [DecidableEq K] [DecidableEq ι] in
theorem size_le_star (b : ι → ℕ) (c : K → ℕ) (I : IndependentSet L) :
    PanelCost.size (widths I.val b c) ≤ star L b c := by
  rw [PanelCost.size, Fintype.prod_sum_type, mul_comm]
  change (∏ l, (c l + 2)) * (∏ i : I.val, (b i + 2)) ≤ _
  rw [prod_coe_sort I.val (fun i => b i + 2)]
  exact Nat.mul_le_mul_left _ (le_sup (f := fun J : IndependentSet L =>
    ∏ i ∈ J.val, (b i + 2)) (mem_univ I))

omit [Fintype D] [DecidableEq D] [DecidableEq K] [DecidableEq ι] in
theorem outputs_le_star (L : ι → D → ℝ) (b : ι → ℕ) (c : K → ℕ) :
    2 ^ Fintype.card K ≤ star L b c := by
  let I : IndependentSet L := ⟨∅, by simp⟩
  have h : 1 ≤ (univ : Finset (IndependentSet L)).sup
      (fun J => ∏ i ∈ J.val, (b i + 2)) := by
    simpa [I] using (le_sup (f := fun J : IndependentSet L =>
      ∏ i ∈ J.val, (b i + 2)) (mem_univ I))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ h)
  rw [← card_univ, ← prod_const]
  exact prod_le_prod fun _ _ => Nat.le_add_left _ _

omit [Fintype D] [DecidableEq D] [DecidableEq ι] [Fintype ι] [DecidableEq K] in
private theorem sum_bits (b : K → ℕ) : ∑ i, b i ≤ PanelCost.size b := by
  suffices ∀ s : Finset K, (∑ i ∈ s, b i) + 1 ≤ ∏ i ∈ s, (b i + 2) from
    le_trans (Nat.le_succ _) (this univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    rw [mul_add, mul_one, add_mul, two_mul]
    omega

/-- A bound on the integer panel's compressor invocations, not a bound on
its bit operations. `B` can be replaced by the common bound `star`. -/
def callCap (n depth B E : ℕ) : ℕ :=
  (64 * PanelCost.draws B B E * (max 1 n)^2 * 2 * B^2 * E) ^ (9 * (2^depth - 1))

theorem run_cost {J : K → Type} [∀ k, Fintype (J k)]
    (μ : D → Bool → ℚ) (b : K → ℕ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (f : ∀ k, J k → LocalScore (fun _ : D => Bool) d)
    {B : ℕ} (hb : PanelCost.size b ≤ B) :
    (run μ b hδ f).2 ≤ callCap (Fintype.card D) d B ⌈δ⁻¹⌉₊ := by
  have draws := (PanelCost.enumeration (panelOrder K) b hδ).2
  rw [Roster.length] at draws
  have ht : Fintype.card (Tests b δ) ≤ PanelCost.draws B B ⌈δ⁻¹⌉₊ := by
    have hs := (sum_bits b).trans hb
    refine draws.trans ?_
    unfold PanelCost.draws PanelCost.grid
    dsimp only
    gcongr
  have hx : Fintype.card (Box b) ≤ B^2 :=
    (panel_parameters b).2.1.trans (Nat.pow_le_pow_left hb 2)
  have hi : (δ : ℝ)⁻¹ ≤ (⌈δ⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (δ⁻¹)
  have ht' : (Fintype.card (Tests b δ) : ℝ) ≤ PanelCost.draws B B ⌈δ⁻¹⌉₊ := by exact_mod_cast ht
  have hx' : (Fintype.card (Box b) : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hx
  rw [← Nat.cast_le (α := ℝ)]
  refine (execute_cost (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
    (panelOrder K) (panelOrder (Σ k, J k)) b hδ h1 f (M := 2) (by norm_num)
    (fun _ => by simp)).trans ?_
  rw [div_eq_mul_inv]
  unfold callCap
  push_cast
  gcongr

/-- Total panel calls across the entire signed mixture, including impossible
keys. The error proof needs no factor for the number of keys. -/
theorem total_cost (μ : D → Bool → ℚ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    let B := star L (bits W θ) (bits β τ)
    let r := Module.finrank ℝ (Submodule.span ℝ (Set.range L))
    (∑ za : Σ z : Term L, SparseKey E z.1.val,
      (run (pinQ μ (keySupport E za.1.1.val) za.2) (panelBits W β τ θ za.1.1.val) hδ
        (tables W β τ hd p za.1 za.2)).2) ≤
      2 ^ (d * r) * Fintype.card (Term L) * callCap (Fintype.card D) (max 1 d) B ⌈δ⁻¹⌉₊ := by
  intro B r
  refine le_trans ?_ (Nat.mul_le_mul_right _ (sparseCall_card_le L hd))
  rw [← card_univ, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun za _ =>
    run_cost _ _ hδ h1 _ (size_le_star _ _ za.1.1)

omit [Fintype D] [DecidableEq D] in
/-- A basis selected from the supplied rows already contributes `2^r` terms. -/
theorem rank_le_terms (L : ι → D → ℝ) :
    2 ^ Module.finrank ℝ (Submodule.span ℝ (Set.range L)) ≤ Fintype.card (Term L) := by
  obtain ⟨κ,f,inj,span,ind⟩ := exists_linearIndependent' ℝ L
  let : Finite κ := Finite.of_injective f inj
  let : Fintype κ := Fintype.ofFinite κ
  let I : IndependentSet L := ⟨(Set.range f).toFinset, by
    change LinearIndepOn ℝ L (↑(Set.range f).toFinset : Set ι)
    rw [Set.coe_toFinset]
    exact (linearIndepOn_range_iff inj L).mpr ind⟩
  have hc : I.val.card = Fintype.card κ := by
    exact (Set.toFinset_card _).trans (Fintype.card_congr (Equiv.ofInjective f inj)).symm
  rw [← span, finrank_span_eq_card ind, ← hc, term_card]
  exact single_le_sum (f := fun J : IndependentSet L => 2 ^ J.val.card)
    (fun _ _ => Nat.zero_le _) (mem_univ I)

omit [DecidableEq D] [Fintype D] in
theorem term_pos (L : ι → D → ℝ) : 0 < Fintype.card (Term L) :=
  lt_of_lt_of_le (by positivity) (rank_le_terms L)

theorem calls_absorbed (L : ι → D → ℝ) (hd : ∀ i, (rowSupport E i).card ≤ d) :
    Fintype.card (Σ z : Term L, SparseKey E z.1.val) ≤ Fintype.card (Term L) ^ (d + 1) := by
  refine (sparseCall_card_le L hd).trans ?_
  rw [Nat.mul_comm d, pow_mul, pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (rank_le_terms L) d)

omit [Fintype K] [DecidableEq K] in
theorem table_entries (z : Term L) (a : SparseKey E z.1.val)
    (k : Label z.1.val K) (j : column D k) :
    Fintype.card (↥(tables W β τ hd p z a k j).scope → Bool) ≤ 2 ^ max 1 d := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (tables W β τ hd p z a k j).size

end Cost

/-- An explicit rational choice of the requested accuracy for each call. -/
def perCall (L : ι → D → ℝ) (ξ : ℚ) := ξ / Fintype.card (Term L)

omit [DecidableEq D] [Fintype D] in
theorem perCall_pos (L : ι → D → ℝ) {ξ : ℚ} (hξ : 0 < ξ) : 0 < perCall L ξ :=
  div_pos hξ (Nat.cast_pos.mpr (term_pos L))

/-- All invocations made by the estimator at requested error `ξ`, with the
rank-dependent factor absorbed and reciprocal precision `A / ξ`. -/
theorem estimate_cost (μ : D → Bool → ℚ) {ξ : ℚ} (hξ : 0 < ξ) (h1 : ξ ≤ 1) :
    let A := Fintype.card (Term L)
    let B := star L (bits W θ) (bits β τ)
    (∑ za : Σ z : Term L, SparseKey E z.1.val,
      (run (pinQ μ (keySupport E za.1.1.val) za.2) (panelBits W β τ θ za.1.1.val)
        (perCall_pos L hξ) (tables W β τ hd p za.1 za.2)).2) ≤
      A ^ (d + 1) * callCap (Fintype.card D) (max 1 d) B ⌈(A : ℚ) / ξ⌉₊ := by
  intro A B
  have ha : (1 : ℚ) ≤ A := by exact_mod_cast term_pos L
  have hδ : perCall L ξ ≤ 1 := (div_le_self hξ.le ha).trans h1
  have h := total_cost W β τ hd p μ (perCall_pos L hξ) hδ
  have hinv : (perCall L ξ)⁻¹ = (A : ℚ) / ξ := inv_div _ _
  rw [hinv] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Nat.mul_comm d, pow_mul, pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (rank_le_terms L) d)

/-- The rational input version, using the prescribed zero centre and a fixed
injective numbering. No oracle for any conditional event is needed. -/
theorem rational_estimate (L₀ E₀ : ι → D → ℚ) (θ : ι → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E₀) i).card ≤ d)
    (μ : D → Bool → ℚ) (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1) :
    let L := realRows L₀
    let E := realRows E₀
    let number := fun i => (Fintype.equivFin ι i).val
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ q : SparseProjections L E (realVec θ) number (fun _ => true) t 0,
      ∀ (ξ : ℚ) (hξ : 0 < ξ), ξ ≤ 1 →
        let v := estimate (L₀ + E₀) β τ sparse q μ (perCall_pos L hξ)
        (∀ o, 0 ≤ v o) ∧ (∑ o, v o = 1) ∧ SignedLaw.Close v
          (fun o => ∑ x, if test β τ (test (L₀ + E₀) θ x) = o then
            wordMass (A := fun _ : D => Bool) μ x else 0) (3 * ξ / 4) := by
  intro L E number
  have eq : realRows (L₀ + E₀) = L + E := by
    funext i j
    simp [L, E, realRows]
  have inj : Function.Injective number := Fin.val_injective.comp (Fintype.equivFin ι).injective
  filter_upwards [estimate_spec _ β τ sparse eq θ 0 inj μ hw total] with t ht
  obtain ⟨q,hq⟩ := ht
  refine ⟨q, fun ξ hξ h1 => ?_⟩
  have hp : (0 : ℝ) < Fintype.card (Term L) := Nat.cast_pos.mpr (term_pos L)
  have err : Fintype.card (Term L) * (3 * (perCall L ξ : ℝ) / 4) = 3 * (ξ : ℝ) / 4 := by
    rw [perCall, Rat.cast_div, Rat.cast_natCast]
    field_simp
  have h := hq _ (perCall_pos L hξ) (by
    rw [err]
    have h1' : (ξ : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith)
  rw [err] at h
  refine ⟨fun o => Rat.cast_nonneg (K := ℝ) |>.mp (h.1 o), ?_, fun s => ?_⟩
  · rw [← Rat.cast_inj (α := ℝ), Rat.cast_sum, Rat.cast_one]
    exact h.2.1
  · rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub]
    simp only [Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, wordMass_cast,
      Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    exact h.2.2 s

end
end ThresholdCounting.ProjectionGuard.GuardPanel
