module

public import Clock2Tables

@[expose] public section

/-!
# A clocked Theorem 1 solver for succinct (monomial) summands

`ProductPanel.ctables` (`Clock2Tables.lean`) is the instrumented twin of `ProductPanel.tables`,
whose input is a family of *literal* `RationalTable`s: its setup enumerates all rows of every
table.  The monomial model of Theorem 1 ("a monomial needs just its support and two possible
product values ... Theorem 3 applies without expanding each monomial to `2^d` entries") instead
hands the solver `LocalFraction` summands with a succinct description.

This file prepares the clocked twin of `ProductPanel.solve` for such inputs.  The summands are
given by a `CFrac`: the pure `LocalFraction` family together with instrumented programs
computing its denominator, its numerator cap, and the integer numerator on a word, each charged
at most `cq`, plus the size promises (`V` bounds the binary length of all computed scalars).
Everything else -- the compilation of the phase tables (`ccompile`), the panel roster
(`croster`), the scalar parameters (`cparams`) and the supported compression (`csupported`) --
is the generic Theorem 3 machinery of the CLOCK/CLOCK2 files and is reused verbatim.
-/

namespace ThresholdCounting
open Counted Finset

namespace ProductPanel


/-- An instrumented presentation of the local summands of `k` rational comparisons with
thresholds `a`.  `V` bounds the binary length of all computed scalars, `cq` the charge of one
elementary read of a summand. -/
structure CFrac {I K : Type} (A : I → Type) (d : ℕ) (J : K → Type) [∀ i, Fintype (J i)]
    (a : K → ℚ) (V cq : ℕ) where
  /-- The summands themselves. -/
  frac : ∀ i, J i → LocalFraction A d
  /-- Build the scope even when the factor is discarded before evaluation. -/
  cscope : ∀ i, J i → Counted (Finset I)
  scope_val : ∀ i j, (cscope i j).val = (frac i j).num.scope
  scope_cost : ∀ i j, (cscope i j).cost ≤ cq
  /-- Instrumented denominator of a summand. -/
  cden : ∀ i, J i → Counted ℕ
  /-- Instrumented numerator cap of a summand. -/
  ccap : ∀ i, J i → Counted ℕ
  /-- Instrumented integer numerator of a summand on a word. -/
  cnum : ∀ i, J i → Word A → Counted ℤ
  den_val : ∀ i j, (cden i j).val = (frac i j).den
  cap_val : ∀ i j, (ccap i j).val = (frac i j).cap
  num_val : ∀ i j x, (cnum i j x).val = (frac i j).num.value x
  den_cost : ∀ i j, (cden i j).cost ≤ cq
  cap_cost : ∀ i j, (ccap i j).cost ≤ cq
  num_cost : ∀ i j x, (cnum i j x).cost ≤ cq
  thrBits : ∀ i, scalarBits (a i) ≤ V
  cd_le : ∀ i, commonDen (withThreshold frac a) i ≤ 2 ^ V
  sb_le : ∀ i, scoreBound (withThreshold frac a) i ≤ 2 ^ V

namespace CFrac

variable {I K : Type} {A : I → Type} {J : K → Type} {d V cq : ℕ} {a : K → ℚ} {ε : ℚ}
variable [∀ i, Fintype (J i)] (G : CFrac A d J a V cq)

/-- Compute each support once in term order, including the constant
threshold slot. The value read by the compiler is the stored set. -/
def readScope (r : Σ i, Option (J i)) : Counted ((Σ i, Option (J i)) × Finset I) := do
  tick 1
  let s ← match r.2 with
    | none => pure ∅
    | some j => G.cscope r.1 j
  pure (r,s)

abbrev scopedTerms (ko : Order K) (js : ∀ i, Order (J i)) :=
  cmapM G.readScope (termOrder ko js).items

lemma scopedTerms_val (ko : Order K) (js : ∀ i, Order (J i)) :
    (G.scopedTerms ko js).val = (termOrder ko js).items.map fun r =>
      (r,(clearFractions (withThreshold G.frac a) r.1 r.2).scope) := by
  rw [scopedTerms, cmapM_val]
  refine List.map_congr_left fun r _ => ?_
  rcases r with ⟨i,_ | j⟩
  · rfl
  · simp only [readScope,bind_val,pure_val,G.scope_val]
    rfl

lemma scopedTerms_cost (ko : Order K) (js : ∀ i, Order (J i)) :
    (G.scopedTerms ko js).cost ≤ (termOrder ko js).items.length * ((1+cq)+1) := by
  refine cmapM_cost _ _ fun r _ => ?_
  rcases r with ⟨i,_ | j⟩
  · simp [readScope]
  · simp only [readScope, bind_cost, tick_cost, pure_cost, Nat.add_zero]
    exact Nat.add_le_add_left (G.scope_cost i j) _

/-- The computed widths (the paper's `b i` is this plus two). -/
abbrev widths : K → ℕ := inputBits (withThreshold G.frac a)

lemma den_dvd (i : K) (j : J i) : (G.frac i j).den ∣ commonDen (withThreshold G.frac a) i :=
  commonDen_dvd (withThreshold G.frac a) i (some j)

lemma den_le (i : K) (j : J i) : (G.frac i j).den ≤ 2 ^ V :=
  (Nat.le_of_dvd (commonDen_pos _ i) (G.den_dvd i j)).trans (G.cd_le i)

lemma quot_pos (i : K) (j : J i) :
    1 ≤ commonDen (withThreshold G.frac a) i / (G.frac i j).den :=
  (Nat.one_le_div_iff (G.frac i j).pos).mpr
    (Nat.le_of_dvd (commonDen_pos _ i) (G.den_dvd i j))

lemma cap_le (i : K) (j : J i) : (G.frac i j).cap ≤ 2 ^ V := by
  refine le_trans ?_ (G.sb_le i)
  calc (G.frac i j).cap
      ≤ (G.frac i j).cap * (commonDen (withThreshold G.frac a) i / (G.frac i j).den) :=
        Nat.le_mul_of_pos_right _ (G.quot_pos i j)
    _ ≤ scoreBound (withThreshold G.frac a) i :=
        single_le_sum (f := fun o => (withThreshold G.frac a i o).cap *
          (commonDen (withThreshold G.frac a) i / (withThreshold G.frac a i o).den))
          (fun _ _ => Nat.zero_le _) (mem_univ (some j))

lemma num_abs (i : K) (j : J i) (x : Word A) : ((G.frac i j).num.value x).natAbs ≤ 2 ^ V :=
  ((G.frac i j).bound x).trans (G.cap_le i j)

lemma value_fits (i : K) (j : J i) (x : Word A) : Fits ((G.frac i j).value x) (V + V) :=
  (Fits.int (G.num_abs i j x)).div (Fits.nat (G.den_le i j))

lemma qden_le {q : ℚ} {m : ℕ} (h : scalarBits q ≤ m) : q.den ≤ 2 ^ m :=
  (rat_den_le q).trans (two_pow_mono h)

lemma qnum_le {q : ℚ} {m : ℕ} (h : scalarBits q ≤ m) : q.num.natAbs ≤ 2 ^ m :=
  (rat_num_le q).trans (two_pow_mono h)

/-! ### Evaluating one summand -/

/-- The charged value of one summand as a rational: its numerator over its denominator. -/
def cvalue (i : K) (j : J i) (x : Word A) : Counted ℚ := do
  let z ← G.cnum i j x
  let dn ← G.cden i j
  cdiv (z : ℚ) (dn : ℚ)

lemma cvalue_val (i : K) (j : J i) (x : Word A) :
    (G.cvalue i j x).val = (G.frac i j).value x := by
  simp only [cvalue, bind_val, cdiv_val, G.num_val, G.den_val]
  rfl

lemma cvalue_cost (i : K) (j : J i) (x : Word A) :
    (G.cvalue i j x).cost ≤ 2 * cq + opB V := by
  have h1 := G.num_cost i j x
  have h2 := G.den_cost i j
  have h3 : opCost (((G.cnum i j x).val : ℤ) : ℚ) ((((G.cden i j).val : ℕ)) : ℚ) ≤ opB V := by
    rw [G.num_val, G.den_val]
    exact opCost_fits (Fits.int (G.num_abs i j x)) (Fits.nat (G.den_le i j))
  simp only [cvalue, bind_cost, cdiv_cost]
  omega

/-- The charged value of one *cleared* integer summand: the numerator times the quotient of the
common denominator by the summand's denominator.  Summand `none` is the threshold. -/
def cvalFrom (den : K → ℕ) (k : ℕ) : (r : Σ i, Option (J i)) → Word A → Counted ℤ
  | ⟨i, none⟩, _ => do
      tick (3*k+1 + opCost ((a i).num : ℚ) 0)
      let q ← ndivc (den i) (a i).den
      imulc (-(a i).num) (q : ℤ)
  | ⟨i, some j⟩, x => do
      tick (3*k+1)
      let z ← G.cnum i j x
      let dn ← G.cden i j
      let q ← ndivc (den i) dn
      imulc z (q : ℤ)

abbrev cval (k : ℕ) := G.cvalFrom (commonDen (withThreshold G.frac a)) k

lemma cval_val (k : ℕ) (r : Σ i, Option (J i)) (x : Word A) :
    (G.cval k r x).val = (clearFractions (withThreshold G.frac a) r.1 r.2).value x := by
  rcases r with ⟨i, _ | j⟩
  · rfl
  · simp only [cval, cvalFrom, bind_val, imulc_val, ndivc_val, G.num_val, G.den_val]
    rfl

/-- Charge of one cleared summand. -/
abbrev mevB (k V cq : ℕ) : ℕ := 3*k + 1 + 2 * cq + 3 * opB V

lemma cval_cost (k : ℕ) (r : Σ i, Option (J i)) (x : Word A) :
    (G.cval k r x).cost ≤ mevB k V cq := by
  rcases r with ⟨i, _ | j⟩
  · have h1 : opCost ((commonDen (withThreshold G.frac a) i : ℕ) : ℚ)
        (((a i).den : ℕ) : ℚ) ≤ opB V := opCost_nat (G.cd_le i) (qden_le (G.thrBits i))
    have h2 : opCost ((-(a i).num : ℤ) : ℚ)
        ((((commonDen (withThreshold G.frac a) i / (a i).den : ℕ) : ℤ)) : ℚ) ≤ opB V := by
      refine opCost_fits (Fits.int ?_) (Fits.int ?_)
      · rw [Int.natAbs_neg]; exact qnum_le (G.thrBits i)
      · rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans (G.cd_le i)
    have h3 := opCost_fits (Fits.int (qnum_le (G.thrBits i))) Fits.zero
    simp only [cval, cvalFrom, bind_cost, tick_cost, ndivc_cost, imulc_cost, ndivc_val]
    unfold mevB
    omega
  · have h1 := G.num_cost i j x
    have h2 := G.den_cost i j
    have h3 : opCost ((commonDen (withThreshold G.frac a) i : ℕ) : ℚ)
        ((((G.cden i j).val : ℕ)) : ℚ) ≤ opB V := by
      rw [G.den_val]; exact opCost_nat (G.cd_le i) (G.den_le i j)
    have h4 : opCost (((G.cnum i j x).val : ℤ) : ℚ)
        ((((commonDen (withThreshold G.frac a) i / (G.cden i j).val : ℕ) : ℤ)) : ℚ) ≤ opB V := by
      rw [G.den_val, G.num_val]
      refine opCost_fits (Fits.int (G.num_abs i j x)) (Fits.int ?_)
      rw [Int.natAbs_natCast]
      exact (Nat.div_le_self _ _).trans (G.cd_le i)
    simp only [cval, cvalFrom, bind_cost, tick_cost, ndivc_cost, imulc_cost, ndivc_val]
    unfold mevB
    omega

lemma cval_abs (k : ℕ) [Fintype K] [DecidableEq K] (r : Σ i, Option (J i)) (x : Word A) :
    (G.cval k r x).val.natAbs ≤ 2 ^ ((∑ i, G.widths i) + 1) := by
  rw [G.cval_val]
  have h1 : ((clearFractions (withThreshold G.frac a) r.1 r.2).value x).natAbs ≤
      scoreBound (withThreshold G.frac a) r.1 := by
    rw [clearFractions, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ ((withThreshold G.frac a r.1 r.2).bound x)).trans
      (single_le_sum (f := fun j => (withThreshold G.frac a r.1 j).cap *
        (commonDen (withThreshold G.frac a) r.1 / (withThreshold G.frac a r.1 j).den))
        (fun _ _ => Nat.zero_le _) (mem_univ r.2))
  exact h1.trans ((extraBits_half (scoreBound (withThreshold G.frac a) r.1)).le.trans
    (half_le_pow (single_le_sum (f := G.widths) (fun _ _ => Nat.zero_le _) (mem_univ r.1))))

/-! ### The final comparisons -/

/-- One original rational comparison `a i ≤ ∑ j, f i j`, evaluated on a word. -/
def ccompare (js : ∀ i, Order (J i)) (x : Word A) (i : K) : Counted Bool := do
  let s ← csum (fun j => G.cvalue i j x) (js i).items
  cle (a i) s

lemma ccompare_val (js : ∀ i, Order (J i)) (x : Word A) (i : K) :
    (G.ccompare js x i).val = comparisons LocalFraction.value G.frac a x i := by
  have h := Order.sum_eq (js i) (fun j => (G.frac i j).value x)
  simp only [ccompare, bind_val, cle_val, csum_val, G.cvalue_val, comparisons, h]

/-- Charge of one final comparison. -/
abbrev mcmpB (V cq lj : ℕ) : ℕ :=
  sumB lj (2 * cq + opB V) (V + V) + opB ((V + V) + ((V + V) + 1) * lj)

lemma ccompare_cost {lj : ℕ} (js : ∀ i, Order (J i)) (hl : ∀ i, (js i).items.length ≤ lj)
    (x : Word A) (i : K) : (G.ccompare js x i).cost ≤ mcmpB V cq lj := by
  have hc : ∀ j ∈ (js i).items, (G.cvalue i j x).cost ≤ 2 * cq + opB V :=
    fun j _ => G.cvalue_cost i j x
  have hs : ∀ j ∈ (js i).items, Fits (G.cvalue i j x).val (V + V) := fun j _ => by
    rw [G.cvalue_val]; exact G.value_fits i j x
  have c1 := csum_cost' _ _ (hl i) hc hs
  have f1 := csum_fits' _ _ (hl i) hs
  have fa : Fits (a i) (V + V) := Fits.ofBits (by have := G.thrBits i; omega)
  have c2 : opCost (a i) (csum (fun j => G.cvalue i j x) (js i).items).val ≤
      opB ((V + V) + ((V + V) + 1) * lj) :=
    opCost_le' fa f1 (G := (V + V) + ((V + V) + 1) * lj) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _)
  simp only [ccompare, bind_cost, cle_cost]
  unfold mcmpB
  omega

/-! ### The setup -/

/-- Instrumented preparation of comparison `i`: the denominators and caps of its summands, the
common denominator, the score bound, the width (binary logarithm by halving) and the powers of
two up to `2^(width+1)`. -/
def ccompSetup (js : ∀ i, Order (J i)) (i : K) : Counted (ℕ × ℕ) := do
  let ps ← cmapM (fun j => do
    let D ← G.cden i j
    let C ← G.ccap i j
    pure (D, C)) (js i).items
  let P ← cprodM (fun p => pure p.1) ps
  let cd ← nmulc (a i).den P
  let q0 ← ndivc cd (a i).den
  let t0 ← nmulc (a i).num.natAbs q0
  let S ← csumN (fun p => do
    let q ← ndivc cd p.1
    nmulc p.2 q) ps
  let sb ← naddc t0 S
  let w ← clog2 sb sb
  let _ ← cpowList (w + 2)
  pure (cd, w)

lemma commonDen_eq (i : K) :
    commonDen (withThreshold G.frac a) i = (a i).den * ∏ j, (G.frac i j).den := by
  rw [commonDen, Fintype.prod_option]; rfl

lemma scoreBound_eq (i : K) :
    scoreBound (withThreshold G.frac a) i =
      (a i).num.natAbs * (commonDen (withThreshold G.frac a) i / (a i).den) +
      ∑ j, (G.frac i j).cap * (commonDen (withThreshold G.frac a) i / (G.frac i j).den) := by
  rw [scoreBound, Fintype.sum_option]; rfl

lemma psval (js : ∀ i, Order (J i)) (i : K) :
    (cmapM (fun j => do
      let D ← G.cden i j
      let C ← G.ccap i j
      pure (D, C)) (js i).items).val =
      (js i).items.map fun j => ((G.frac i j).den, (G.frac i j).cap) := by
  simp only [cmapM_val, bind_val, pure_val, G.den_val, G.cap_val]

lemma psprod (js : ∀ i, Order (J i)) (i : K) :
    (((js i).items.map fun j => ((G.frac i j).den, (G.frac i j).cap)).map fun x => x.1).prod =
      ∏ j, (G.frac i j).den := by
  simp only [List.map_map, Function.comp_def]; exact (js i).prod_eq _

lemma pssum (js : ∀ i, Order (J i)) (i : K) (C : ℕ) :
    (((js i).items.map fun j => ((G.frac i j).den, (G.frac i j).cap)).map
      fun x => x.2 * (C / x.1)).sum =
      ∑ j, (G.frac i j).cap * (C / (G.frac i j).den) := by
  simp only [List.map_map, Function.comp_def]; exact (js i).sum_eq' _

lemma ccompSetup_val (js : ∀ i, Order (J i)) (i : K) :
    (G.ccompSetup js i).val = (commonDen (withThreshold G.frac a) i, G.widths i) := by
  simp only [ccompSetup, bind_val, G.psval, cprodM_val, pure_val, nmulc_val, ndivc_val,
    csumN_val, naddc_val, G.psprod, G.pssum, ← G.commonDen_eq]
  refine Prod.ext rfl ?_
  simp only
  rw [clog2_val _ _ le_rfl, ← G.scoreBound_eq]
  rfl

/-- Charge of the preparation of one comparison. -/
abbrev mcompB (V cq lj : ℕ) : ℕ :=
  lj * (2 * cq + 1) + lj * opB V + 3 * opB V + lj * (3 * opB V) + opB V +
    (V + 1) * (3 * opB V) + (V + 2) * (opB (V + 3) + 1)

lemma ccompSetup_cost {lj : ℕ} (js : ∀ i, Order (J i)) (i : K)
    (hl : (js i).items.length ≤ lj) : (G.ccompSetup js i).cost ≤ mcompB V cq lj := by
  have hcd := G.cd_le i
  have hsb := G.sb_le i
  have h1 := G.psval js i
  have hP := G.psprod js i
  have hS := G.pssum js i
  have hcd' : (a i).den * ∏ j, (G.frac i j).den = commonDen (withThreshold G.frac a) i :=
    (G.commonDen_eq i).symm
  have hprod_le : ∏ j, (G.frac i j).den ≤ 2 ^ V :=
    (Nat.le_mul_of_pos_left _ (a i).den_pos).trans (hcd'.le.trans hcd)
  have hsplit := G.scoreBound_eq i
  have hS_le : ∑ j, (G.frac i j).cap *
      (commonDen (withThreshold G.frac a) i / (G.frac i j).den) ≤ 2 ^ V := by omega
  have ht0_le : (a i).num.natAbs *
      (commonDen (withThreshold G.frac a) i / (a i).den) ≤ 2 ^ V := by omega
  have c1 : (cmapM (fun j => do
      let D ← G.cden i j
      let C ← G.ccap i j
      pure (D, C)) (js i).items).cost ≤ lj * (2 * cq + 1) :=
    (cmapM_cost _ _ (fun j _ => by
      have k1 := G.den_cost i j
      have k2 := G.cap_cost i j
      simp only [bind_cost, pure_cost]
      omega)).trans (Nat.mul_le_mul_right _ hl)
  have c2 : (cprodM (fun p : ℕ × ℕ => (pure p.1 : Counted ℕ))
      ((js i).items.map fun j => ((G.frac i j).den, (G.frac i j).cap))).cost ≤
      lj * (0 + opB V) := by
    refine (cprodM_cost (fun p : ℕ × ℕ => (pure p.1 : Counted ℕ)) _ (c := 0) (G := V)
      (fun _ _ => le_rfl) (fun p hp => ?_) (fun p hp => ?_) ?_).trans ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact (G.frac i j).pos
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact (Nat.le_of_dvd (prod_pos fun _ _ => (G.frac i _).pos)
        (dvd_prod_of_mem (fun j => (G.frac i j).den) (mem_univ j))).trans hprod_le
    · simp only [pure_val]; rw [hP]; exact hprod_le
    · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl
  have c3 : ∀ cd, cd = commonDen (withThreshold G.frac a) i →
      (csumN (fun p => do
        let q ← ndivc cd p.1
        nmulc p.2 q) ((js i).items.map fun j =>
          ((G.frac i j).den, (G.frac i j).cap))).cost ≤ lj * (3 * opB V) := by
    rintro cd rfl
    refine (csumN_cost _ _ (c := 2 * opB V) (G := V) (fun p hp => ?_) ?_).trans ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have e1 := opCost_nat hcd (G.den_le i j)
      have e2 := opCost_nat (G.cap_le i j) ((Nat.div_le_self _ (G.frac i j).den).trans hcd)
      simp only [bind_cost, ndivc_cost, nmulc_cost, ndivc_val]
      omega
    · simp only [bind_val, ndivc_val, nmulc_val]; rw [hS]; exact hS_le
    · rw [List.length_map]
      exact (Nat.mul_le_mul_right _ hl).trans (Nat.mul_le_mul_left _ (by omega))
  have hw : G.widths i ≤ V := by
    have h := Nat.log_mono_right (b := 2) hsb
    rw [Nat.log_pow (by decide)] at h
    exact h
  have c4 : ∀ sb, sb = scoreBound (withThreshold G.frac a) i →
      (clog2 sb sb).cost ≤ (V + 1) * (3 * opB V) := by
    rintro sb rfl
    refine (clog2_cost _ _ hsb).trans (Nat.mul_le_mul_right _ ?_)
    have := Nat.log_mono_right (b := 2) hsb
    rw [Nat.log_pow (by decide)] at this; omega
  have c5 : ∀ w, w = G.widths i → (cpowList (w + 2)).cost ≤ (V + 2) * (opB (V + 3) + 1) := by
    rintro w rfl
    refine (cpowList_cost _).trans ?_
    have h6 : opB (G.widths i + 2 + 1) ≤ opB (V + 3) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (by omega)) 5) 2
    exact Nat.mul_le_mul (Nat.add_le_add_right hw 2) (Nat.add_le_add_right h6 1)
  have e5 := opCost_nat (x := (a i).den) (y := ∏ j, (G.frac i j).den) (G := V)
    (qden_le (G.thrBits i)) hprod_le
  have e6 := opCost_nat (x := commonDen (withThreshold G.frac a) i) (y := (a i).den) (G := V)
    hcd (qden_le (G.thrBits i))
  have e7 := opCost_nat (x := (a i).num.natAbs)
    (y := commonDen (withThreshold G.frac a) i / (a i).den) (G := V)
    (qnum_le (G.thrBits i)) ((Nat.div_le_self _ _).trans hcd)
  have e8 := opCost_nat
    (x := (a i).num.natAbs * (commonDen (withThreshold G.frac a) i / (a i).den))
    (y := ∑ j, (G.frac i j).cap *
      (commonDen (withThreshold G.frac a) i / (G.frac i j).den)) (G := V) ht0_le hS_le
  have hwe : (clog2 (scoreBound (withThreshold G.frac a) i)
      (scoreBound (withThreshold G.frac a) i)).val = G.widths i := clog2_val _ _ le_rfl
  simp only [ccompSetup, bind_cost, pure_cost, nmulc_cost, ndivc_cost, naddc_cost, h1, bind_val,
    cprodM_val, pure_val, nmulc_val, ndivc_val, csumN_val, naddc_val, hP, hS, hcd', ← hsplit, hwe]
  have d3 := c3 _ rfl
  have d4 := c4 _ rfl
  have d5 := c5 _ rfl
  simp only [zero_add] at c2
  unfold mcompB
  omega

/-- The whole setup: every comparison in the given order. -/
def csetup (ko : Order K) (js : ∀ i, Order (J i)) : Counted (List (ℕ × ℕ)) :=
  cmapM (G.ccompSetup js) ko.items

lemma csetup_val (ko : Order K) (js : ∀ i, Order (J i)) :
    (G.csetup ko js).val =
      ko.items.map fun i => (commonDen (withThreshold G.frac a) i, G.widths i) := by
  simp only [csetup, cmapM_val, G.ccompSetup_val]

lemma csetup_cost {lj : ℕ} (ko : Order K) (js : ∀ i, Order (J i))
    (hl : ∀ i, (js i).items.length ≤ lj) :
    (G.csetup ko js).cost ≤ ko.items.length * (mcompB V cq lj + 1) :=
  cmapM_cost _ _ fun i _ => G.ccompSetup_cost js i (hl i)

end CFrac
end ProductPanel
end ThresholdCounting
