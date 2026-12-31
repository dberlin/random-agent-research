module
public import CertifiedTables
public import MonoTheorem1

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ}
  (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
  (a : K → ℚ) (D U : K → ℕ) (ε : ℚ)

def input := monoInputSize io ko js f a ε + certificateSize D U + 1

abbrev data := withThreshold (encodeMonomials c f hd) a

/-- Scope extraction uses the measured binary-power filter, not a supplied
    support set. The threshold's extra slot has empty support. -/
def scope (i : K) : Option (J i) → Counted (Finset I)
  | none => pure ∅
  | some j => do
    tick (ko.items.length + (js i).items.length)
    scannedScope c io (f i j)

/-- Reserve a k-entry lookup for the multiplier also on the threshold
    branch. `scaledRead` additionally pays its scalar bits and arithmetic.
    The support scan and product do not enumerate assignments to it. -/
def access (i : K) : Option (J i) → (I → Bool) → Counted ℚ
  | none, _ => do
    tick (2*ko.items.length + scalarBits (a i))
    cneg (a i)
  | some j, x => do
    tick (2*ko.items.length + (js i).items.length + scalarBits (f i j).coeff)
    let r ← creduce c io (f i j) x
    cmul (f i j).coeff r

def readPrice (L : ℕ) := 4*L + (L*(L+1) + L*L + L*(8*(L+1)^2) + L*25) + opB L

def widthPrice (L : ℕ) := 2*L + L*(3*opB L)

def operandPrice (L : ℕ) := readPrice L + L + (4*L+5)^2 + 2*(L+L+1) + widthPrice L

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (J i)] in
lemma raw_le : monoInputSize io ko js f a ε + 1 ≤ input io ko js f a D U ε := by
  unfold input; omega

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (J i)] in
lemma cert_le (i : K) : scalarBits (D i : ℚ) + (extraBits (U i)+1) ≤ input io ko js f a D U ε :=
  (certificate_le D U i).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))

omit [Fintype K] [∀ i, Fintype (J i)] in
lemma access_val (i : K) (j : Option (J i)) (x : I → Bool) :
    (access c io ko js f a i j x).val = (data c f hd a i j).value x := by
  cases j with
  | none => simp only [access, bind_val, cneg_val, data, withThreshold, LocalFraction.value,
      Int.cast_neg, neg_div, Rat.num_div_den]
  | some j => simp only [access,bind_val,cmul_val,creduce_val,data,withThreshold,
      encodeMonomials,Monomial.fraction_value,Monomial.value_eq]

lemma read_bounds (i : K) (j : Option (J i)) (x : I → Bool) :
    let L := input io ko js f a D U ε
    (access c io ko js f a i j x).cost ≤ readPrice L ∧ Fits ((data c f hd a i j).value x) L := by
  intro L
  have raw : monoInputSize io ko js f a ε ≤ L := (Nat.le_succ _).trans (raw_le io ko js f a D U ε)
  have n := io.length.le.trans ((mis_io io ko js f a ε).trans raw)
  have k := (mis_ko io ko js f a ε).trans raw
  rw [← access_val c io ko js f hd a]
  cases j with
  | none =>
    have b : scalarBits (a i) ≤ L := (Nat.le_add_right _ _).trans
      ((monoV_le f a i).trans ((mis_bits io ko js f a ε).trans raw))
    have cost := opCost_fits (Fits.ofBits b) Fits.zero
    simp only [access,bind_val,bind_cost,tick_cost,cneg_cost,cneg_val]
    exact ⟨by unfold readPrice; omega,(Fits.ofBits b).neg⟩
  | some j =>
    have p := (mis_pow io ko js f a ε i j).trans raw
    have b := (mis_coeff io ko js f a ε i j).trans raw
    have t := (mis_js io ko js f a ε i).trans raw
    have r : Fits ((creduce c io (f i j) x).val : ℚ) 0 :=
      Fits.int (by simpa using creduce_abs c io (f i j) x)
    have price := opCost_fits (Fits.ofBits b) (r.mono (Nat.zero_le L))
    have prod := creduce_cost c io (f i j) x
    have step : (creduce c io (f i j) x).cost ≤ L*(L+1)+L*L+L*(8*(L+1)^2)+L*25 := by
      refine prod.trans ?_; gcongr
    simp only [access,bind_val,bind_cost,tick_cost,cmul_cost,cmul_val]
    refine ⟨?_,(Fits.ofBits b).mul r⟩
    unfold readPrice
    omega

def source : Source (fun _ : I => Bool) d (fun i => Option (J i))
    (input io ko js f a D U ε) (readPrice (input io ko js f a D U ε)) where
  data := data c f hd a
  access := access c io ko js f a
  value := access_val c io ko js f hd a
  cost i j x := (read_bounds c io ko js f hd a D U ε i j x).1
  fits i j x := (read_bounds c io ko js f hd a D U ε i j x).2

/-- The width function passed to `widthStore` uses the measured halving
    algorithm; `widthPrice` pays the lookup and binary computation. -/
def widths (i : K) := (clog2 (U i) (U i)).val

omit [Fintype K] [∀ i, Fintype (J i)] in
lemma widths_eq (i : K) : widths U i = extraBits (U i) := clog2_val _ _ le_rfl

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (J i)] in
lemma width_cost (i : K) :
    ko.items.length + (extraBits (U i)+1) + (clog2 (U i) (U i)).cost ≤
      widthPrice (input io ko js f a D U ε) := by
  let L := input io ko js f a D U ε
  have bound : Nat.log 2 (U i)+1 ≤ L := (Nat.le_add_left _ _).trans (cert_le io ko js f a D U ε i)
  have le := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (U i)).le.trans (pow_le_pow_of bound)
  have k : ko.items.length ≤ L := (mis_ko io ko js f a ε).trans
    ((Nat.le_succ _).trans (raw_le io ko js f a D U ε))
  exact Nat.add_le_add (by change ko.items.length + (Nat.log 2 (U i)+1) ≤ 2*L; omega)
    ((clog2_cost _ _ le).trans (Nat.mul_le_mul_right _ bound))

lemma operand_le {L : ℕ} (size : 3 ≤ L) : operandPrice L ≤ L^12 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le size
  unfold operandPrice readPrice widthPrice opB
  ring_nf
  omega

end ThresholdCounting.Certified.Succinct
