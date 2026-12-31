module

public import MonoTheorem1
public import FamiliesCost
public import PatternRead

@[expose] public section

/-! The two operations used by the simultaneous list algorithm, for one succinct
family. Pinning changes only the law. The empirical distribution is built from
stored answer patterns, not by evaluating the monomials a second time. -/

namespace ThresholdCounting.MonoFamilies
open Counted Finset ProductPanel Families

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000

section Readout
variable {K : Type} [Fintype K] {m : ℕ}

/-- Compare a stored row with a pattern, budgeting a row lookup, the scan
of the comparison roster and both bit lookups at each position. -/
def cmatch (ko : Order K) (rows : Fin m → K → Bool) (o : K → Bool) (j : Fin m) : Counted ℕ :=
  ⟨if ko.items.all (fun k => decide (rows j k = o k)) then 1 else 0,
    m + 1 + ko.items.length * (2 * ko.items.length + 3)⟩

omit [Fintype K] in
lemma cmatch_le (ko : Order K) (rows : Fin m → K → Bool) (o : K → Bool) (j : Fin m) :
    (cmatch ko rows o j).val ≤ 1 := by
  unfold cmatch; simp only; split <;> decide

/-- The length is the number of rows of the returned answer array. -/
def cread (ko : Order K) (po : Order (K → Bool)) (rows : Fin m → K → Bool) :
    Counted ((K → Bool) → ℚ) :=
  cfillD (Q := fun _ => ℚ) (fun o => do
    tick (m + 1)
    let n ← csumN (cmatch ko rows o) (List.finRange m)
    cdiv (n : ℚ) (m : ℚ)) (fun _ => 0) po.items

lemma cread_val {I : Type} {A : I → Type} (ko : Order K) (po : Order (K → Bool))
    (rows : Fin m → K → Bool) (D : Fin m → Word A) (out : Word A → K → Bool)
    (h : ∀ j, rows j = out (D j)) :
    (cread ko po rows).val = fun o => eventFrequency D fun x => decide (out x = o) := by
  rw [cread, cfillD_val _ _ po]
  funext o
  have test (j : Fin m) : (cmatch ko rows o j).val = if rows j = o then 1 else 0 := by
    have iff : (ko.items.all fun k => decide (rows j k = o k)) = true ↔ rows j = o := by
      rw [List.all_eq_true]
      exact ⟨fun H => funext fun k => of_decide_eq_true (H k (ko.all k)),
        fun e k _ => decide_eq_true (congrFun e k)⟩
    simp only [cmatch, iff]
  simp only [bind_val, csumN_val, cdiv_val, test]
  exact pattern_read D out rows o h

abbrev readB (m k : ℕ) :=
  m + 1 + (m * (m + 1 + k * (2 * k + 3) + ThresholdCounting.opB m) + ThresholdCounting.opB m)

lemma cread_cost (ko : Order K) (po : Order (K → Bool)) (rows : Fin m → K → Bool) :
    (cread ko po rows).cost ≤ po.items.length * (readB m ko.items.length + 1) := by
  refine cfillD_cost _ _ _ fun o => ?_
  have hs : ((List.finRange m).map fun j => (cmatch ko rows o j).val).sum ≤ m := by
    simpa only [List.length_finRange, mul_one] using
      List.sum_map_le_mul (List.finRange m) (fun j => (cmatch ko rows o j).val)
        (c := 1) (fun j _ => cmatch_le ko rows o j)
  have hc := csumN_cost (cmatch ko rows o) (List.finRange m)
    (c := m + 1 + ko.items.length * (2 * ko.items.length + 3)) (G := m)
    (fun _ _ => le_rfl) (hs.trans (le_two_pow_self _))
  rw [List.length_finRange] at hc
  simp only [bind_cost, tick_cost, cdiv_cost, csumN_val]
  exact Nat.add_le_add_left (Nat.add_le_add hc (opCost_fits (Fits.natLe hs) (Fits.natSelf m))) _

end Readout

/-- Copy a pinned law into a coordinate table. Each entry pays for a
membership test on the prefix, a word lookup and writing the two probabilities. -/
def cpin {I : Type} [DecidableEq I] (io : Order I) (s : Finset I) (x : I → Bool) :
    Counted (I → Bool → ℚ) :=
  cfillD (Q := fun _ => Bool → ℚ) (fun i =>
    ⟨if i ∈ s then (if x i then (fun b => if b then 1 else 0) else
      (fun b => if b then 0 else 1)) else fairLaw i, 2 * io.items.length + 4⟩) fairLaw io.items

lemma cpin_val {I : Type} [DecidableEq I] (io : Order I) (s : Finset I) (x : I → Bool) :
    (cpin io s x).val = Families.pin fairLaw s x := by
  rw [cpin, cfillD_val _ _ io]
  funext i b
  by_cases hi : i ∈ s <;> cases hx : x i <;> cases b <;> simp [Families.pin, hi, hx]

lemma cpin_cost {I : Type} [DecidableEq I] (io : Order I) (s : Finset I) (x : I → Bool) :
    (cpin io s x).cost ≤ io.items.length * (2 * io.items.length + 4 + 1) :=
  cfillD_cost _ _ _ fun _ => le_rfl

private lemma overhead {X v k p m : ℕ} (hX : 2 ≤ X) (hv : v ≤ X) (hk : k ≤ X) (hp : p ≤ X)
    (hm : m ≤ X ^ 266) :
    v * (2 * v + 4 + 1) + p * (readB m k + 1) ≤ X ^ 1000 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 p 1 0 := ⟨by simpa using hp⟩
  have : Pw X 1 m 266 0 := ⟨by simpa using hm⟩
  exact Pw.bound1 X _ hX (by decide)

private lemma comparisons_bound {X k V q : ℕ} (hX : 2 ≤ X) (hk : k ≤ X) (hV : V ≤ X)
    (hq : q ≤ X ^ 12) : k * (CFrac.mcmpB V q X + 1) ≤ X ^ 30 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 V 1 0 := ⟨by simpa using hV⟩
  have : Pw X 1 q 12 0 := ⟨by simpa using hq⟩
  exact Pw.bound1 X _ hX (by decide)

variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K]
    {J : K → Type} [∀ k, Fintype (J k)] {d : ℕ} {τ : ℚ}
    (c : Cube) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (po : Order (K → Bool))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, ((f k j).support c).card ≤ d) (a : K → ℚ)

/-- On each selected word the exact comparisons are stored once, before
any reweighting. -/
def cans (ε : ℚ) (y : I → Bool) : Counted (K → Bool) :=
  cfillD (Q := fun _ => Bool) ((monoG c io ko js f hd a ε).ccompare js y) (fun _ => false) ko.items

lemma cans_val (ε : ℚ) (y : I → Bool) :
    (cans c io ko js f hd a ε y).val = comparisons (Monomial.value c) f a y := by
  rw [cans, cfillD_val _ _ ko]
  funext k
  simp only [CFrac.ccompare_val, monoG_frac, comparisons, encodeMonomials, Monomial.fraction_value]

lemma cans_cost (ε : ℚ) (y : I → Bool) :
    (cans c io ko js f hd a ε y).cost ≤ monoInputSize io ko js f a ε ^ 30 := by
  have ht := mis_two io ko js f a ε
  exact (cfillD_cost _ _ _ fun k => (monoG c io ko js f hd a ε).ccompare_cost js
    (mis_js io ko js f a ε) y k).trans (comparisons_bound ht (mis_ko io ko js f a ε)
      (mis_bits io ko js f a ε) (monoCq_le _ ht))

variable (hτ : 0 < τ) (s : Finset I) (x : I → Bool)

/-- Reference conditional law. No table expansion occurs even in the pure solver. -/
def lawAt (o : K → Bool) : ℚ :=
  eventFrequency (solve (Families.pin fairLaw s x) (fun _ => boolRoster) io ko js hτ
    (encodeMonomials c f hd) a).1 fun y => decide (comparisons (Monomial.value c) f a y = o)

lemma lawAt_valid (hr : τ ≤ 1) :
    (∀ o, 0 ≤ lawAt c io ko js f hd a hτ s x o) ∧
    ∀ S : Finset (K → Bool), |∑ o ∈ S, lawAt c io ko js f hd a hτ s x o -
      eventMass (Families.pin fairLaw s x) (fun y => decide (comparisons (Monomial.value c) f a y ∈ S))| ≤ τ := by
  have cert := solve_spec (Families.pin fairLaw s x) (fun _ => boolRoster) io ko js hτ hr
    (encodeMonomials c f hd) a (pin_nonneg (fun _ _ => by norm_num [fairLaw]) s x)
    (pin_total (fun _ => by norm_num [fairLaw]) s x)
  have eq : comparisons LocalFraction.value (encodeMonomials c f hd) a =
      comparisons (Monomial.value c) f a := by
    funext y k; simp only [comparisons, encodeMonomials, Monomial.fraction_value]
  rw [eq] at cert
  refine ⟨fun o => (cert.2.2.1 fun p => decide (p = o)).1.1, fun S => ?_⟩
  unfold lawAt
  rw [frequency_sum _ (comparisons (Monomial.value c) f a) S]
  exact (cert.2.2.1 fun p => decide (p ∈ S)).2.trans (by linarith)

/-- Conditional call, including the frequency table consumed in the score. -/
def ccall : Counted ((K → Bool) → ℚ) := do
  let μ ← cpin io s x
  ((monoG c io ko js f hd a τ).ctables μ (fun _ => boolRoster) io ko js hτ).readout fun _ r => do
    cread ko po r.2

lemma ccall_val : (ccall c io ko js po f hd a hτ s x).val = lawAt c io ko js f hd a hτ s x := by
  unfold lawAt
  simp only [ccall, SizedRun.readout_eq, bind_val, cpin_val]
  refine cread_val ko po _ (solve (Families.pin fairLaw s x) (fun _ => boolRoster) io ko js hτ
    (encodeMonomials c f hd) a).1 (comparisons (Monomial.value c) f a) ?_
  intro j
  funext k
  rw [((monoG c io ko js f hd a τ).ctables_val (Families.pin fairLaw s x)
    (fun _ => boolRoster) io ko js hτ).2 j k]
  simp only [monoG_frac, comparisons, encodeMonomials, Monomial.fraction_value]

abbrev callSize (τ : ℚ) : ℕ :=
  monoInputSize io ko js f a τ + ⌈1 / τ⌉₊ + PanelCost.size (mwidths c f hd a)

theorem ccall_cost :
    (ccall c io ko js po f hd a hτ s x).cost ≤ callSize c io ko js f hd a τ ^ (18620 * 2 ^ d + 1) ∧
    ∀ o, Fits ((ccall c io ko js po f hd a hτ s x).val o)
      (2 * (callSize c io ko js f hd a τ ^ 266 + 1)) := by
  let G := monoG c io ko js f hd a τ
  let L := monoInputSize io ko js f a τ
  let X := callSize c io ko js f hd a τ
  have hL : 2 ≤ L := mis_two io ko js f a τ
  have hLX : L ≤ X := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hX := hL.trans hLX
  have hv := mis_io io ko js f a τ
  have hk := mis_ko io ko js f a τ
  have hV : monoBits f a ≤ L ^ 2 := (mis_bits io ko js f a τ).trans (Nat.le_self_pow (by decide) _)
  have hs : (∑ k, G.widths k) ≤ monoBits f a := mono_widths_sum_le c f hd a
  have hw : ∀ i b, scalarBits (Families.pin fairLaw s x i b) ≤ L := by
    intro i b
    unfold Families.pin
    split_ifs
    · exact (show scalarBits 1 ≤ 2 by decide).trans hL
    · exact (show scalarBits 0 ≤ 2 by decide).trans hL
    · rw [scalarBits_fair]; exact mis_three io ko js f a τ
  have hc : (G.ctables (Families.pin fairLaw s x) (fun _ => boolRoster) io ko js hτ).cost ≤
      X ^ (18620 * 2 ^ d) :=
    G.cost_le (Families.pin fairLaw s x) (fun _ => boolRoster) io ko js hτ L hL hv hk
      (fun _ => hL) hw (mis_js io ko js f a τ)
      (mis_len io ko js f a τ) (mis_eps io ko js f a τ) hV hs (monoCq_le _ hL)
  have hm : G.mcount io ko hτ ≤ X ^ 266 := G.mcount_le io ko js hτ L hL hv hk
    (mis_len io ko js f a τ) (mis_eps io ko js f a τ) hV hs (monoCq_le _ hL)
  constructor
  · have hp : po.items.length ≤ X := by
      rw [po.length]
      exact (panel_parameters (mwidths c f hd a)).1.trans (Nat.le_add_left _ _)
    have hor := overhead hX (io.length.le.trans (hv.trans hLX)) (hk.trans hLX) hp hm
    have hr := cread_cost ko po (G.ctables (Families.pin fairLaw s x) (fun _ => boolRoster)
      io ko js hτ).val.2
    have ho := (Nat.add_le_add (cpin_cost io s x) hr).trans hor
    have hpow : X ^ 1000 ≤ X ^ (18620 * 2 ^ d) :=
      Nat.pow_le_pow_right (by omega) (by have := Nat.one_le_two_pow (n := d); omega)
    simp only [ccall, SizedRun.readout_eq, bind_cost, cpin_val]
    rw [pow_succ, add_left_comm]
    exact (Nat.add_le_add hc (ho.trans hpow)).trans
      (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hX)
  · intro o
    rw [ccall_val, lawAt]
    exact (eventFrequency_fits _ _).mono (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right ((Nat.log_le_self 2 _).trans hm) 1))

end ThresholdCounting.MonoFamilies
