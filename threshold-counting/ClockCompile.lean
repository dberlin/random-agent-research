module

public import ClockPhase
public import ClockSupport
public import RationalExecute

@[expose] public section

/-! Instrumented compilation of the local phase factors: the twin of `ProductPanel.compile`. -/
namespace ThresholdCounting
open Counted Finset

lemma Fits.int {z : ℤ} {n : ℕ} (h : z.natAbs ≤ 2^n) : Fits (z : ℚ) n :=
  ⟨z, 1, one_ne_zero, by simp, h, by simpa using Nat.one_le_two_pow⟩

lemma start_le (i : ℕ) : start i ≤ 2^i := by
  cases i with
  | zero => simp [start]
  | succ i => exact Nat.pow_le_pow_right (by decide) (Nat.le_succ i)

/-- Instrumented `rationalFreq`: six charged operations. -/
def cfreq {b : ℕ} : Block b → ℕ → Counted ℚ
  | none, _ => pure 0
  | some q, j => do
    let a ← cadd (start q.2.val) j
    let c ← cmul 2 a
    let e ← cadd c 1
    let h ← cmul 2 (half b)
    let g ← cdiv e h
    cmul (if q.1 then 1 else -1) g

lemma cfreq_val {b : ℕ} (blk : Block b) (j : ℕ) : (cfreq blk j).val = rationalFreq blk j := by
  cases blk <;> rfl

abbrev freqS (β : ℕ) : ℕ := 3 * β + 5

lemma cfreq_spec {b β : ℕ} (hb : b ≤ β) (blk : Block b) {j : ℕ} (hj : j ≤ 2^β) :
    Fits (cfreq blk j).val (freqS β) ∧ (cfreq blk j).cost ≤ 6 * (4 * freqS β + 5)^2 := by
  cases blk with
  | none => exact ⟨Fits.zero, by simp [cfreq]⟩
  | some q =>
    have hs : start q.2.val ≤ 2^β := (start_le _).trans
      (Nat.pow_le_pow_right (by decide) (by have := q.2.isLt; omega))
    have hh : half b ≤ 2^(β+1) := by
      unfold half; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    have fs : Fits ((start q.2.val : ℕ) : ℚ) β := Fits.nat hs
    have fj : Fits (j : ℚ) β := Fits.nat hj
    have fh : Fits ((half b : ℕ) : ℚ) (β+1) := Fits.nat hh
    have fsg : Fits (if q.1 then (1:ℚ) else -1) 0 := by
      cases q.1
      · simpa using Fits.one.neg
      · simpa using Fits.one
    have a := fs.add fj
    have c := Fits.two.mul a
    have e := c.add Fits.one
    have h := Fits.two.mul fh
    have g := e.div h
    have r := fsg.mul g
    have e1 := opCost_le' fs fj (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    have e2 := opCost_le' Fits.two a (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    have e3 := opCost_le' c Fits.one (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    have e4 := opCost_le' Fits.two fh (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    have e5 := opCost_le' e h (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    have e6 := opCost_le' fsg g (G := freqS β) (by unfold freqS; omega) (by unfold freqS; omega)
    refine ⟨r.mono (by unfold freqS; omega), ?_⟩
    simp only [cfreq, bind_cost, cadd_cost, cmul_cost, cdiv_cost, cadd_val, cmul_val,
      cdiv_val]
    omega

section slot
variable {K : Type} [DecidableEq K] {b : K → ℕ}

/-- Instrumented mixed-radix digit `slot`: per listed comparison one index test, one block read
and one division with remainder. -/
def cslot (p : Box b) : List K → ℕ → K → Counted ℕ
  | [], _, _ => pure 0
  | i :: l, t, k => do
    tick (b i + 2 + opCost t (width (p i)))
    if k = i then pure (t % width (p i)) else cslot p l (t / width (p i)) k

lemma cslot_val (p : Box b) (l : List K) (t : ℕ) (k : K) : (cslot p l t k).val = slot p l t k := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    by_cases h : k = i <;> simp [cslot, slot, h, ih]

lemma cslot_cost (p : Box b) {τ : ℕ} (hb : ∀ i, b i ≤ τ) (l : List K) (t : ℕ) (ht : t ≤ 2^τ)
    (k : K) : (cslot p l t k).cost ≤ l.length * (τ + 2 + (4 * τ + 5)^2) := by
  induction l generalizing t with
  | nil => simp [cslot]
  | cons i l ih =>
    have hw : width (p i) ≤ 2^τ := (width_bound _).trans (Nat.pow_le_pow_right (by decide) (hb i))
    have h1 := opCost_le' (Fits.nat ht) (Fits.nat hw) (G := τ) le_rfl le_rfl
    have h2 := ih (t / width (p i)) ((Nat.div_le_self _ _).trans ht)
    have h3 := hb i
    by_cases h : k = i <;>
      simp only [cslot, bind_cost, tick_cost, h, ite_true, ite_false, pure_cost,
        List.length_cons] <;> rw [Nat.succ_mul] <;> omega

/-- The k digit visits and the terminal frequency each look up a block.
Read the scale row (at most 3k+1 cells), and allow the same price for each
digit's width lookup. A dyadic start and half are binary strings with one
set bit (or zero); each needs at most s+2 bit writes. -/
abbrev phaseReads (k s : ℕ) := k + (k + 1) * (k + (3*k + 1)) + 2 * (s + 2)

/-- One evaluation of a compiled local phase. -/
def cphaseEval (order : List K) (precision : ℕ) (p : Box b) (t : ℕ) (cv : Counted ℤ) (i : K) :
    Counted (ℚ × ℚ) := do
  let s ← cslot p order t i
  tick (phaseReads order.length (b i))
  let fq ← cfreq (p i) s
  let v ← cv
  let y ← cmul fq v
  crationalTurn precision y

lemma cphaseEval_val (order : List K) (precision : ℕ) (p : Box b) (t : ℕ) (cv : Counted ℤ)
    (i : K) : (cphaseEval order precision p t cv i).val =
      rationalTurn precision (rationalFreq (p i) (slot p order t i) * (cv.val : ℚ)) := by
  simp only [cphaseEval, bind_val, cmul_val, crationalTurn_val, cfreq_val, cslot_val]

abbrev phaseX (S vb : ℕ) : ℕ := freqS S + vb
abbrev phaseEvalB (kk S ev vb p : ℕ) : ℕ :=
  kk * (S + 2 + (4 * S + 5)^2) + phaseReads kk S + 6 * (4 * freqS S + 5)^2 + ev +
    (4 * phaseX S vb + 5)^2 + turnB p (phaseX S vb)
abbrev phaseR (S vb p : ℕ) : ℕ := 4 * (turnS p (phaseX S vb) + 1)

lemma cphaseEval_spec (order : List K) (precision : ℕ) (p : Box b) {S : ℕ}
    (hb : ∀ i, b i ≤ S) {t : ℕ} (ht : t ≤ 2^S) {cv : Counted ℤ} {ev vb : ℕ}
    (hc : cv.cost ≤ ev) (hv : cv.val.natAbs ≤ 2^vb) (i : K) :
    (cphaseEval order precision p t cv i).cost ≤ phaseEvalB order.length S ev vb precision ∧
    scalarBits (cphaseEval order precision p t cv i).val.1 +
      scalarBits (cphaseEval order precision p t cv i).val.2 ≤ phaseR S vb precision := by
  have hs : slot p order t i ≤ 2^S := (slot_bound p order t i).le.trans
    ((width_bound _).trans (Nat.pow_le_pow_right (by decide) (hb i)))
  obtain ⟨ff, fc⟩ := cfreq_spec (hb i) (p i) hs
  have fy : Fits (rationalFreq (p i) (slot p order t i) * (cv.val : ℚ)) (phaseX S vb) := by
    rw [← cfreq_val]; exact ff.mul (Fits.int hv)
  have c1 := cslot_cost p hb order t ht i
  have c2 := opCost_le' ff (Fits.int hv) (G := phaseX S vb) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)
  have c3 := crationalTurn_cost precision fy
  have c4 := crationalTurn_bits precision fy
  have h3 := hb i
  simp only [cphaseEval, bind_cost, tick_cost, cmul_cost, bind_val, cmul_val, cslot_val,
    cfreq_val] at fc c2 ⊢
  exact ⟨by unfold phaseEvalB phaseReads; omega, c4⟩

end slot

namespace ProductPanel
variable {I K : Type} {A : I → Type} {J : K → Type} {b : K → ℕ} {d : ℕ} {ε : ℚ}
variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

/-- Instrumented `compile`. `cval r x` is the charged evaluation of the integer summand `r`. -/
def ccompile (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (cval : (r : Σ i, J i) → Word A → Counted ℤ)
    (u : Tests b ε) : CTest A :=
  let precision := phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)
  terms.items.map fun r => ⟨(f r.1 r.2).scope, fun x =>
    cphaseEval ko.items precision u.1 u.2.val.val (cval r x) r.1⟩

omit [∀ i, Fintype (J i)] in
lemma ccompile_erase (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (cval : (r : Σ i, J i) → Word A → Counted ℤ)
    (hval : ∀ r x, (cval r x).val = (f r.1 r.2).value x) (u : Tests b ε) :
    erase (ccompile ko terms ε f cval u) = compile ko terms ε f u := by
  simp only [erase, ccompile, compile, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, CFactor.erase]
  refine congrArg (RationalFactor.mk _) (funext fun x => ?_)
  rw [cphaseEval_val, hval]
  rfl

omit [∀ i, Fintype (J i)] in
lemma ccompile_bdd (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (cval : (r : Σ i, J i) → Word A → Counted ℤ)
    {ev vb : ℕ} (hc : ∀ r x, (cval r x).cost ≤ ev) (hv : ∀ r x, (cval r x).val.natAbs ≤ 2^vb)
    (u : Tests b ε) :
    Bdd (ccompile ko terms ε f cval u) terms.items.length
      (phaseEvalB ko.items.length (∑ i, b i) ev vb
        (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)))
      (phaseR (∑ i, b i) vb
        (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length))) := by
  have hb : ∀ i, b i ≤ ∑ i, b i := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ht : u.2.val.val ≤ 2^(∑ i, b i) := u.2.val.isLt.le.trans (volume_bound u.1)
  refine ⟨by simp [ccompile], fun s hs x => ?_, fun s hs x => ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    exact (cphaseEval_spec ko.items _ u.1 hb ht (hc r x) (hv r x) r.1).1
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    exact (cphaseEval_spec ko.items _ u.1 hb ht (hc r x) (hv r x) r.1).2

end ProductPanel
end ThresholdCounting
