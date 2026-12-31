module

public import MixedClockPrep
public import MixedClockTest
public import FamiliesClock

/-! A stored rotation requires an actual sum over comparisons. The rational
turns in the bank are computed once per sampled test and distinct mask. -/
@[expose] public section
namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

variable {I K M : Type} [Fintype K] [DecidableEq K] [DecidableEq M]
    (ko : Order K) (mo : Order M) {b : K → ℕ} {ε : ℚ}
    (mask : M → Finset I) (coef : K → M → ℤ)

def rotateTerm (u : Tests b ε) (a : M) (i : K) : Counted ℚ := do
  let j ← cslot u.1 ko.items u.2.val.val i
  tick (phaseReads ko.items.length (b i))
  let y ← cfreq (u.1 i) j
  tick (ko.items.length + mo.items.length)
  cmul y (coef i a)

def rotateOne (u : Tests b ε) (a : M) : Counted (Rotation I) := do
  let s ← csum (rotateTerm ko mo coef u a) ko.items
  let t ← cmul 2 s
  tick mo.items.length
  pure ⟨mask a, t⟩

def rotateRow (u : Tests b ε) : Counted (M → Rotation I) :=
  Families.cfillD (Q := fun _ => Rotation I) (rotateOne ko mo mask coef u)
    (fun _ => ⟨∅,0⟩) mo.items

def rotateBank (us : Roster (Tests b ε)) : Counted (Tests b ε → M → Rotation I) :=
  Families.cfillD (Q := fun _ => M → Rotation I) (rotateRow ko mo mask coef)
    (fun _ _ => ⟨∅,0⟩) us.items

lemma rotateBank_val (us : Roster (Tests b ε)) :
    (rotateBank ko mo mask coef us).val = fun u a =>
      ⟨mask a, 2 * ∑ i, rationalFreq (u.1 i) (slot u.1 ko.items u.2.val.val i) * coef i a⟩ := by
  funext u a
  rw [rotateBank, Families.cfillD_apply _ _ us.items u (us.all u), rotateRow,
    Families.cfillD_apply _ _ _ _ (mo.all a)]
  simp only [rotateOne, bind_val, pure_val, cmul_val, csum_val, rotateTerm,
    cslot_val, cfreq_val, Order.sum_eq']

abbrev rotCharge (k m S L : ℕ) :=
  k * (S + 2 + (4 * S + 5)^2) + phaseReads k S + 6 * (4 * freqS S + 5)^2 +
    (k + m) + (2 * (freqS S + 1) + 2 * (3 * L + 1) + 1)^2

abbrev rowCharge (k m S L : ℕ) :=
  sumB k (rotCharge k m S L) (freqS S + 3 * L) +
    (2 * (1 + 1) + 2 * ((freqS S + 3 * L + 1) * k + 1) + 1)^2 + m

omit [DecidableEq M] in
lemma rotateTerm_spec {S L : ℕ} (hb : ∀ i, b i ≤ S)
    (hc : ∀ i a, (coef i a).natAbs ≤ 2 ^ (3 * L)) (u : Tests b ε) (a : M) (i : K)
    (hsum : ∑ i, b i ≤ S) :
    (rotateTerm ko mo coef u a i).cost ≤ rotCharge ko.items.length mo.items.length S L ∧
    Fits (rotateTerm ko mo coef u a i).val (freqS S + 3 * L) := by
  have ht : u.2.val.val ≤ 2 ^ S := u.2.val.isLt.le.trans
    ((volume_bound u.1).trans (Nat.pow_le_pow_right (by decide) hsum))
  have hs : slot u.1 ko.items u.2.val.val i ≤ 2 ^ S := (slot_bound u.1 ko.items _ i).le.trans
    ((width_bound _).trans (Nat.pow_le_pow_right (by decide) (hb i)))
  obtain ⟨ff, fc⟩ := cfreq_spec (hb i) (u.1 i) hs
  have cs := cslot_cost u.1 hb ko.items _ ht i
  have cm := opCost_le ff (Fits.int (hc i a))
  have hi := hb i
  simp only [rotateTerm, bind_cost, tick_cost, cmul_cost, bind_val, cmul_val, cslot_val]
  refine ⟨?_, ff.mul (Fits.int (hc i a))⟩
  unfold rotCharge phaseReads
  omega

omit [DecidableEq M] in
lemma rotateOne_cost {S L : ℕ} (hs : ∑ i, b i ≤ S)
    (hc : ∀ i a, (coef i a).natAbs ≤ 2 ^ (3 * L)) (u : Tests b ε) (a : M) :
    (rotateOne ko mo mask coef u a).cost ≤ rowCharge ko.items.length mo.items.length S L := by
  have hb (i) : b i ≤ S :=
    (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hs
  have h (i) := rotateTerm_spec ko mo coef hb hc u a i hs
  have cs := csum_cost (rotateTerm ko mo coef u a) ko.items (fun i _ => (h i).1) (fun i _ => (h i).2)
  have cm := opCost_le Fits.two (csum_fits (rotateTerm ko mo coef u a) ko.items (fun i _ => (h i).2))
  simp only [rotateOne, bind_cost, tick_cost, cmul_cost, pure_cost, rowCharge]
  omega

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 1200000 in
set_option synthInstance.maxSize 100000 in
lemma rotateBank_cost (us : Roster (Tests b ε)) {S L X : ℕ}
    (hs : ∑ i, b i ≤ S) (hc : ∀ i a, (coef i a).natAbs ≤ 2 ^ (3 * L))
    (hX : 2 ≤ X) (hS : S ≤ X) (hL : L ≤ X) (hk : ko.items.length ≤ X)
    (hm : mo.items.length ≤ X) (hu : us.items.length ≤ X ^ 133) :
    (rotateBank ko mo mask coef us).cost ≤ X ^ 256 := by
  have h (u : Tests b ε) : (rotateRow ko mo mask coef u).cost ≤
      mo.items.length * (rowCharge ko.items.length mo.items.length S L + 1) :=
    Families.cfillD_cost _ _ _ (rotateOne_cost ko mo mask coef hs hc u)
  have htotal := Families.cfillD_cost (rotateRow ko mo mask coef)
    (fun _ _ => ⟨∅,0⟩) us.items h
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 ko.items.length 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 mo.items.length 1 0 := ⟨by simpa using hm⟩
  have : Pw X 1 us.items.length 133 0 := ⟨by simpa using hu⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 S 1 0 := ⟨by simpa using hS⟩
  exact htotal.trans (Pw.bound1 X _ hX (by decide))

#print axioms rotateBank_val
#print axioms rotateBank_cost
end ThresholdCounting.Mixed
