module

public import MixedClockRoot
public import FamiliesClock

@[expose] public section

/-!
# Instrumented exact evaluation of mixed comparisons on a word

`cS i x` evaluates the normalized integer score `S_i(x)` (the table summands by `cval`, every
parity sign charged one step per coordinate, every product and sum charged `opCost`), and
`cans x` returns the answers `S_i(x) ≥ 0`, which are the original answers (`answers_eq`).
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

/-- `none` followed by the given order. -/
def optOrder {α : Type} (o : Order α) : Order (Option α) where
  items := none :: o.items.map some
  unique := List.nodup_cons.mpr ⟨by simp, o.unique.map (Option.some_injective _)⟩
  all := by
    rintro (_ | a)
    · simp
    · simp [o.all a]

/-- A parity sign, charged one step per coordinate. -/
def cchiZ {I : Type} (n : ℕ) (a : Finset I) (x : Bits I) : Counted ℤ := do
  tick (n + 1)
  pure (chi a x)

namespace MixedInput
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)
variable (ko : Order K) (js : ∀ i, Order (J i))

/-- Integer score using the tables actually constructed by normalization. -/
def cSFrom (z : Prepared I K (P.Mk ko)) (i : K) (x : Bits I) : Counted ℤ := do
  let t ← cisum (fun oj => P.cvalFrom z.den z.ct i oj x) (optOrder (js i)).items
  let s ← cisum (fun a => do
    let c ← cchiZ (Fintype.card I) (z.mask a) x
    imulc (z.coef i a) c) z.order.items
  iaddc t s

/-- Reference value used in the readout proof. -/
def cS := P.cSFrom ko js (P.reference ko 0)

omit [DecidableEq K] in
lemma cS_val (i : K) (x : Bits I) : (P.cS ko js i x).val = P.S ko x i := by
  have h1 : ((optOrder (js i)).items.map fun oj => (P.cval i oj x).val).sum =
      ∑ oj, (P.score i oj).value x := by
    simp only [cval_val]; exact Order.sum_eq' _ _
  have h2 : ((maskOrder (P.maskList ko).length).items.map fun a =>
      (imulc (P.coef ko i a) (cchiZ (Fintype.card I) (P.mask ko a) x).val).val).sum =
      ∑ a, P.coef ko i a * chi (P.mask ko a) x := by
    simp only [cchiZ, bind_val, tick, pure_val, imulc_val]; exact Order.sum_eq' _ _
  simp only [cS, cSFrom, reference, bind_val, cisum_val, iaddc_val,
    show P.cvalFrom P.den P.constant = P.cval from rfl]
  rw [h1, h2]
  rfl

/-- Reserve indexed reads of the mask roster, coefficient bank and word bits,
then charge the integer comparison at the actual size of the computed score. -/
def cansFrom (z : Prepared I K (P.Mk ko)) (x : Bits I) : Counted (K → Bool) :=
  Families.cfillD (Q := fun _ : K => Bool) (fun i => do
    tick (2 * (Fintype.card K + z.order.items.length + Fintype.card I + 1)^3)
    let v ← P.cSFrom ko js z i x
    tick (opCost (v : ℚ) 0)
    pure (decide (0 ≤ v))) (fun _ => false) ko.items

def cans := P.cansFrom ko js (P.reference ko 0)

lemma cansFrom_reference (q : ℕ) :
    P.cansFrom ko js (P.reference ko q) = P.cans ko js := rfl

lemma cans_val (x : Bits I) : (P.cans ko js x).val = P.answer x := by
  rw [← P.answers_eq ko x, cans, cansFrom, Families.cfillD_val _ _ ko]
  funext i
  simp only [bind_val, pure_val, show P.cSFrom ko js (P.reference ko 0) = P.cS ko js from rfl, cS_val]
  rfl

section cost
variable {q L : ℕ} (hL : P.normSize q ≤ L)
include hL

omit [DecidableEq K] in
lemma cS_cost (i : K) (x : Bits I) : (P.cS ko js i x).cost ≤
    (L + 1) * (L + 4 * opB (16 * L) + opB (16 * L)) +
      L * ((L + 1) + opB (16 * L) + opB (16 * L)) + opB (16 * L) := by
  have hJ : (optOrder (js i)).items.length ≤ L + 1 := by
    have h1 := (js i).unique.length_le_card
    have h2 := P.nL_J hL i
    simp only [optOrder, List.length_cons, List.length_map]; omega
  have hm : (maskOrder (P.maskList ko).length).items.length ≤ L := by
    simp only [maskOrder, List.length_finRange]; exact P.nL_masks ko hL
  have hn := P.nL_card_I hL
  have h3 := succ_le_two_pow L (P.nL_two hL)
  have hA : ∀ len, len ≤ L + 1 → (len + 1) * 2 ^ (5 * L) ≤ 2 ^ (16 * L) := fun len hl => by
    calc _ ≤ 2 ^ L * 2 ^ (5 * L) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (6 * L) := by rw [← pow_add]; ring_nf
      _ ≤ _ := pow_le_pow_of (by omega)
  have c1 := cisum_cost (fun oj => P.cval i oj x) (optOrder (js i)).items
    (c := L + 4 * opB (16 * L)) (A := 2 ^ (5 * L)) (G := 16 * L)
    (fun oj _ => (P.cval_spec hL i oj x).1) (fun oj _ => (P.cval_spec hL i oj x).2) (hA _ hJ)
  let g : P.Mk ko → Counted ℤ := fun a => do
    let c ← cchiZ (Fintype.card I) (P.mask ko a) x
    imulc (P.coef ko i a) c
  have hgv : ∀ a, (g a).val.natAbs ≤ 2 ^ (5 * L) := fun a => by
    have := P.nL_coef ko hL i a
    have h5 : 2 ^ (3 * L) ≤ 2 ^ (5 * L) := pow_le_pow_of (by omega)
    have hc : (chi (P.mask ko a) x).natAbs = 1 := by
      rcases chi_sign (P.mask ko a) x with e | e <;> simp [e]
    simp only [g, cchiZ, bind_val, tick, pure_val, imulc_val]
    rw [Int.natAbs_mul, hc, mul_one]
    exact this.trans h5
  have hgc : ∀ a, (g a).cost ≤ (L + 1) + opB (16 * L) := fun a => by
    have hc : opCost ((P.coef ko i a : ℤ) : ℚ) ((chi (P.mask ko a) x : ℤ) : ℚ) ≤ opB (16 * L) :=
      opCost_fits (Fits.int ((P.nL_coef ko hL i a).trans (pow_le_pow_of (by omega))))
        (Fits.int (by rcases chi_sign (P.mask ko a) x with e | e <;> simp [e, Nat.one_le_two_pow]))
    simp only [g, cchiZ, bind_cost, tick_cost, pure_cost, imulc_cost, bind_val, pure_val]
    omega
  have c2 := cisum_cost g (maskOrder (P.maskList ko).length).items
    (fun a _ => hgc a) (fun a _ => hgv a) (hA _ (by omega))
  have v1 := isum_natAbs_le _ _ fun oj (_ : oj ∈ (optOrder (js i)).items) =>
    (P.cval_spec hL i oj x).2
  have v2 := isum_natAbs_le _ _ fun a (_ : a ∈ (maskOrder (P.maskList ko).length).items) => hgv a
  have c3 : opCost (((optOrder (js i)).items.map fun oj => (P.cval i oj x).val).sum : ℚ)
      ((((maskOrder (P.maskList ko).length).items.map fun a => (g a).val).sum : ℤ) : ℚ) ≤
      opB (16 * L) :=
    opCost_fits (Fits.int (v1.trans (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (hA _ hJ)))) (Fits.int (v2.trans (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (hA _ (by omega)))))
  simp only [cS, cSFrom, reference, bind_cost, iaddc_cost, cisum_val,
    show P.cvalFrom P.den P.constant = P.cval from rfl]
  change (cisum _ _).cost + ((cisum g _).cost + _) ≤ _
  have m1 : (optOrder (js i)).items.length * (L + 4 * opB (16 * L) + opB (16 * L)) ≤
      (L + 1) * (L + 4 * opB (16 * L) + opB (16 * L)) := Nat.mul_le_mul_right _ hJ
  have m2 : (maskOrder (P.maskList ko).length).items.length *
      ((L + 1) + opB (16 * L) + opB (16 * L)) ≤ L * ((L + 1) + opB (16 * L) + opB (16 * L)) :=
    Nat.mul_le_mul_right _ hm
  calc _ ≤ (optOrder (js i)).items.length * (L + 4 * opB (16 * L) + opB (16 * L)) +
        ((maskOrder (P.maskList ko).length).items.length * ((L + 1) + opB (16 * L) +
          opB (16 * L)) + opB (16 * L)) := Nat.add_le_add c1 (Nat.add_le_add c2 c3)
    _ ≤ _ := by omega

/-- Bound for the instrumented answers. -/
abbrev cansB (L : ℕ) : ℕ :=
  L * (2 * (L + L + L + 1)^3 + ((L + 1) * (L + 4 * opB (16 * L) + opB (16 * L)) +
      L * ((L + 1) + opB (16 * L) + opB (16 * L)) + opB (16 * L) + opB (16 * L)) + 1)

lemma cans_cost (x : Bits I) : (P.cans ko js x).cost ≤ cansB L := by
  have hK := P.nL_card_K hL
  have hk : ko.items.length ≤ L := ko.unique.length_le_card.trans hK
  have hm : (P.reference ko 0).order.items.length ≤ L := by
    simp only [reference, maskOrder, List.length_finRange]; exact P.nL_masks ko hL
  have hn := P.nL_card_I hL
  unfold cans cansFrom cansB
  refine (Families.cfillD_cost _ _ _ ?_).trans (Nat.mul_le_mul_right _ hk)
  intro i
  have hsign : opCost ((P.S ko x i : ℤ) : ℚ) 0 ≤ opB (16 * L) :=
    opCost_fits (Fits.int (((P.S_natAbs ko x i).trans (P.nL_bound ko hL i)).trans
      (pow_le_pow_of (by omega)))) Fits.zero
  simp only [bind_cost, tick_cost, pure_cost, add_zero,
    show P.cSFrom ko js (P.reference ko 0) = P.cS ko js from rfl, cS_val]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.add_le_add (P.cS_cost ko js hL i x) hsign)

end cost
end MixedInput
end ThresholdCounting.Mixed
