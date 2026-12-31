module
public import MixedCertifiedPrep

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ}
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (D U : K → ℕ) (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
  (q : ℕ) {ε : ℚ} (he : 0 < ε)

abbrev termsAt := count io.items.length (panelRoster ko (bitsAt U) he).items.length
  (precision (bitsAt U) ε)

/-- `feed` transports only the dependent output type. The argument of
    `follow` is the measured normalization, including the stored widths. -/
def batchAt : Counted (Batch I (termsAt io ko U he)) :=
  feed (expected := P.expectedAt ko D U q) (fun z : Prepared I K (P.Mk ko) =>
    Batch I (count io.items.length (panelRoster ko z.bits he).items.length (precision z.bits ε)))
    (P.prepareAt io ko D U q) (P.prepareAt_val io ko D U q) (P.follow ko O io js hp q he)

omit [Fintype I] [∀ i, Fintype (J i)] [DecidableEq K] in
theorem flag_set : (univ.filter fun a => (P.expectedAt ko D U q).free a) = P.exemptAt ko D U q := by
  ext a; simp [expectedAt]

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem evalAt_val (u : Tests (bitsAt U) ε) (j : Σ i, Option (J i)) (y : Bits I) :
    (P.revalFrom ko ε D (P.constantAt D) (bitsAt U) u j y).val =
      ((P.testsAt ko D U ε u).tab j).angle y := by
  obtain ⟨i, oj⟩ := j
  cases oj <;> simp only [revalFrom, cvalFrom, bind_val, pure_val, cmul_val, cfreq_val,
    cslot_val, cscale_val] <;> rfl

noncomputable def selectionAt : Fin (termsAt io ko U he) → Word (Sup p) :=
  mSel O io (maskOrder _) (P.exemptAt ko D U q) hp (max d q-1) (precision (bitsAt U) ε)
    (precision_pos _ he) (panelRoster ko (bitsAt U) he) (P.testsAt ko D U ε)

private theorem stored_selection :
    (cmSel io (termOrder ko js) (maskOrder (P.maskList ko).length) O
      (P.revalFrom ko ε D (P.constantAt D) (bitsAt U)) (P.exemptAt ko D U q) (lawSpec hp)
      (max d q-1) (precision (bitsAt U) ε) (precision_pos _ he) (panelRoster ko (bitsAt U) he)
      (fun u => troot (P.testsAt ko D U ε) u)).val = P.selectionAt io ko D U O hp q he :=
  cmSel_val io (termOrder ko js) (maskOrder (P.maskList ko).length) O
    (F0 := P.testsAt ko D U ε) (P.evalAt_val ko D U) _ hp _ _ _ _ (P.testsAt ko D U ε)
    _ (fun u => Rep.root _ u)

theorem batchAt_val : (P.batchAt io ko js D U O hp q he).val.2 =
    fun j => emb (P.selectionAt io ko D U O hp q he j) := by
  simp only [batchAt, feed_val, follow, bind_val, pure_val, prepareLaw_val, rotateBank_val,
    Order.toFinset_eq, flag_set]
  exact congrArg (fun z j => emb (z j)) (stored_selection P io ko js D U O hp q he)

omit [∀ i, Fintype (J i)] in
theorem precisionAt_le (hr : ε ≤ 1) : precision (bitsAt U) ε ≤ 1 := by
  have : (1 : ℚ) ≤ Fintype.card (Box (bitsAt U)) := by exact_mod_cast Fintype.card_pos
  unfold precision
  rw [div_le_one (by positivity)]
  linarith

open scoped Classical
include hp he in
private theorem event_bound (hd : P.ClearsAt D) (hu : P.RangeAt ko D U)
    {m : ℕ} (out : Fin m → Word (Sup p)) (hm : 0 < m)
    (herr : ∀ u, ‖mix (uniform _) (fun j => (P.testsAt ko D U ε u).value (emb (out j))) -
      mix (law (fun i a => (supWeight p i a : ℝ)))
        (fun y => (P.testsAt ko D U ε u).value (emb y))‖ ≤ (precision (bitsAt U) ε : ℝ))
    (e : (K → Bool) → Bool) :
    |eventFrequency (fun j => emb (out j)) (e ∘ P.answer) -
      eventMass (bitLaw p) (e ∘ P.answer)| ≤ ε / 2 := by
  let b := bitsAt U
  let t := P.testsAt ko D U ε
  let μ := fun i a => (supWeight p i a : ℝ)
  let ρ := precision b ε
  have pos := precision_pos b he
  obtain ⟨a, size, panel⟩ := omixed_panel (b := b) (P.scoreAt D) (P.mask ko) (P.coefAt ko D)
    ko.perm (by exact_mod_cast he : (0:ℝ) < ε) (P.halfAt ko D U hu) e
  let g := fun y : Word (Sup p) => if e (P.answer (emb y)) then (1:ℂ) else 0
  have hpoint (y : Word (Sup p)) :
      ‖g y - ∑ u, a u * (t u).value (emb y)‖ ≤ (ε : ℝ)/8 := by
    have point := panel (emb y)
    have eq := P.answersAt ko D hd (emb y)
    unfold totalAt at eq
    rw [eq] at point
    exact point
  have nn (y : Word (Sup p)) : 0 ≤ outputLaw out y := by
    refine sum_nonneg fun j _ => ?_
    split <;> simp [uniform]
  have err := expansion_transfer (w := law μ) (w' := outputLaw out) (a := a)
    (F := fun u y => (t u).value (emb y)) (t := g) (A := Fintype.card (Box b))
    (δ := (ε : ℝ)/8) (ρ := ρ) (fun y => prod_nonneg fun i _ => supWeight_nonneg i _)
    (law_mass (supWeight_total hp)) nn (outputLaw_mass out hm) (by exact_mod_cast pos.le)
    size hpoint (fun u => by rw [outputLaw_mix]; exact herr u)
  have budget : (Fintype.card (Box b) : ℝ) * ρ = ε / 4 := by
    have : 0 < (Fintype.card (Box b) : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold ρ precision
    push_cast
    field_simp
  have lawEq : ((eventMass (bitLaw p) (e ∘ P.answer) : ℝ) : ℂ) = mix (law μ) g := by
    unfold g μ
    rw [law_emb hp (fun x => if e (P.answer x) then (1:ℂ) else 0)]
    simp only [eventMass, Rat.cast_sum, Complex.ofReal_sum, Function.comp]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  have freqEq : ((eventFrequency (fun j => emb (out j)) (e ∘ P.answer) : ℝ) : ℂ) =
      mix (uniform _) (fun j => g (out j)) := by
    rw [eventFrequency_cast]; simp only [g, Function.comp]
  rw [budget, outputLaw_mix, ← freqEq, ← lawEq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at err
  have goal : |((eventFrequency (fun j => emb (out j)) (e ∘ P.answer) -
      eventMass (bitLaw p) (e ∘ P.answer) : ℚ) : ℝ)| ≤ ((ε / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast goal

/-- Total variation in the finite event formulation, for the actual
    instrumented run and the original rational weak or strict answers. -/
theorem batchAt_spec (hd : P.ClearsAt D) (hu : P.RangeAt ko D U)
    (hread : P.ReadAt ko D U q R) (hr : ε ≤ 1) :
    let ys := (P.batchAt io ko js D U O hp q he).val.2
    0 < termsAt io ko U he ∧ (∀ j, 0 < wordMass (bitLaw p) (ys j)) ∧
    ∀ e : (K → Bool) → Bool,
      |eventFrequency ys (e ∘ P.answer) - eventMass (bitLaw p) (e ∘ P.answer)| ≤ ε / 2 := by
  rw [batchAt_val]
  let b := bitsAt U
  let out := P.selectionAt io ko D U O hp q he
  let us := panelRoster ko b he
  have pos := precision_pos b he
  have hm : 0 < termsAt io ko U he := count_pos (roster_pos us) pos
  refine ⟨hm, fun j => prod_pos fun i _ => (out j i).2, ?_⟩
  apply event_bound P ko D U hp he hd hu out hm
  exact mSel_error O io (maskOrder _) (P.exemptAt ko D U q) hp (max d q-1) _ pos
    (precisionAt_le U hr) us (P.testsAt ko D U ε)
    (fun u => (P.shapeAt ko D U hread ε u).mono (by omega) (by omega))

end ThresholdCounting.Mixed.MixedInput
