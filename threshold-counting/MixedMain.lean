module

public import MixedEstimate
public import RationalRoster

@[expose] public section

/-!
# Theorem 6 (mixed comparisons)

Paper, Theorem 6: "Assume the mean hypothesis for `R`. ... For every rational `0 < ε ≤ 1` there is
a deterministic algorithm that returns a nonempty uniform list of supported words whose joint
answer law is within `ε` of the true joint answer law in total variation."

`mixedList` is the algorithm: normalize (`MixedNormal`), take the Lemma 5 tests (`panelTest` on
the sampled panel `panelRoster`), and run the recursive selection `mSel` with fuel
`max d q - 1` (so at least one, and at most `max 1 D`, selection levels; the outer selection is
performed even when `D = 0`) at accuracy `ρ = ε/(4P)`, `P = |Box b|`.

`mixed_counting` is Theorem 6: the list is nonempty, every word is supported, and for every
event of the joint answers the empirical frequency is within `ε/2 ≤ ε` of the true probability.
Total variation for a finite joint answer space is the supremum over events, so this is the
claimed total-variation bound.
-/


namespace ThresholdCounting.Mixed
noncomputable section
open Finset ParityScope ProductPanel
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {R : ℕ}

/-- The explicit order of the merged masks. -/
def maskOrder (n : ℕ) : Order (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

namespace MixedInput
variable (P : MixedInput I K J d)

/-- The mixed tests: one per sampled packed index of the Lemma 5 panel. -/
def tests (ko : Order K) (ε : ℚ) (u : Tests (P.width ko) ε) :
    Test I (Σ i, Option (J i)) (P.Mk ko) :=
  opanelTest P.score (P.mask ko) (P.coef ko) ko.items u.1 u.2.val

/-- `ρ = ε / (4P)` with `P = |Box b|`. -/
def rho (ko : Order K) (ε : ℚ) : ℚ := ε / (4 * Fintype.card (Box (P.width ko)))

omit [Fintype I] in
lemma rho_pos (ko : Order K) {ε : ℚ} (he : 0 < ε) : 0 < P.rho ko ε := by
  unfold rho
  have : 0 < Fintype.card (Box (P.width ko)) := Fintype.card_pos
  positivity

omit [Fintype I] in
lemma rho_le (ko : Order K) {ε : ℚ} (hr : ε ≤ 1) : P.rho ko ε ≤ 1 := by
  unfold rho
  have : (1 : ℚ) ≤ Fintype.card (Box (P.width ko)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_one (by positivity)]
  linarith

/-- The list length. -/
def len (io : Order I) (ko : Order K) {ε : ℚ} (he : 0 < ε) : ℕ :=
  count io.items.length (panelRoster ko (P.width ko) he).items.length (P.rho ko ε)

/-- **The algorithm of Theorem 6**, as words of supported letters. -/
def mixedSel (O : MeanOracle R) (io : Order I) (ko : Order K) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε) :
    Fin (P.len io ko he) → Word (Sup p) :=
  mSel O io (maskOrder _) (P.exempt ko q) hp (max d q - 1) (P.rho ko ε) (P.rho_pos ko he)
    (panelRoster ko (P.width ko) he) (P.tests ko ε)

/-- **The algorithm of Theorem 6**: the returned list of bit words. -/
def mixedList (O : MeanOracle R) (io : Order I) (ko : Order K) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε) :
    Fin (P.len io ko he) → Bits I :=
  fun j => emb (P.mixedSel O io ko hp q he j)

omit [Fintype I] in
lemma tests_shape (ko : Order K) (q : ℕ) (ε : ℚ) (hread : P.ReadBound ko q R)
    (u : Tests (P.width ko) ε) : Shape (P.exempt ko q) R d q (P.tests ko ε u) := by
  refine ⟨fun j => ?_, fun a ha => ?_, fun i => ?_⟩
  · exact (P.score j.1 j.2).size
  · exact opanel_grid P.score (P.mask ko) (P.coef ko) ko.items u.1 u.2.val a q (P.exempt_grid ko ha)
  · exact hread i

/-- **Theorem 6 (mixed comparisons).** Under the mean hypothesis for read bound `R` (here: one
mean algorithm `O` for `R`), for every rational `0 < ε ≤ 1`, the list `mixedList` is nonempty,
consists of supported words, and for every event of the joint answers its empirical frequency is
within `ε` (indeed `ε/2`) of the true probability under the product bit law. -/
theorem mixed_counting (O : MeanOracle R) (io : Order I) (ko : Order K) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) (hread : P.ReadBound ko q R)
    {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1) :
    0 < P.len io ko he ∧
    (∀ j, 0 < wordMass (bitLaw p) (P.mixedList O io ko hp q he j)) ∧
    ∀ event : (K → Bool) → Bool,
      |eventFrequency (P.mixedList O io ko hp q he) (event ∘ P.answer) -
        eventMass (bitLaw p) (event ∘ P.answer)| ≤ ε / 2 := by
  have : ∀ i, Nonempty (Sup p i) := fun i => ⟨(letters hp i).head⟩
  let b := P.width ko
  let us := panelRoster ko b he
  let ρ := P.rho ko ε
  let D := P.mixedSel O io ko hp q he
  let μ := fun i a => (supWeight p i a : ℝ)
  have hρ := P.rho_pos ko he
  have hm : 0 < P.len io ko he := count_pos (roster_pos us) hρ
  refine ⟨hm, fun j => ?_, fun event => ?_⟩
  · unfold mixedList wordMass emb
    exact prod_pos fun i _ => (D j i).2
  -- accuracy of the selected list on every test
  have hshape (u : Tests b ε) : Shape (P.exempt ko q) R (max d q - 1 + 1) (max d q - 1 + 1)
      (P.tests ko ε u) :=
    (P.tests_shape ko q ε hread u).mono (by omega) (by omega)
  have good (u : Tests b ε) := mSel_error O io (maskOrder _) (P.exempt ko q) hp (max d q - 1) ρ hρ
    (P.rho_le ko hr) us (P.tests ko ε) hshape u
  -- the panel
  have hεR : (0 : ℝ) < ε := by exact_mod_cast he
  obtain ⟨a, ha, hpanel⟩ := omixed_panel (b := b) P.score (P.mask ko) (P.coef ko) ko.perm hεR
    (fun x i => P.S_lt ko x i) event
  -- transfer
  let t := fun y : Word (Sup p) =>
    if event (answers (mixedScore P.score (P.mask ko) (P.coef ko) (emb y))) then (1 : ℂ) else 0
  let F := fun (u : Tests b ε) (y : Word (Sup p)) => (P.tests ko ε u).value (emb y)
  have hn (y : Word (Sup p)) : 0 ≤ outputLaw D y := by
    refine sum_nonneg fun j _ => ?_
    split <;> simp [uniform]
  have err := expansion_transfer (w := law μ) (w' := outputLaw D) (a := a) (F := F) (t := t)
    (A := Fintype.card (Box b)) (δ := (ε : ℝ) / 8) (ρ := ρ)
    (fun y => prod_nonneg fun i _ => supWeight_nonneg i _) (law_mass (supWeight_total hp)) hn
    (outputLaw_mass D hm) (by exact_mod_cast hρ.le) ha (fun y => hpanel (emb y))
    (fun u => by rw [outputLaw_mix]; exact good u)
  have hP : (Fintype.card (Box b) : ℝ) * ρ = ε / 4 := by
    have : 0 < (Fintype.card (Box b) : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [ρ, rho, b]
    push_cast
    field_simp
  rw [hP, outputLaw_mix] at err
  -- identify both sides
  have hans (x : Bits I) : answers (mixedScore P.score (P.mask ko) (P.coef ko) x) = P.answer x :=
    P.answers_eq ko x
  have e1 : ((eventFrequency (P.mixedList O io ko hp q he) (event ∘ P.answer) : ℝ) : ℂ) =
      mix (uniform _) (fun j => t (D j)) := by
    rw [eventFrequency_cast]
    simp only [t, hans, Function.comp, mixedList, D]
    congr 1
  have e2 : ((eventMass (bitLaw p) (event ∘ P.answer) : ℝ) : ℂ) = mix (law μ) t := by
    simp only [t, hans, μ]
    rw [law_emb hp (fun x => if event (P.answer x) then (1 : ℂ) else 0)]
    simp only [eventMass, Rat.cast_sum, Complex.ofReal_sum, Function.comp]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [← e1, ← e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at err
  have : |((eventFrequency (P.mixedList O io ko hp q he) (event ∘ P.answer) -
      eventMass (bitLaw p) (event ∘ P.answer) : ℚ) : ℝ)| ≤ ((ε / 2 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- Theorem 6 under the mean hypothesis as stated in the paper (for every `R ≥ 1` a mean
algorithm), at the given read bound `R ≥ 1`. -/
theorem mixed_counting_of_hypothesis (H : MeanHypothesis) (hR : 1 ≤ R) (io : Order I)
    (ko : Order K) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)
    (hread : P.ReadBound ko q R) {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1) :
    0 < P.len io ko he ∧
    (∀ j, 0 < wordMass (bitLaw p) (P.mixedList (H R hR) io ko hp q he j)) ∧
    ∀ event : (K → Bool) → Bool,
      |eventFrequency (P.mixedList (H R hR) io ko hp q he) (event ∘ P.answer) -
        eventMass (bitLaw p) (event ∘ P.answer)| ≤ ε :=
  let h := P.mixed_counting (H R hR) io ko hp q hread he hr
  ⟨h.1, h.2.1, fun event => (h.2.2 event).trans (by linarith)⟩

end MixedInput
end
end ThresholdCounting.Mixed
