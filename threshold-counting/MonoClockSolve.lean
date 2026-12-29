module

public import MonoClockCore
public import ClockTheorem1
import ClockPasses
import FractionArithmetic

@[expose] public section

/-!
# The clocked solver for succinct summands, and its closed cost

`CFrac.ctables` is the instrumented twin of `ProductPanel.solve` for summands presented by a
`CFrac`: it runs the setup, the scalar parameters, the panel roster, the supported compression
and finally all original comparisons on every output word.  `CFrac.ctables_val` identifies its
value with `ProductPanel.solve`, and `CFrac.cost_le` bounds its charge by

  `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`,

for any `L` dominating the data of the run (coordinates, letters, weights, comparisons,
summands per comparison, accuracy), with `V ≤ L²` and the per-summand charge `cq ≤ L¹²`.
-/

namespace ThresholdCounting
open Counted Finset ProductPanel

/-- All polynomial bounds used in the final theorem, in one place; the twin of
`ClockTheorem1.final_poly` with the per-summand charge `cq` abstract. -/
lemma mono_poly (X n L kk len S V E B sε cB p h rc K' Q' lj Dr cq : ℕ) (hX : 2 ≤ X)
    (hn : n ≤ X) (hL : L ≤ X) (hkk : kk ≤ X) (hlen : len ≤ X) (hlj : lj ≤ X)
    (hS : S ≤ X^2) (hV : V ≤ X^2) (hE : E ≤ X) (hB : B ≤ X) (hsε : sε ≤ X)
    (hcq : cq ≤ X^12)
    (hcB : cB ≤ B^2) (hp : p ≤ 8*B^2*(len+1)*E+1) (hh : h ≤ Dr) (hrc : rc ≤ 4*B^2*E)
    (hK : K' ≤ 4*(S+1)*(8*B^8*E)) (hQ : Q' ≤ 32*(8*B^8*E)^2)
    (hDr : Dr ≤ B^2 * ((4*(S+1)*(8*B^8*E)) *
      (32*((4*(S+1)*(8*B^8*E))+1)^2 * (32*(8*B^8*E)^2)))) :
    32 * (n+1)^2 * (h+1) * rc ≤ X^133 ∧
    phaseEvalB kk S (CFrac.mevB kk V cq) (S+1) p + n * repB n L L ≤ X^133 ∧
    pinB n + (phaseR S (S+1) p + 3)^2 ≤ X^133 ∧
    sε + (4 + cB) ≤ X^133 ∧
    kk * (CFrac.mcompB V cq lj + 1) ≤ X^60 ∧
    paramsB kk len (sε + B^2 + len + S + 3) ≤ X^60 ∧
    rosterB2 kk S B Dr K' Q' (sε + B^2 + S + kk + 1)
      (S + 32 * (K'+1)^2 + Q' + K' + 1) ≤ X^256 ∧
    kk * (CFrac.mcmpB V cq lj + 1) ≤ X^30 := by
  have prec := PhaseArithmetic.precision hX hlen hB hE hp
  obtain ⟨u₁,u₄,u₆,u₇⟩ := RosterArithmetic.common hX hn hkk hlen hS hE hB hsε hcB hh hrc hK hQ hDr
  obtain ⟨u₂,u₃,u₅,u₈⟩ := ExecutionArithmetic.fractions hX hn hL hkk hlj hS hV hcq prec
  exact ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈⟩

lemma mono_arith (X d : ℕ) (hX : 2 ≤ X) :
    X^60 + (X^60 + (X^256 + (3 * X^1000 + (X^133)^(KK*(2^(d+1)-1)) + (X^133)^2*(X^133+1) +
      (X^133)^2 * X^32))) ≤ X^(18620 * 2^d) :=
  ClockTotals.total X d hX (j := 32) le_rfl

namespace ProductPanel
namespace CFrac

variable {I K : Type} {A : I → Type} {J : K → Type} {d V cq : ℕ} {a : K → ℚ} {ε : ℚ}
variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (A i)]
variable (G : CFrac A d J a V cq)

section run
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)

/-- Number of output words. -/
abbrev mcount : ℕ :=
  count io.items.length (panelRoster ko G.widths he).items.length (precision G.widths ε)

/-- The compiled, instrumented panel tests. -/
abbrev ctests (u : Tests G.widths ε) : CTest A :=
  ccompile ko (termOrder ko js) ε (clearFractions (withThreshold G.frac a)) (G.cval ko.items.length) u

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- The widths passed to the parameter computation are the computed widths. -/
lemma csetup_widths :
    (G.csetup ko js).val.map Prod.snd = ko.items.map G.widths := by
  rw [G.csetup_val, List.map_map]; rfl

/-- **The instrumented twin of `ProductPanel.solve`** for succinct summands. -/
def ctables : SizedRun (G.mcount io ko he) ((Fin (G.mcount io ko he) → Word A) ×
    (Fin (G.mcount io ko he) → K → Bool)) :=
  let compiled := G.scopedTerms ko js
  let st := G.csetup ko js
  let params := cparams ko js ε (st.val.map Prod.snd)
  let data := scales ko st.val
  let rows := croster ko (fun i => (data i).2) he
  let panel := measuredPanel w letters io ko (termOrder ko js) G.widths he
    (clearFractions (withThreshold G.frac a)) (G.cvalFrom (fun i => (data i).1) ko.items.length)
    compiled.val (G.scopedTerms_val ko js)
    (fun i => (data i).2) (by unfold data st; rw [G.csetup_val, scales_map])
    params.val rows.val (croster_val ko _ he)
    (by unfold params st; rw [G.csetup_widths, cparams_val])
  let run : Counted ((Fin (G.mcount io ko he) → Word A) ×
      (Fin (G.mcount io ko he) → K → Bool)) := do
    tick (st.cost + compiled.cost)
    tick params.cost
    tick rows.cost
    let D ← panel.toCounted
    let bits ← panel.answers ko D (G.ccompare js)
    pure (D, bits)
  ⟨run, panel.size, panel.size_eq⟩

omit [(i : I) → Fintype (A i)] in
theorem ctables_val :
    (G.ctables w letters io ko js he).val.1 =
      (solve w letters io ko js he G.frac a).1 ∧
    ∀ j i, (G.ctables w letters io ko js he).val.2 j i =
      comparisons LocalFraction.value G.frac a
        ((solve w letters io ko js he G.frac a).1 j) i := by
  have h : (G.ctables w letters io ko js he).val.1 =
      (solve w letters io ko js he G.frac a).1 := by
    simp only [ctables, bind_val, pure_val, measuredPanel_eq, csupported_val, G.csetup_val, scales_map]
    have e : (fun u => erase (G.ctests ko js u)) =
        compile ko (termOrder ko js) ε (clearFractions (withThreshold G.frac a)) :=
      funext fun u => ccompile_erase ko (termOrder ko js) ε _ _ (G.cval_val ko.items.length) u
    rw [e]
    rfl
  refine ⟨h, fun j i => ?_⟩
  rw [← h]
  simp only [ctables, bind_val, pure_val, SizedRun.answers_val, G.ccompare_val]

omit [(i : I) → Fintype (A i)] in
/-- The cost of `ctables`, split into its parts. -/
lemma ctables_cost :
    (G.ctables w letters io ko js he).cost =
      ((G.csetup ko js).cost + (G.scopedTerms ko js).cost) +
      ((cparams ko js ε (ko.items.map G.widths)).cost +
      ((croster ko G.widths he).cost +
      ((csupported w letters io d (precision G.widths ε) (precision_pos G.widths he)
        (panelRoster ko G.widths he) (G.ctests ko js)).cost +
      (SizedRun.storeReads (G.mcount io ko he) + ((List.finRange (G.mcount io ko he)).map fun j =>
        2 + (ko.items.map fun i => (G.ccompare js
          ((csupported w letters io d (precision G.widths ε) (precision_pos G.widths he)
            (panelRoster ko G.widths he) (G.ctests ko js)).val j) i).cost
            + 2).sum).sum)))) := by
  simp only [ctables, bind_cost, tick_cost, pure_cost, Nat.add_zero, SizedRun.answers_cost,
    measuredPanel_eq]
  have roster : (croster ko (fun i => (scales ko (G.csetup ko js).val i).2) he).cost =
      (croster ko G.widths he).cost := by
    apply congrArg (fun z : K → ℕ => (croster ko z he).cost)
    rw [G.csetup_val, scales_map]
  rw [G.csetup_widths, roster, G.csetup_val, scales_map]

end run
/-! ### The closed cost -/

section cost
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)

omit [∀ i, Fintype (A i)] in
/-- **The bit cost of the clocked solver**: for any `L` dominating the data of the run, the
charge is at most `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`, where `B = ∏ (b i)` is the product of the
width bounds of the integer scores. -/
theorem cost_le (L : ℕ) (hL2 : 2 ≤ L) (hcard : Fintype.card I ≤ L)
    (hko : ko.items.length ≤ L) (hlet : ∀ i, (letters i).items.length ≤ L)
    (hwt : ∀ i x, scalarBits (w i x) ≤ L) (hjs : ∀ i, (js i).items.length ≤ L)
    (hlen : (termOrder ko js).items.length ≤ L) (heps : scalarBits ε ≤ L)
    (hV : V ≤ L^2) (hSV : (∑ i, G.widths i) ≤ V) (hcq : cq ≤ L^12) :
    (G.ctables w letters io ko js he).cost ≤
      (L + ⌈1/ε⌉₊ + PanelCost.size G.widths) ^ (18620 * 2^d) := by
  rw [one_div]
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size G.widths with hXdef
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hLsq : L^2 ≤ X^2 := Nat.pow_le_pow_left hLX 2
  have hVX : V ≤ X^2 := hV.trans hLsq
  have hSX : (∑ i, G.widths i) ≤ X^2 := hSV.trans hVX
  have hcqX : cq ≤ X^12 := hcq.trans (Nat.pow_le_pow_left hLX 12)
  have hcB : Fintype.card (Box G.widths) ≤ (PanelCost.size G.widths)^2 :=
    (panel_parameters G.widths).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision G.widths ε⌉₊ ≤ 4 * (PanelCost.size G.widths)^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box G.widths))
      (termOrder ko js).items.length) ≤
      8 * (PanelCost.size G.widths)^2 * ((termOrder ko js).items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box G.widths) * ((termOrder ko js).items.length + 1) ≤
        (PanelCost.size G.widths)^2 * ((termOrder ko js).items.length + 1) :=
      Nat.mul_le_mul_right _ hcB
    have h := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box G.widths))
        (termOrder ko js).items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box G.widths) *
          ((termOrder ko js).items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact h.trans_eq (by ring)
  obtain ⟨p1, p2, p3, p4, p5, p5', p6, p7⟩ := mono_poly X (Fintype.card I) L ko.items.length
    (termOrder ko js).items.length (∑ i, G.widths i) V ⌈ε⁻¹⌉₊ (PanelCost.size G.widths)
    (scalarBits ε) (Fintype.card (Box G.widths))
    (phasePrecision (localAccuracy ε (Fintype.card (Box G.widths))
      (termOrder ko js).items.length))
    (panelRoster ko G.widths he).items.length ⌈1 / precision G.widths ε⌉₊
    (rosterPrimes G.widths ε) (rosterShifts G.widths ε) L
    (PanelCost.draws (∑ i, G.widths i) (PanelCost.size G.widths) ⌈ε⁻¹⌉₊) cq hX
    (hcard.trans hLX) hLX (hko.trans hLX) (hlen.trans hLX) hLX hSX hVX (by omega) (by omega)
    (heps.trans hLX) hcqX hcB hp (PanelCost.enumeration ko G.widths he).2 hrc
    (rosterPrimes_le G.widths he) (rosterShifts_le G.widths he) le_rfl
  have hW : ∀ i x, Fits (w i x) L := fun i x => Fits.ofBits (hwt i x)
  have hXL : L ≤ X^133 := hLX.trans (Nat.le_self_pow (by decide) X)
  have hRle : phaseR (∑ i, G.widths i) ((∑ i, G.widths i) + 1)
      (phasePrecision (localAccuracy ε (Fintype.card (Box G.widths))
        (termOrder ko js).items.length)) ≤ X^133 :=
    (le_sq_add3 _).trans ((Nat.le_add_left _ _).trans p3)
  have hρ : Fits (precision G.widths ε)
      (scalarBits ε + (4 + Fintype.card (Box G.widths))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have hT : 32 * (Fintype.card I + 1)^2 * ((panelRoster ko G.widths he).items.length + 1) *
      ⌈1 / precision G.widths ε⌉₊ ≤ X^133 := p1
  have csup := csupported_cost w letters io hW hlet d (X^133) (precision G.widths ε)
    (precision_pos G.widths he) (panelRoster ko G.widths he) (G.ctests ko js)
    (termOrder ko js).items.length _ _
    (fun u => ccompile_bdd ko (termOrder ko js) ε (clearFractions (withThreshold G.frac a))
      (G.cval ko.items.length) (fun r x => G.cval_cost ko.items.length r x)
      (fun r x => G.cval_abs ko.items.length r x) u)
    hρ hT hXL ((hlen.trans hLX).trans (Nat.le_self_pow (by decide) X)) p2 hRle hXL p4 p3
  have hcount : G.mcount io ko he ≤ (X^133)^2 :=
    count_le_T (precision_pos G.widths he) io.length.le hT
  have heval : ((List.finRange (G.mcount io ko he)).map fun j =>
      2 + (ko.items.map fun i => (G.ccompare js
        ((csupported w letters io d (precision G.widths ε) (precision_pos G.widths he)
          (panelRoster ko G.widths he) (G.ctests ko js)).val j) i).cost + 2).sum).sum ≤
      (X^133)^2 * X^32 := by
    refine (List.sum_map_le_mul _ _ (c := 2 + ko.items.length * (mcmpB V cq L + 2)) fun j _ =>
      Nat.add_le_add le_rfl (List.sum_map_le_mul _ _ fun i _ => Nat.add_le_add_right
        (G.ccompare_cost js hjs _ i) 2)).trans ?_
    rw [List.length_finRange]
    exact Nat.mul_le_mul hcount (store_row_le hX (by decide) p7)
  have hsetup : (G.csetup ko js).cost ≤ X^60 :=
    (G.csetup_cost ko js hjs).trans p5
  set B := PanelCost.size G.widths with hBdef
  set S := ∑ i, G.widths i with hSdef
  have hwS : ∀ i, G.widths i ≤ S := fun i =>
    single_le_sum (f := G.widths) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hcB2 : Fintype.card (Box G.widths) ≤ 2 ^ (B^2) := hcB.trans (le_two_pow_self _)
  have two_mul_le : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 1) := fun m => by
    have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega
  have hparams := (cparams_cost ko js ε G.widths
    (G := scalarBits ε + B^2 + (termOrder ko js).items.length + S + 3)
    (fun i => (two_mul_le (G.widths i + 1)).trans (pow_le_pow_of (by have := hwS i; omega)))
    (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega)) (by omega)
    (by omega)).trans p5'
  have hroster := (croster_cost ko G.widths he
    (G := scalarBits ε + B^2 + S + ko.items.length + 1)
    (by omega) (by omega) (hcB2.trans (pow_le_pow_of (by omega)))
    (Fits.ofBits (by omega))).trans p6
  have hscope := (G.scopedTerms_cost ko js).trans (scope_pass_poly hX (hlen.trans hLX) hcqX)
  have hload := SizedRun.storeReads_poly hX hcount
  have hstore := SizedRun.storeReads_poly (m := (X^133)^2) hX le_rfl
  have hfin := mono_arith X d hX
  rw [G.ctables_cost]
  exact ClockTotals.passes hsetup hscope hparams hroster csup hstore hload heval hfin

omit [(i : I) → DecidableEq (A i)] [(i : I) → Fintype (A i)] in
/-- The number of output words is at most `(L + ⌈1/ε⌉ + B)^266`. -/
theorem mcount_le (L : ℕ) (hL2 : 2 ≤ L) (hcard : Fintype.card I ≤ L)
    (hko : ko.items.length ≤ L)
    (hlen : (termOrder ko js).items.length ≤ L)
    (heps : scalarBits ε ≤ L) (hV : V ≤ L^2) (hSV : (∑ i, G.widths i) ≤ V)
    (hcq : cq ≤ L^12) :
    G.mcount io ko he ≤ (L + ⌈1/ε⌉₊ + PanelCost.size G.widths) ^ 266 := by
  rw [one_div]
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size G.widths with hXdef
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hLsq : L^2 ≤ X^2 := Nat.pow_le_pow_left hLX 2
  have hVX : V ≤ X^2 := hV.trans hLsq
  have hSX : (∑ i, G.widths i) ≤ X^2 := hSV.trans hVX
  have hcqX : cq ≤ X^12 := hcq.trans (Nat.pow_le_pow_left hLX 12)
  have hcB : Fintype.card (Box G.widths) ≤ (PanelCost.size G.widths)^2 :=
    (panel_parameters G.widths).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision G.widths ε⌉₊ ≤ 4 * (PanelCost.size G.widths)^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box G.widths))
      (termOrder ko js).items.length) ≤
      8 * (PanelCost.size G.widths)^2 * ((termOrder ko js).items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box G.widths) * ((termOrder ko js).items.length + 1) ≤
        (PanelCost.size G.widths)^2 * ((termOrder ko js).items.length + 1) :=
      Nat.mul_le_mul_right _ hcB
    have h := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box G.widths))
        (termOrder ko js).items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box G.widths) *
          ((termOrder ko js).items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact h.trans_eq (by ring)
  obtain ⟨p1, -, -, -, -, -, -, -⟩ := mono_poly X (Fintype.card I) L ko.items.length
    (termOrder ko js).items.length (∑ i, G.widths i) V ⌈ε⁻¹⌉₊ (PanelCost.size G.widths)
    (scalarBits ε) (Fintype.card (Box G.widths))
    (phasePrecision (localAccuracy ε (Fintype.card (Box G.widths))
      (termOrder ko js).items.length))
    (panelRoster ko G.widths he).items.length ⌈1 / precision G.widths ε⌉₊
    (rosterPrimes G.widths ε) (rosterShifts G.widths ε) L
    (PanelCost.draws (∑ i, G.widths i) (PanelCost.size G.widths) ⌈ε⁻¹⌉₊) cq hX
    (hcard.trans hLX) hLX (hko.trans hLX) (hlen.trans hLX) hLX hSX hVX (by omega) (by omega)
    (heps.trans hLX) hcqX hcB hp (PanelCost.enumeration ko G.widths he).2 hrc
    (rosterPrimes_le G.widths he) (rosterShifts_le G.widths he) le_rfl
  exact (count_le_T (precision_pos G.widths he) io.length.le p1).trans_eq (by rw [← pow_mul])

end cost

end CFrac
end ProductPanel
end ThresholdCounting
