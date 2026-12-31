module
public import MixedCertifiedRoot
import RosterArithmetic

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ}
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (D U : K → ℕ) (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
  (q : ℕ) {ε : ℚ} (he : 0 < ε)

def sizeAt (p : I → ℚ) (ε : ℚ) (q : ℕ) := P.mixedSize p ε q + Certified.certificateSize D U

def baseAt (p : I → ℚ) (ε : ℚ) (q : ℕ) := P.sizeAt D U p ε q + ⌈1/ε⌉₊ + PanelCost.size (bitsAt U)

/-- The panel is enumerated at the certified width, including when the
    actual integer operands are much longer than the score. -/
theorem panelAt :
    let X := P.baseAt D U p ε q
    let b := bitsAt U
    let ρ := precision b ε
    let r := panelRoster ko b he
    32*(io.items.length+1)^2*(r.items.length+1)*⌈1/ρ⌉₊ ≤ X^133 ∧
    scalarBits ε + (4 + Fintype.card (Box b)) ≤ X^133 ∧
    (testedPrecision ko js b he).cost ≤ X^60 ∧ (testedRoster ko b he).cost ≤ X^256 := by
  intro X b ρ r
  let L := P.sizeAt D U p ε q
  let B := PanelCost.size b
  let S := ∑ i, b i
  have size : P.normSize q ≤ L := by unfold L sizeAt mixedSize; omega
  have eps : scalarBits ε ≤ L := by unfold L sizeAt mixedSize; omega
  have cost : X = L + ⌈ε⁻¹⌉₊ + B := by unfold X baseAt; rw [one_div]
  have big : 2 ≤ X := by have := P.nL_two size; omega
  have sm : L ≤ X := by omega
  have len := (P.termOrder_le ko js).trans size
  have sum : S ≤ B := sum_le_prod_two _ _
  have boxes : Fintype.card (Box b) ≤ B^2 := (panel_parameters b).2.1
  have rc : ⌈1/ρ⌉₊ ≤ 4*B^2*⌈ε⁻¹⌉₊ := by
    simpa [ρ,precision] using ceil_scaled_le (m:=4) boxes (Nat.le_ceil ε⁻¹) he
  have ss : S ≤ X^2 := (show S ≤ X by omega).trans (Nat.le_self_pow (by decide) X)
  obtain ⟨counted,width,params,roster⟩ := RosterArithmetic.common
    (D:=PanelCost.draws S B ⌈ε⁻¹⌉₊) (K:=rosterPrimes b ε) (Q:=rosterShifts b ε)
    big ((io.unique.length_le_card.trans (P.nL_card_I size)).trans sm)
    ((ko.unique.length_le_card.trans (P.nL_card_K size)).trans sm) (len.trans sm) ss
    (show ⌈ε⁻¹⌉₊ ≤ X by omega) (show B ≤ X by omega) (eps.trans sm) boxes
    (PanelCost.enumeration ko b he).2 rc (rosterPrimes_le b he) (rosterShifts_le b he) le_rfl
  have bb := boxes.trans (le_two_pow_self _)
  refine ⟨counted, width, ?_, ?_⟩
  · refine (cparams_cost ko js ε b (G := scalarBits ε+B^2+(termOrder ko js).items.length+S+3)
      ?_ (bb.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega)) (by omega) (by omega)).trans params
    intro i
    have small : b i ≤ S := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have two (m : ℕ) : 2*(m+1) ≤ 2^(m+1) := by
      have := Nat.lt_two_pow_self (n:=m); rw [pow_succ]; omega
    exact (two (b i+1)).trans (pow_le_pow_of (by omega))
  · exact (croster_cost ko b he (G := scalarBits ε+B^2+S+ko.items.length+1) (by omega) (by omega)
      (bb.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega))).trans roster

omit [∀ i, Fintype (J i)] in
private theorem scan_bound {X m : ℕ} (hx : 2 ≤ X) (hm : m ≤ X) : m*(m+1) ≤ X^256 := by
  have h : X+1 ≤ X^2 := by nlinarith
  refine (Nat.mul_le_mul hm ((Nat.add_le_add_right hm 1).trans h)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

/-- Compose polynomial estimates without reducing large concrete powers. -/
theorem liftPower {m x y a b c : ℕ} (counted : m ≤ x^b) (base : x ≤ y^a) (expo : a*b = c) :
    m ≤ y^c := by
  rw [← expo,pow_mul]
  exact counted.trans (Nat.pow_le_pow_left base b)

private theorem selection_price (hread : P.ReadAt ko D U q R) (hr : ε ≤ 1)
    {X L : ℕ} (h : P.PaidAt D U q L) (xL : L ≤ X)
    (weights : ∀ i, scalarBits (p i) ≤ L)
    (small : ∑ i, bitsAt U i ≤ X)
    (counted : 32 * (io.items.length+1)^2 * ((panelRoster ko (bitsAt U) he).items.length+1) *
      ⌈1/precision (bitsAt U) ε⌉₊ ≤ X^133)
    (width : scalarBits ε + (4 + Fintype.card (Box (bitsAt U))) ≤ X^133) :
    (cmSel io (termOrder ko js) (maskOrder (P.maskList ko).length) O
      (P.revalFrom ko ε D (P.constantAt D) (bitsAt U)) (P.exemptAt ko D U q) (lawSpec hp)
      (max d q-1) (precision (bitsAt U) ε) (precision_pos _ he) (panelRoster ko (bitsAt U) he)
      (fun u => troot (P.testsAt ko D U ε) u)).cost ≤
        (X^133)^((KM+KO*O.expo)*(2^(max d q-1+1)-1)) := by
  let b := bitsAt U
  let S := ∑ i, b i
  let mo := maskOrder (P.maskList ko).length
  have m : mo.items.length ≤ X := by
    rw [Order.length,Fintype.card_fin]
    exact (P.nL_masks ko h.raw).trans xL
  have terms := ((P.termOrder_le ko js).trans h.raw).trans xL
  have k := (ko.unique.length_le_card.trans (P.nL_card_K h.raw)).trans xL
  obtain ⟨_,eval,fit,angle,law,one⟩ := root_poly ((P.nL_two h.raw).trans xL) le_rfl xL k small
  rw [Order.length] at angle
  have bits : Fits (precision b ε) (scalarBits ε + (4 + Fintype.card (Box b))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have pow : X ≤ X^133 := Nat.le_self_pow (by decide) _
  exact cmSel_cost io (termOrder ko js) mo O (F0:=P.testsAt ko D U ε)
    (reval:=P.revalFrom ko ε D (P.constantAt D) b) (P.evalAt_val ko D U)
    (c0:=revalC ko.items.length S L) (e0:=freqS S+5*L)
    (fun r j y => (h.phase io ko r j y).1) (fun r j y => (h.phase io ko r j y).2)
    (P.exemptAt ko D U q) hp weights (max d q-1) (X^133) (precision b ε) (precision_pos b he)
    (panelRoster ko b he) (fun u => troot (P.testsAt ko D U ε) u) 1
    (1 + Fintype.card K*(freqS S+3*L+1)) (scalarBits ε + (4+Fintype.card (Box b)))
    (precisionAt_le U hr) bits (h.rotations ko)
    (fun u => ⟨_, Rep.root _ u, (P.shapeAt ko D U hread ε u).mono (by omega) (by omega)⟩)
    counted (terms.trans pow) (m.trans pow) eval fit law one angle width
/-- All oracle outputs, root rotations, calls and recursive costs are
    charged to this same run. The second bound prices its output length. -/
theorem batchAt_cost (hread : P.ReadAt ko D U q R) (hr : ε ≤ 1) :
    let X := P.baseAt D U p ε q
    (P.batchAt io ko js D U O hp q he).cost ≤ X^((133*(KM+KO*O.expo)+2)*2^(max d q)) ∧
    termsAt io ko U he ≤ X^266 := by
  intro X
  let L := P.sizeAt D U p ε q
  let b := bitsAt U
  let S := ∑ i, b i
  have h : P.PaidAt D U q L := P.paidAt D U (by unfold L sourceSize sizeAt mixedSize; omega)
  have xL : L ≤ X := by unfold X baseAt L; omega
  have big := (P.nL_two h.raw).trans xL
  have sum : S ≤ X := (sum_le_prod_two _ b).trans (Nat.le_add_left _ _)
  have n := (io.unique.length_le_card.trans (P.nL_card_I h.raw)).trans xL
  have k := (ko.unique.length_le_card.trans (P.nL_card_K h.raw)).trans xL
  let mo := maskOrder (P.maskList ko).length
  have m : mo.items.length ≤ X := by
    rw [Order.length,Fintype.card_fin]; exact (P.nL_masks ko h.raw).trans xL
  have weights (i : I) : scalarBits (p i) ≤ L := by
    have := single_le_sum (f:=fun j => scalarBits (p j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold L sizeAt mixedSize; omega
  have pre := (root_poly big n xL k sum).1
  obtain ⟨counted,width,params,roster⟩ := P.panelAt io ko js D U q he (p:=p)
  have node := node_base _ (precision_pos b he) counted
  have bits : Fits (precision b ε) (scalarBits ε + (4 + Fintype.card (Box b))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have setup := bound_param ((by decide : 2 ≤ 32).trans node.1) bits node.2.1 node.2.2.1 width
  have rotation := rotateBank_cost ko mo (P.mask ko) (P.coefAt ko D) (panelRoster ko b he)
    (le_refl S) (h.coefficients ko) big sum xL k m node.2.2.1
  have selected := selection_price P io ko js D U O hp q he hread hr h xL weights sum counted width
  have enough : 22 ≤ (KM+KO*O.expo)*(2^(max d q-1+1)-1) := by
    have h₁ := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_left 1 (max d q-1))
    exact (show 22 ≤ KM*1 by decide).trans (Nat.mul_le_mul (Nat.le_add_right _ _) (by omega))
  refine ⟨?_, ?_⟩
  · simp only [batchAt, feed_cost, follow, bind_cost, tick_cost, pure_cost, add_zero,
      prepareLaw_val, rotateBank_val, Order.toFinset_eq, flag_set]
    exact (root_final X _ big enough ((h.preparation io ko).trans pre) roster params rotation
      (scan_bound big m) (law_price io hp big n xL weights) ((Nat.le_add_right _ _).trans setup)
      selected).trans (Nat.pow_le_pow_right (by omega) (root_expo _ _))
  · exact liftPower node.2.2.2.2 (le_refl (X^133)) (by decide)

end ThresholdCounting.Mixed.MixedInput
