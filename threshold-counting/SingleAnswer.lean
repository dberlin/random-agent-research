module

public import EmpiricalAnswer
public import MonoTheorem1

/-! A single comparison returns a rational, not a promise about what one
could compute from the returned list. Read the stored Boolean column once. -/
@[expose] public section
namespace ThresholdCounting.EmpiricalAnswer
open Counted Finset ProductPanel

set_option exponentiation.threshold 798 in
private lemma length_bound {m L E P : ℕ} (hL : 2 ≤ L) (hE : 1 ≤ E)
    (hp : P ≤ 2 * L + 2) (hm : m ≤ (L + E + P) ^ 266) : m ≤ (L + E) ^ 798 := by
  have h3 : 3 ≤ L + E := by omega
  have h9 : 9 * (L + E) ≤ (L + E)^3 := by
    calc 9 * (L + E) = 3 * 3 * (L + E) := by ring
      _ ≤ (L + E) * (L + E) * (L + E) := by gcongr
      _ = _ := by ring
  exact hm.trans ((Nat.pow_le_pow_left (show L + E + P ≤ (L + E)^3 by omega) 266).trans_eq
    (by rw [← pow_mul]))

set_option exponentiation.threshold 5000 in
private lemma final_cost {X m t d : ℕ} (hX : 2 ≤ X) (hm : m ≤ X^798)
    (ht : t ≤ X^(55860 * 2^d)) : t + runB m (m + 1) ≤ X^(55861 * 2^d) := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 798 0 := ⟨by simpa only [pow_zero, mul_one] using hm⟩
  have h : runB m (m + 1) ≤ X^5000 := by
    unfold runB fractionB scanB sumB
    exact Pw.bound1 X _ hX (by decide)
  have hq : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have h' := h.trans (Nat.pow_le_pow_right (show 0 < X by omega)
    (show 5000 ≤ 55860 * 2^d by omega))
  calc t + runB m (m + 1) ≤ 2 * X^(55860 * 2^d) := by omega
    _ ≤ X^(55860 * 2^d) * X := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hX
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Unique K] [∀ i, Fintype (J i)]

theorem table_answer [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) (he : 0 < ε) (hr : ε ≤ 1) :
    let r := single (ctables w letters io ko js he f a)
    let test := fun x => decide (a default ≤ ∑ j, (f default j).value x)
    r.val ∈ Set.Icc (0 : ℚ) 1 ∧ |r.val - eventMass w test| ≤ ε ∧
      r.cost ≤ (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊) ^ (55861 * 2^d) := by
  intro r test
  let L := tableInputSize w letters io ko js f a ε
  have hL := tis_two w letters io ko js f a ε
  have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hp : PanelCost.size (widths f a) ≤ 2 * L + 2 := by
    unfold PanelCost.size
    rw [Fintype.prod_unique]
    exact Nat.add_le_add_right ((width_le_tableV f a default).trans
      ((tableV_le f a default).trans (tis_bits w letters io ko js f a ε))) _
  have hm := length_bound hL hE hp (outCount_le w letters io ko js he f a)
  have hv := (tables_bit_cost w letters io ko js he f a).1
  have hevent := ((tables_spec w letters io ko js he hr f a hw total).2.2.1
    (fun b => b default)).2
  have hpos : 0 < outCount io ko he f a :=
    count_pos (roster_pos (panelRoster ko (widths f a) he)) (precision_pos _ he)
  obtain ⟨-,hi,ha,hc⟩ := single_spec hpos (tables w letters io ko js he f a).1 test
    (ctables w letters io ko js he f a) (fun j => hv.2 j default)
    (p := eventMass w test) (ε := ε) (hevent.trans (by linarith))
  exact ⟨hi,ha,hc.trans (final_cost (by omega) hm
    (single_comparison_bit_cost w letters io ko js he f a))⟩

set_option exponentiation.threshold 798 in
theorem mono_answer (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) (hr : ε ≤ 1) :
    let r := single (cmonoSolve c io ko js f hd a he)
    let test := fun x => decide (a default ≤ ∑ j, (f default j).value c x)
    r.val ∈ Set.Icc (0 : ℚ) 1 ∧ |r.val - eventMass fairLaw test| ≤ ε ∧
      r.cost ≤ (monoInputSize io ko js f a ε + ⌈1/ε⌉₊) ^ (55861 * 2^d) := by
  intro r test
  let L := monoInputSize io ko js f a ε
  have hL := mis_two io ko js f a ε
  have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  let G := monoG c io ko js f hd a ε
  have hp : PanelCost.size G.widths ≤ 2 * L + 2 := by
    unfold PanelCost.size
    rw [Fintype.prod_unique]
    exact Nat.add_le_add_right (((mono_widths_le c f hd a default).trans
      ((monoV_le f a default).trans (mis_bits io ko js f a ε))).trans
      (show L ≤ 2 * L by omega)) _
  have hcount := G.mcount_le io ko js he L hL (mis_io io ko js f a ε) (mis_ko io ko js f a ε)
    (mis_len io ko js f a ε) (mis_eps io ko js f a ε)
    ((mis_bits io ko js f a ε).trans (Nat.le_self_pow (by decide) _))
    (mono_widths_sum_le c f hd a) (monoCq_le _ hL)
  have hm := length_bound hL hE hp hcount
  obtain ⟨hv,-,hevent,hcost⟩ := monomial_bit_cost c io ko js f hd a he hr
  have hpos : 0 < G.mcount io ko he :=
    count_pos (roster_pos (panelRoster ko G.widths he)) (precision_pos _ he)
  obtain ⟨-,hi,ha,hc⟩ := single_spec hpos (monoSolve c io ko js f hd a he).1 test
    (cmonoSolve c io ko js f hd a he) (fun j => hv.2 j default) hevent
  exact ⟨hi,ha,hc.trans (final_cost (by omega) hm hcost)⟩

#print axioms table_answer
#print axioms mono_answer
end ThresholdCounting.EmpiricalAnswer
