module

public import CertifiedScore
public import GcostExecCore

@[expose] public section
namespace ThresholdCounting.Certified
open Counted Finset ProductPanel

variable {I K : Type} {A : I → Type} {J : K → Type} {d L c : ℕ} {ε : ℚ}

/-- The extra local slot is the negative threshold, also for an empty list. -/
def options (js : ∀ i, Order (J i)) (i : K) : Order (Option (J i)) where
  items := none :: (js i).items.map some
  unique := List.nodup_cons.mpr ⟨by simp, (js i).unique.map (Option.some_injective _)⟩
  all := by rintro (_ | j) <;> simp [(js i).all]

variable (G : Source A d (fun i => Option (J i)) L c) (D : K → ℕ)
  (hD : ∀ i, scalarBits (D i : ℚ) ≤ L)

def integer (hD : ∀ i, scalarBits (D i : ℚ) ≤ L) :
    CScore A d (fun i => Option (J i)) (L + L) (c + L + (4 * L + 5)^2 + 2 * (L + L + 1)) where
  score := cleared G.data D
  cscope i j := ⟨(G.data i j).num.scope, 2 * (L + L + 1)⟩
  scope_val _ _ := rfl
  scope_cost _ _ := Nat.le_add_left _ _
  widthPrice := L
  width_le := by omega
  cval := scaledRead G D
  val_val := scaledRead_val G D
  val_cost i j x := (scaledRead_bounds G D hD i j x).1
  val_abs i j x := (scaledRead_bounds G D hD i j x).2

private lemma cost_arith (hL : 2 ≤ L) (hc : c ≤ L ^ 8) :
    c + L + (4 * L + 5)^2 + 2 * (L + L + 1) ≤ (L ^ 2) ^ 12 := by
  have : Fact (2 ≤ L) := ⟨hL⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have : Pw L 1 c 8 0 := ⟨by simpa only [pow_zero, mul_one] using hc⟩
  rw [← pow_mul]
  exact Pw.bound1 L _ hL (by decide)

private lemma shrink (hL : 2 ≤ L) (p u n : ℕ) :
    (L^2 + p + u)^n ≤ (L + p + u)^(2*n) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  nlinarith

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (U : K → ℕ) (he : 0 < ε)

/-- `U` bounds the cleared sum, not the absolute partial sums. The certified
width `extraBits U + 2` can stay two even for arbitrarily large operands. -/
theorem run_spec (hD : ∀ i, scalarBits (D i : ℚ) ≤ L)
    (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ) (hf : G.data = withThreshold f a)
    (hd : Clears (withThreshold f a) D)
    (hu : ∀ x i, (scores (cleared (withThreshold f a) D) x i).natAbs ≤ U i)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1)
    (hL : 2 ≤ L) (hI : Fintype.card I ≤ L) (hK : ko.items.length ≤ L)
    (ha : ∀ i, (letters i).items.length ≤ L) (hwt : ∀ i x, scalarBits (w i x) ≤ L)
    (hj : ∀ i, (js i).items.length ≤ L) (ht : (termOrder ko js).items.length ≤ L)
    (hε : scalarBits ε ≤ L) (hb : ∀ i, extraBits (U i) ≤ L) (hc : c ≤ L ^ 8) :
    let b := fun i => extraBits (U i)
    let out := (integer G D hD).cexecute w letters io ko (termOrder ko js) (options js) b he
    let answer := comparisons LocalFraction.value f a
    0 < CScore.ecount io ko b he ∧
    (∀ j, 0 < wordMass w (out.val.1 j)) ∧
    (∀ j i, out.val.2 j i = answer (out.val.1 j) i) ∧
    (∀ event : (K → Bool) → Bool,
      eventFrequency out.val.1 (event ∘ answer) ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency out.val.1 (event ∘ answer) - eventMass w (event ∘ answer)| ≤ 3 * ε / 4) ∧
    out.cost ≤ (L + ⌈1/ε⌉₊ + PanelCost.size b) ^ (2 * (18620 * 2^d)) := by
  intro b out answer
  let F := integer G D hD
  have hscore : F.score = cleared (withThreshold f a) D := congrArg (fun g => cleared g D) hf
  have hr : ∀ x i, |scores F.score x i| < half (b i) := by
    rw [hscore]
    exact range_lt D _ U hu
  have heq (x : Word A) : answers (scores F.score x) = answer x := by
    rw [hscore]
    exact answers_eq D f a hd x
  have : ∀ i, Nonempty (A i) := fun i => ⟨(letters i).head⟩
  obtain ⟨hv,hans⟩ := F.cexecute_val w letters io ko (termOrder ko js) (options js) b he
  obtain ⟨hpos,hacc⟩ := execute_spec w letters io ko (termOrder ko js) b he F.score hw total hr
  refine ⟨count_pos (roster_pos (panelRoster ko b he)) (precision_pos b he), ?_, ?_, ?_, ?_⟩
  · unfold out
    rw [hv]
    exact hpos
  · intro j i
    exact (hans j i).trans (by rw [heq, ← hv])
  · unfold out
    rw [hv]
    simpa only [heq] using hacc
  · have hs : L ≤ L^2 := Nat.le_self_pow (by decide) _
    have hsum : ∑ i, b i ≤ L^2 := by
      refine (sum_le_sum (s := univ) fun i _ => hb i).trans ?_
      rw [sum_const,card_univ,smul_eq_mul,sq]
      rw [Order.length] at hK
      exact Nat.mul_le_mul_right _ hK
    refine (F.cexecute_cost_le w letters io ko (termOrder ko js) (options js) b he (L^2)
      (hL.trans hs) (hI.trans hs) (hK.trans hs) (fun i => (ha i).trans hs)
      (fun i x => (hwt i x).trans hs) ?_ (ht.trans hs) (hε.trans hs)
      (hsum.trans (Nat.le_self_pow (by decide) _)) ?_ (cost_arith hL hc)).trans (shrink hL _ _ _)
    · intro i
      simp only [options, List.length_cons, List.length_map]
      nlinarith [hj i]
    · exact (show L + L ≤ L^2 by nlinarith).trans (Nat.le_self_pow (by decide) _)

#print axioms run_spec
end ThresholdCounting.Certified
