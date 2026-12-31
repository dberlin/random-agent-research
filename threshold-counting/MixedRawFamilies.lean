module
public import MixedRawReads

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted Finset MixedInput ProductPanel ParityScope

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I) (ko : ∀ f, Order (K f))
  (js : ∀ f k, Order (J f k)) (fo : Order F) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
  (q : ℕ) {ε : ℚ} (he : 0 < ε)

/-- `preparedBank` initializes once for each f in fo. The extra cost is
    local to this pass: pinned calls reuse the entire prepared entry. -/
def together : Counted (List (Bits I)) := do
  tick ((fo.items.map fun f => visits (P f) (ko f)).sum)
  cfamilies P O io ko js fo hp q he

omit [DecidableEq F] [∀ f, DecidableEq (K f)] in
lemma bank_cost {X : ℕ} (bound : ∀ f, (P f).normSize q ≤ X) :
    ((fo.items.map fun f => visits (P f) (ko f)).sum) ≤ Fintype.card F * X^8 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ fo.unique.length_le_card)
  exact List.sum_map_le_mul _ _ fun f _ => visits_le (P f) (ko f) q (bound f)

private lemma grouped {X H a b e t : ℕ} (big : 2 ≤ X) (pt : 1 ≤ t)
    (ha : a ≤ H * X^8) (hb : b ≤ (H+1)^60 * X^(e*t)) :
    a+b ≤ (H+1)^60 * X^((e+9)*t) := by
  have hc : H ≤ (H+1)^60 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have both : a+b ≤ (H+1)^60 * (X^8 + X^(e*t)) := by
    rw [mul_add]
    exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_right _ hc)) hb
  refine both.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ ≤ X^(e*t+8) + X^(e*t+8) := Nat.add_le_add
      (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ X^(e*t+8+1) := by rw [pow_succ,← mul_two]; exact Nat.mul_le_mul_left _ big
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Separate mixed families on the raw rational input. Traversing the
    bank costs only a first power of H beyond the individual payload. -/
theorem raw_families [Nonempty F] (read : ∀ f, (P f).ReadBound (ko f) q R) (hr : ε ≤ 1) :
    let z := together P O io ko js fo hp q he
    let m := Families.listLength (Families.patterns K) (Fintype.card F) ε
    let X := (univ.sup fun f => (P f).mixedSize p ε q) +
      (univ.sup fun f => PanelCost.size ((P f).width (ko f))) + ⌈1/ε⌉₊
    (∃ xs : Fin m → Bits I, z.val = (List.ofFn xs).reverse ∧
      (∀ j, 0 < wordMass (bitLaw p) (xs j)) ∧ ∀ f (event : (K f → Bool) → Bool),
        |eventFrequency xs (event ∘ (P f).answer) - eventMass (bitLaw p) (event ∘ (P f).answer)| ≤ ε) ∧
    z.cost ≤ (Fintype.card F + 1)^60 * X^((famExpo O + 9)*2^max d q) := by
  intro z m X
  refine ⟨⟨famList P O io ko hp q he,cfamilies_val P O io ko js fo hp q he,
    families_counting P O io ko hp q read he hr⟩,?_⟩
  have bound (f : F) : (P f).normSize q ≤ X := by
    have le := le_sup (f:=fun g => (P g).mixedSize p ε q) (mem_univ f)
    have direct : (P f).normSize q ≤ (P f).mixedSize p ε q := by unfold mixedSize; omega
    unfold X; omega
  obtain ⟨i⟩ := ‹Nonempty F›
  exact grouped ((P i).nL_two (bound i)) Nat.one_le_two_pow (bank_cost P ko fo q bound)
    (cfamilies_cost P O io ko js fo hp q read he hr)

end ThresholdCounting.Mixed.Raw
