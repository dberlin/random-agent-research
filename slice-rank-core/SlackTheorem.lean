module

public import SlackAll
public import SlackGrid
public import SlackIndex
public import SlackEndSharp

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack

variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {X : I → Type} [∀ i, Fintype (X i)]

theorem grid_probe {n q e : ℕ} (hn : 3 ≤ n) (hq : 0 < q) :
    GridProbe n q e (2 * slotFactor n * Widths.cost q n e) :=
  grid_of_meters hn (m := n-2) (by omega) hq (all_meters hn (by omega) hq)

omit [Nonempty I] in
theorem finite_probe [∀ i, Nonempty (X i)] (hn : 3 ≤ Fintype.card I - 1)
    (i j : ℕ) (hji : j ≤ i) (s : I) :
    FiniteProbe X s (16^i) (16^j-1)
      (2 * slotFactor (Fintype.card I - 1) * Widths.cost (16^i) (Fintype.card I - 1) (16^j-1)) :=
  finiteProbe_of_gridProbe rfl ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hji))
    (grid_probe hn (by positivity))

def slackConstant (n : ℕ) := 2 * slotFactor n * Widths.constant n

/-- Theorem 24. One diagram for all thresholds and slacks, over the
original field and every extension. The exponent is cleared by squaring. -/
theorem near_minimum (T : J → (∀ i, X i) → F) (hn : 3 ≤ Fintype.card I - 1) :
    ∃ D : ℕ → ℕ → Box F X,
      (∀ q e, Preserves T q e (D q e) ∧ ∀ i,
        ((D q e).letters i).card ^ 2 ≤ budget (Fintype.card I - 1) (Fintype.card J)
          (slackConstant (Fintype.card I - 1)) q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E), Compatible ((D q e).toField g) ((D r f).toField g) :=
  nested_of_finiteProbe T hn (fun [_] => finite_probe hn)

/-- Theorem 25. The same scale bounds the nested four-axis construction
and is necessary for individual tests and for a common factor space. -/
theorem order_four_sharp (T : J → (∀ i, X i) → F) (h4 : Fintype.card I = 4) :
    (∃ D : ℕ → ℕ → Box F X,
      (∀ q e, Preserves T q e (D q e) ∧ ∀ i, ((D q e).letters i).card ≤
        4^8 * slackConstant 3 * fourScale (Fintype.card J) q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E), Compatible ((D q e).toField g) ((D r f).toField g)) ∧
    ∀ q e, 100 ≤ q → FourLower F J q e := by
  apply order_four_sharp_of_finiteProbe T (C := 2 * slotFactor 3) h4
  intro _ i j hji s
  have eq : 2 * slotFactor 3 = 2 * slotFactor (Fintype.card I - 1) := by rw [h4]
  rw [eq]
  exact finite_probe (by omega) i j hji s

#check grid_probe
#print axioms grid_probe
#check finite_probe
#print axioms finite_probe
#check near_minimum
#print axioms near_minimum
#check order_four_sharp
#print axioms order_four_sharp
end SliceCore.Block.Rectangular.Slack
