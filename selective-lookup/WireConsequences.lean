module

public import WireConsequencesScale
public import WireConsequencesCoins
public import Depth4
public import Depth5

/-!
# Theorem 1: input-size and agreement consequences, including randomization

The only model-specific input to `transfer` is the original correlation bound.
The three applications instantiate it with the actual circuits, counting bottom
pins of the original circuit rather than of a compiled or restricted circuit.
-/

@[expose] public section
namespace SelectiveLookup.Wire
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
universe u

structure Model where
  masked : Bool
  Input : ℕ → ℕ → Type
  fin : ∀ b B, Fintype (Input b B)
  ne : ∀ b B, Nonempty (Input b B)
  target : ∀ {b B}, Input b B → ℝ
  sign : ∀ {b B} (x : Input b B), |target x| = 1
  Family : ℕ → ℕ → ℕ → Type 1
  shape : ∀ {b B d}, Family b B d → Circuit b B d
  eval : ∀ {b B d}, Family b B d → Input b B → Bool
  literalPins : ∀ {b B d}, Family b B d → ℕ

attribute [instance] Model.fin Model.ne

/-- Only the first mode requires the symmetric-output proviso. -/
inductive Charge where
  | internal
  | total

namespace Model
variable (A : Model) {b B d : ℕ}

def corr (C : A.Family b B d) : ℝ :=
  |𝔼 x, tableSign (A.eval C x) * A.target x|

def cost (C : A.Family b B d) : Charge → ℕ
  | .internal => (A.shape C).wires
  | .total => A.literalPins C + ∑ l ∈ range (d - 1), (A.shape C).outWires l

def allowed (C : A.Family b B d) (q : ℕ) (η : ℝ) (mode : Charge) : Prop :=
  (A.shape C).WF ∧ (A.shape C).GroupOrderLe q ∧
    (mode = .internal → (A.shape C).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2)

/-- The correlation estimates with the exact scales and quantifiers of Theorem 1. -/
def Bound (five : Bool) : Prop :=
  ∀ ε η c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : A.Family b B (depth five), (A.shape C).WF → (A.shape C).GroupOrderLe q →
        (A.shape C).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        ((A.shape C).wires : ℝ) ≤ allowance five ζ b →
        A.corr C ≤ Real.exp (exponent five κ ε b)

/-- Either of the paper's two choices of scale for advantage. -/
def advantage (ε M N p : ℝ) : Prop :=
  1 / 2 + Real.exp (-(M ^ (1 - ε))) ≤ p ∨ 1 / 2 + Real.exp (-(N ^ (1 - ε))) ≤ p

/-- One constant works for the internal budget with the proviso and for total wires
without it. Each randomized bound applies to every probability law and a common
budget for *all* its fixings. The probability of success may be required on average
or at every input separately. -/
def Consequences (five : Bool) : Prop :=
  ∀ ε η c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < c₀ → 0 < C₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ δ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b → ∀ mode : Charge,
      let N : ℝ := inputBits A.masked b B
      let T := δ * price five N
      let e := Real.exp (-rate five ε N)
      (∀ C : A.Family b B (depth five), A.allowed C q η mode →
        (((A.cost C mode : ℝ) ≤ T → A.corr C ≤ e ∧
          |agreement A.target (A.eval C) - 1 / 2| ≤ e / 2) ∧
        (advantage ε (2 ^ b) N (agreement A.target (A.eval C)) → T < A.cost C mode))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (coin : Ω → A.Family b B (depth five)) (cap : ℝ),
        (∀ ω, A.allowed (coin ω) q η mode ∧ (A.cost (coin ω) mode : ℝ) ≤ cap) →
        (∀ x, MeasurableSet (success A.target (fun ω => A.eval (coin ω)) x)) →
        let win := fun x => μ.real (success A.target (fun ω => A.eval (coin ω)) x)
        (cap ≤ T → (𝔼 x, win x) ≤ 1 / 2 + e / 2) ∧
        (advantage ε (2 ^ b) N (𝔼 x, win x) → T < cap) ∧
        ((∀ x, advantage ε (2 ^ b) N (win x)) → T < cap))

private theorem resources (C : A.Family b B d) {q : ℕ} {η : ℝ} {mode : Charge}
    (ha : A.allowed C q η mode) (hc : (A.cost C mode : ℝ) ≤ 2 ^ b * b)
    (hl : Real.log (1 + 2 ^ b * (b : ℝ)) ≤ (1 - η) * 2 ^ b * Real.log 2) :
    (A.shape C).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 ∧
      (A.shape C).wires ≤ A.cost C mode := by
  cases mode with
  | internal => exact ⟨ha.2.2 rfl, le_rfl⟩
  | total =>
    have hout : ∑ l ∈ range (d - 1), (A.shape C).outWires l ≤ A.cost C .total :=
      Nat.le_add_left _ _
    have hf := (Thm7.outputFanIn_le (A.shape C) ha.1).trans hout
    have hf' : ((A.shape C).outputFanIn : ℝ) ≤ 2 ^ b * b := (Nat.cast_le.mpr hf).trans hc
    refine ⟨(Thm7.outputCost_le_log (A.shape C)).trans ((Real.log_le_log (by positivity)
      (add_le_add_right hf' 1)).trans hl), le_trans ?_ hout⟩
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      fun _ _ _ => Nat.zero_le _

end Model

private theorem advantage_le {ε M N p v : ℝ} (hm : M ^ (1 - ε) ≤ N ^ (1 - ε))
    (hn : N ^ (1 - ε) ≤ v) (ha : Model.advantage ε M N p) :
    1 / 2 + Real.exp (-v) ≤ p := by
  rcases ha with h | h
  · exact le_trans (by gcongr; exact hm.trans hn) h
  · exact le_trans (by gcongr) h

/-- Quantitative transfer for either depth. Applying the correlation theorem with
`ε/2` absorbs all fixed exponent constants even after changing the scale to N. -/
theorem transfer (A : Model) (five : Bool) (bound : A.Bound five) : A.Consequences.{u} five := by
  intro ε η c₀ C₀ hε he hη hη' hc hC q hq
  obtain ⟨ζ,hz,κ,hκ,n,h⟩ := bound (ε / 2) η c₀ C₀ (by positivity) (by linarith) hη hη' hc hC q hq
  obtain ⟨δ,hδ,m,hscale⟩ := scales five hε he hη' hC hz hκ
  refine ⟨δ,hδ,max n m,?_⟩
  intro b hb B hB hB' mode
  let N : ℝ := inputBits A.masked b B
  let T := δ * price five N
  let e := Real.exp (-rate five ε N)
  obtain ⟨hw,ht,hl,hm,hn,hex⟩ := hscale b (le_of_max_le_right hb) B hB' A.masked
  have hepos : 0 < e := Real.exp_pos _
  have small (C : A.Family b B (depth five)) (ha : A.allowed C q η mode)
      (hcost : (A.cost C mode : ℝ) ≤ T) :
      A.corr C ≤ e ∧ |agreement A.target (A.eval C) - 1 / 2| ≤ e / 2 := by
    obtain ⟨hout,hwire⟩ := A.resources C ha (hcost.trans ht) hl
    have hcorr : A.corr C ≤ e := (h b (le_of_max_le_left hb) B hB hB' C ha.1 ha.2.1 hout
      ((Nat.cast_le.mpr hwire).trans (hcost.trans hw))).trans (Real.exp_le_exp.mpr hex)
    refine ⟨hcorr,?_⟩
    rw [Model.corr, correlation_eq _ A.sign] at hcorr
    linarith
  constructor
  · intro C ha
    refine ⟨small C ha, fun hwin => lt_of_not_ge fun hcost => ?_⟩
    have hs := (abs_le.mp (small C ha hcost).2).2
    have hv : 1 / 2 + e ≤ agreement A.target (A.eval C) := advantage_le hm hn hwin
    linarith
  · intro Ω _ μ _ coin cap common meas
    let win := fun x => μ.real (success A.target (fun ω => A.eval (coin ω)) x)
    have upper (hcap : cap ≤ T) : (𝔼 x, win x) ≤ 1 / 2 + e / 2 := by
      obtain ⟨ω,⟨ha,hcost⟩,havg⟩ := fix_coins μ A.target (fun ω => A.eval (coin ω)) meas _ common
      have hs := (abs_le.mp (small (coin ω) ha (hcost.trans hcap)).2).2
      exact havg.trans (by linarith)
    refine ⟨upper, fun havg => lt_of_not_ge fun hcap => ?_,
      fun hpoint => lt_of_not_ge fun hcap => ?_⟩
    · have hv : 1 / 2 + e ≤ 𝔼 x, win x := advantage_le hm hn havg
      linarith [upper hcap]
    · have hv : 1 / 2 + e ≤ 𝔼 x, win x :=
        le_expect univ_nonempty fun x _ => advantage_le hm hn (hpoint x)
      linarith [upper hcap]

def ordinary : Model where
  masked := false
  Input := LookupInput
  fin _ _ := inferInstance
  ne _ _ := inferInstance
  target x := ∏ i, tableSign (x.1 (x.2 i))
  sign x := by
    rw [abs_prod]
    exact prod_eq_one fun _ _ => by unfold tableSign; split <;> norm_num
  Family := Circuit
  shape C := C
  eval C := C.eval
  literalPins C := Thm7.literalPins C

/-- The size parameter counts the independent bits of the actual input law. -/
theorem lookup_card (b B : ℕ) : Fintype.card (LookupInput b B) = 2 ^ inputBits false b B := by
  simp only [LookupInput, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, inputBits, Bool.false_eq_true, ite_false, add_zero]
  rw [pow_add, ← pow_mul, Nat.mul_comm b B]

/-- The unmodified paper model, with exact all-wire accounting. -/
theorem ordinary_total {b B d : ℕ} (C : Circuit b B d) :
    ordinary.cost (b := b) (B := B) (d := d) C .total = Thm7.totalWires C := rfl

theorem depth4 : ordinary.Consequences.{u} false := transfer ordinary false theorem1_depth4

theorem depth5 : ordinary.Consequences.{u} true := transfer ordinary true theorem1_depth5

end
end SelectiveLookup.Wire

#check SelectiveLookup.Wire.lookup_card
#print axioms SelectiveLookup.Wire.ordinary_total
#print axioms SelectiveLookup.Wire.lookup_card
#check SelectiveLookup.Wire.transfer
#check SelectiveLookup.Wire.depth4
#check SelectiveLookup.Wire.depth5
#print axioms SelectiveLookup.Wire.transfer
#print axioms SelectiveLookup.Wire.depth4
#print axioms SelectiveLookup.Wire.depth5
