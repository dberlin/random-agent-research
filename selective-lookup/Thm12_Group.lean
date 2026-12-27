module

public import Thm12_Main
public import Thm12_Cost

/-! # Theorem 12 with an order-two group test at the output

Only the rule of gate `(4, 0)` changes. Its input pins are retained, so the
wire counts do not change. Equality of gate values also preserves every
branch domain and every adaptive tree's predictions.
-/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Finset
open scoped Classical
noncomputable section
namespace Thm12

/-- Accept exactly the element `1` in the additive group of order two. -/
def groupParity (n : ℕ) : Rule n :=
  .group (ZMod 2) inferInstance inferInstance 0 (fun _ => 1) {1}

theorem groupParity_val {n : ℕ} (v : Fin n → Bool) :
    (groupParity n).val v = (Rule.symmetric fun k => decide (k % 2 = 1)).val v := by
  rw [Bool.eq_iff_iff]
  simp only [groupParity, Rule.val, decide_eq_true_eq, zero_add, Set.mem_singleton_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast]
  rfl

variable {b B : ℕ}

/-- Replace the symmetric XOR at the root, not the XORs in the two linear layers. -/
def groupRoot (C : Circuit b B 5) : Circuit b B 5 where
  width := C.width
  bottom := C.bottom
  upper j i := ⟨(C.upper j i).pins,
    if j = 4 ∧ i = 0 then groupParity _ else (C.upper j i).rule⟩

/-- The same depth-five shape with a group, rather than symmetric, output rule. -/
structure GroupShape (C : Circuit b B 5) : Prop where
  wf : C.WF
  literal : ∀ i < C.width 0, (C.bottom i).lits.length = 1
  xor : ∀ j, 1 ≤ j → j ≤ 2 → ∀ i < C.width j, Thm6.IsXor (C.upper j i)
  and : ∀ i < C.width 3, Thm6.IsAnd (C.upper 3 i) ∧ (C.upper 3 i).pins.length = 3
  out : (C.upper 4 0).rule = groupParity _
  noSkip : ∀ j, 1 ≤ j → j < 5 → ∀ i < C.width j, ∀ l i' neg,
    Pin.wire l i' neg ∈ (C.upper j i).pins → l + 1 = j
  order : C.GroupOrderLe 2
  cost : C.outputCost = 0

variable {C : Circuit b B 5}

theorem groupRoot_shape (hs : Shape C) : GroupShape (groupRoot C) where
  wf := ⟨hs.wf.two_le, hs.wf.output, hs.wf.wires⟩
  literal := hs.literal
  xor := by
    intro j hj hj' i hi
    change (if j = 4 ∧ i = 0 then groupParity _ else (C.upper j i).rule) = _
    rw [ite_eq_right (by omega)]
    exact hs.xor j hj hj' i hi
  and := hs.and
  out := rfl
  noSkip := hs.noSkip
  order := by
    intro j hj hj' i hi
    change i < C.width j at hi
    by_cases h : j ≤ 2
    · change (if j = 4 ∧ i = 0 then groupParity _ else (C.upper j i).rule).OrderLe 2
      rw [ite_eq_right (by omega), hs.xor j hj h i hi]
      trivial
    by_cases h3 : j = 3
    · subst j
      change (C.upper 3 i).rule.OrderLe 2
      rw [(hs.and i hi).1]
      trivial
    have hj4 : j = 4 := by omega
    subst j
    have hw : C.width 4 = 1 := hs.wf.output
    have hi0 : i = 0 := by omega
    subst i
    change Fintype.card (ZMod 2) ≤ 2
    exact (ZMod.card 2).le
  cost := rfl

theorem groupRoot_totalWires (C : Circuit b B 5) : totalWires (groupRoot C) = totalWires C := rfl

theorem groupRoot_wires (C : Circuit b B 5) : (groupRoot C).wires = C.wires := rfl

private theorem groupRoot_upper_val (hs : Shape C) (j i : ℕ) (prev : ℕ → ℕ → Bool) :
    ((groupRoot C).upper j i).val prev = (C.upper j i).val prev := by
  unfold UpperGate.val
  change (if j = 4 ∧ i = 0 then groupParity _ else (C.upper j i).rule).val
    (fun k => ((C.upper j i).pins.get k).val prev) = _
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [groupParity_val, hs.out]
  · rfl

/-- Equality holds even before restricting to valid below-root probes. -/
theorem groupRoot_vals (hs : Shape C) (x : LookupInput b B) (k : ℕ) :
    (groupRoot C).vals x k = C.vals x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext l i
    simp only [Circuit.vals, ih, groupRoot_upper_val hs]
    rfl

theorem groupRoot_eval (hs : Shape C) (x : LookupInput b B) :
    (groupRoot C).eval x = C.eval x := by
  rw [Circuit.eval, groupRoot_vals hs]; rfl

theorem Net5.groupRoot_eval (N : Net5 b B) (hN : N.WF) (hT : N.Typed) (x : LookupInput b B) :
    (groupRoot N.circuit).eval x = N.val x 4 0 :=
  (Thm12.groupRoot_eval (N.shape hN hT) x).trans (N.circuit_eval hN x)

theorem groupRoot_pathDomain (hs : Shape C) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (Y : Word b → Bool) (ps : List Thm6.Probe) :
    pathDomain (groupRoot C) free pin Y ps = pathDomain C free pin Y ps := by
  simp only [pathDomain, groupRoot_vals hs]

theorem groupRoot_selects (hs : Shape C) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ)
    (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (δ : ℝ)
    (Y : Word b → Bool) :
    Selects (groupRoot C) free pin h 𝓛 δ Y ↔ Selects C free pin h 𝓛 δ Y := by
  simp only [Selects, groupRoot_pathDomain hs, groupRoot_vals hs, groupRoot_eval hs]
  rfl

theorem groupRoot_separated (hs : Shape C) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h t₀ : ℕ) (τ : ℝ) :
    Separated (groupRoot C) free pin h t₀ τ ↔ Separated C free pin h t₀ τ := by
  simp only [Separated, groupRoot_pathDomain hs, pairBias, groupRoot_eval hs]
  rfl

end Thm12
open Thm12

/-- Theorem 12 with `L = 0`: the one net supplied by `coreExistence` works
for every permitted choice of pins and probes, including the list obstruction. -/
theorem theorem12Group (lam Δ P0 C₀ : ℝ) (hl : 0 < lam) (hΔ : 0 < Δ)
    (hP : lam / 2 < P0) (hC₀ : 0 < C₀) :
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A →
      A ≤ b / (2 * Real.logb 2 b) → ∀ B : ℕ, (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∃ C : Circuit b B 5, GroupShape C ∧
        (totalWires C : ℝ) ≤ Cw * 2 ^ b * numScales lam A ∧
        LinearInTable C ∧ QuadraticInAddr C ∧ TwoFunctions C ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ free.card → ProbeOK lam Δ b free.card h →
          let τ := (2 : ℝ) ^ (-(c * pStar lam b free.card h))
          Separated C free pin h (tZero P0 b) τ ∧
          ∀ (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (α δ : ℝ),
            0 < δ → δ ≤ 1 / 2 → τ < 4 * δ ^ 2 →
            α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) →
            α * 2 ^ 2 ^ b / ballSize b (tZero P0 b) * ((4 * δ ^ 2 - τ) / (1 - τ)) ≤ 𝓛.card := by
  obtain ⟨c,hc,Cw,hw,b₀,hb₀⟩ := coreExistence lam Δ P0 C₀ hl hΔ hP hC₀
  refine ⟨c,hc,Cw,hw,b₀,fun b hb A ha hu B hB => ?_⟩
  obtain ⟨N,hn,ht,hwire,hsep⟩ := hb₀ b hb A ha hu B hB
  have hs := N.shape hn ht
  refine ⟨groupRoot N.circuit,groupRoot_shape hs,?_,?_,?_,?_,?_⟩
  · rw [groupRoot_totalWires, N.totalWires_eq]; exact hwire
  · simpa only [LinearInTable, groupRoot_eval hs] using N.linearInTable hn ht
  · simpa only [QuadraticInAddr, groupRoot_eval hs] using N.quadraticInAddr hn ht
  · simp only [TwoFunctions, groupRoot_vals hs]
    exact N.twoFunctions hn ht
  intro free pin h hf hok
  let τ := (2 : ℝ) ^ (-(c * pStar lam b free.card h))
  have hτ : 0 ≤ τ := Real.rpow_nonneg zero_le_two _
  have hbound := (groupRoot_separated hs free pin h (tZero P0 b) τ).mpr
    (N.separated_of_affSep hn ht free pin h _ _ hτ (hsep free pin h hf hok))
  refine ⟨hbound,?_⟩
  intro 𝓛 α δ hd hd' hδ
  have hτ1 : τ < 1 := lt_of_lt_of_le hδ (by nlinarith)
  exact theorem12Cost b B _ free pin h _ τ hτ hτ1 hbound 𝓛 α δ hd hd' hδ

#print axioms Thm12.groupRoot_shape
#print axioms Thm12.Net5.groupRoot_eval
#print axioms Thm12.groupRoot_pathDomain
#print axioms Thm12.groupRoot_selects
#print axioms Thm12.groupRoot_separated
#print axioms theorem12Group

end
end SelectiveLookup
