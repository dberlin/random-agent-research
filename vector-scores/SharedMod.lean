module

public import Theorem7

@[expose] public section

namespace VectorScores

/-- A common bottom and middle bank, with independent weighted modulo-six heads and masks. -/
structure SharedMod6 (V Γ I J : Type) where
  bottom : Γ → BGate V
  midBot : I → Γ → ZMod 3
  midIn : I → V → ZMod 3
  midOff : I → ZMod 3
  midAcc : I → ZMod 3 → Bool
  outMid : J → I → ZMod 6
  outBot : J → Γ → ZMod 6
  outIn : J → V → ZMod 6
  outOff : J → ZMod 6
  mask : J → ZMod 6 → Bool
  combine : (J → Bool) → Bool

namespace SharedMod6

variable {V Γ I J : Type} (R : SharedMod6 V Γ I J)

def head (j : J) : Rep6 V Γ I where
  bottom := R.bottom
  midBot := R.midBot
  midIn := R.midIn
  midOff := R.midOff
  midAcc := R.midAcc
  outMid := R.outMid j
  outBot := R.outBot j
  outIn := R.outIn j
  outOff := R.outOff j
  acc := R.mask j

abbrev mod2 := ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2)
abbrev mod3 := ZMod.castHom (show 3 ∣ 6 by norm_num) (ZMod 3)

def join (p : ZMod 2) (t : ZMod 3) : ZMod 6 := 3 * (p.val : ZMod 6) + 4 * (t.val : ZMod 6)
private theorem join_mod : ∀ z : ZMod 6, join (mod2 z) (mod3 z) = z := by decide

/-- One pair of scores per head. In particular, neither bank is replicated. -/
def scores : Rep V Γ I J J where
  bottom := R.bottom
  midBot := R.midBot
  midIn := R.midIn
  midOff := R.midOff
  midAcc := R.midAcc
  binMid j i := mod2 (R.outMid j i)
  binBot j g := mod2 (R.outBot j g)
  binIn j v := mod2 (R.outIn j v)
  binOff j := mod2 (R.outOff j)
  terMid j i := mod3 (R.outMid j i)
  terBot j g := mod3 (R.outBot j g)
  terIn j v := mod3 (R.outIn j v)
  terOff j := mod3 (R.outOff j)
  table p t := R.combine fun j => R.mask j (join (p j) (t j))

variable [Fintype V] [Fintype Γ] [Fintype I]

def eval (x : V → Bool) : Bool := R.combine fun j => (R.head j).eval x

private theorem mod_bit {A : Type} [Semiring A] (f : ZMod 6 →+* A) (b : Bool) :
    f (bitv b) = bitv b := by cases b <;> simp [bitv]

theorem scores_eval (x : V → Bool) : R.scores.eval x = R.eval x := by
  apply congrArg R.combine
  funext j
  have h₂ : R.scores.binScore j x = mod2 ((R.head j).outArg x) := by
    simp only [Rep6.outArg, map_add, map_sum, map_mul, mod_bit]
    rfl
  have h₃ : R.scores.terScore j x = mod3 ((R.head j).outArg x) := by
    simp only [Rep6.outArg, map_add, map_sum, map_mul, mod_bit]
    rfl
  change R.mask j (join (R.scores.binScore j x) (R.scores.terScore j x)) = _
  rw [h₂, h₃, join_mod]
  rfl

end SharedMod6

/-- Corollary 8 for arbitrary Boolean combinations of weighted MOD6 heads, with a
polynomial bound on the size of the *shared* middle layer. -/
theorem corollary8_mod6 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I J : Type} [Fintype Γ] [Fintype I] [Fintype J]
        (R : SharedMod6 (Fin N) Γ I J),
        (∀ x, R.eval x = spec2.famN N x) →
        (Fintype.card J : ℝ) ≤ c * Real.logb 2 N →
        (Fintype.card I : ℝ) ≤ (N : ℝ) ^ a →
        δ * (N : ℝ) ^ 2 / Real.logb 2 N ≤ Fintype.card Γ := by
  obtain ⟨N₀, δ, hδ, h⟩ := corollary8 a c ha hc
  refine ⟨max 2 N₀, δ, hδ, ?_⟩
  intro N hN Γ I J _ _ _ R he hj hi
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_left 2 N₀).trans hN
  have hl : 1 ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hn
  refine h N ((le_max_right _ _).trans hN) R.scores (fun x => (R.scores_eval x).trans (he x))
    hj (hj.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)) (le_trans ?_ hi)
  exact_mod_cast R.scores.unionMid.card_le_univ

private def minterm {N : ℕ} (y : Fin N → Bool) : BGate (Fin N) :=
  ⟨false, Finset.univ.image fun i => (i, y i)⟩

private theorem minterm_sum {N : ℕ} {K : Type} [Semiring K] (w : (Fin N → Bool) → K)
    (x : Fin N → Bool) : (∑ y, w y * bitv ((minterm y).eval x)) = w x := by
  have hg (y : Fin N → Bool) : (minterm y).eval x = decide (y = x) := by
    simp only [BGate.eval, minterm, Bool.false_eq_true, ↓reduceIte]
    apply decide_eq_decide.mpr
    simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
    exact ⟨fun h => (funext h).symm, fun h i => congrFun h.symm i⟩
  simp [hg, bitv, mul_ite]

/-- With any nonempty collection of scores, including the case of zero binary
scores, a truth table can be realized with no middle layer. The disjoint
minterms are charged as bottom gates. -/
theorem exists_budget_rep {N : ℕ} {B D : Type} (j : B ⊕ D) (f : (Fin N → Bool) → Bool) :
    ∃ R : Rep (Fin N) (Fin N → Bool) Empty B D,
      R.unionMid.card = 0 ∧ ∀ x, R.eval x = f x := by
  refine ⟨{ bottom := minterm, midBot := fun i => i.elim, midIn := fun i => i.elim,
            midOff := fun i => i.elim, midAcc := fun i => i.elim,
            binMid := fun _ i => i.elim, binBot := fun _ y => bitv (f y),
            binIn := fun _ _ => 0, binOff := fun _ => 0, terMid := fun _ i => i.elim,
            terBot := fun _ y => bitv (f y), terIn := fun _ _ => 0, terOff := fun _ => 0,
            table := fun p t => Sum.elim (fun b => decide (p b = 1))
              (fun d => decide (t d = 1)) j }, by simp [Rep.unionMid], fun x => ?_⟩
  cases j <;> simp only [Rep.eval, Rep.binScore, Rep.terScore, Rep.bot, Sum.elim_inl,
    Sum.elim_inr, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, minterm_sum] <;> cases f x <;> decide

/-- A budget witness for either addressed family at one binary and zero ternary scores. -/
theorem exists_single_score {N : ℕ} (f : (Fin N → Bool) → Bool) :
    ∃ R : Rep (Fin N) (Fin N → Bool) Empty Unit Empty,
      R.unionMid.card = 0 ∧ ∀ x, R.eval x = f x :=
  exists_budget_rep (.inl ()) f

/-- Nonvacuity for every nonconstant mask, with no middle gates. -/
theorem exists_mod6 {N : ℕ} (f : (Fin N → Bool) → Bool) (mask : ZMod 6 → Bool)
    (hn : ∃ a b, mask a = false ∧ mask b = true) :
    ∃ R : Rep6 (Fin N) (Fin N → Bool) Empty, R.acc = mask ∧ ∀ x, R.eval x = f x := by
  obtain ⟨a,b,ha,hb⟩ := hn
  refine ⟨{ bottom := minterm, midBot := fun i => i.elim, midIn := fun i => i.elim,
            midOff := fun i => i.elim, midAcc := fun i => i.elim,
            outMid := fun i => i.elim, outBot := fun y => if f y then b else a,
            outIn := fun _ => 0, outOff := 0, acc := mask }, rfl, fun x => ?_⟩
  simp only [Rep6.eval, Rep6.outArg, Rep6.bot, Finset.univ_eq_empty, Finset.sum_empty,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, minterm_sum]
  cases f x <;> simp [ha, hb]

end VectorScores
