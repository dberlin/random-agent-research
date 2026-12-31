module

public import GuardSparse2Rows
public import GcostSetup

@[expose] public section

/-! The constant coefficient uses the full dense offsets of the selected
rows and of the queried row, on the same supplied word. Each positive
coefficient needs only one slot of the precomputed Gram solution. -/

namespace ThresholdCounting.Gcost
open Finset Counted Polynomial ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [Fintype ι]
variable {E L : ι → D → ℚ} {θ a : ι → ℚ} {x : D → Bool} {R : Finset ι} {j : ι}
variable {b s G W : ℕ}

/-- Dense offset precision, including the subtraction of the dot product. -/
def sparseOffBits (b n : ℕ) := b + crossBits b n + 1

def sparseOffsetBits (b s m n : ℕ) := (s + sparseOffBits b n + 1) * (m + 1)

def sparseOffCost (m n G W : ℕ) := 2 * (n + m + 1)^2 + (n * (chg G W + chg G W) + chg G W)

omit [Fintype D] in
private theorem word_fits (x : D → Bool) (k : D) : Fits (bitQ x k) b := by
  unfold bitQ
  split
  · exact Fits.one.mono (Nat.zero_le _)
  · exact Fits.zero

theorem sparseOff_fits (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (x : D → Bool) (i : ι) :
    Fits (coffset E θ x i).val (sparseOffBits b (Fintype.card D)) := by
  rw [coffset_val, offQ]
  exact (hθ i).sub (dot_fits (hE i) (word_fits x))

theorem sparseOff_cost (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (hb : 2*b ≤ G) (hg : sparseOffBits b (Fintype.card D) ≤ G)
    (hn : Fintype.card D ≤ W) (x : D → Bool) (i : ι) :
    (coffset E θ x i).cost ≤ sparseOffCost (Fintype.card ι) (Fintype.card D) G W := by
  unfold sparseOffBits crossBits at hg
  unfold coffset sparseOffCost
  refine bind_add_le _ _ le_rfl (bind_add_le _ _ (cdot_cost_chg (hE i) (word_fits x) hb hn) ?_)
  exact op_le_chg ((hθ i).mono (by omega)) ((cdot_fits (hE i) (word_fits x)).mono (by omega))

def offsetTerm (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (a : ι → ℚ)
    (i : ι) : Counted ℚ := do
  tick (Fintype.card ι)
  let r ← coffset E θ x i
  cmul (a i) r

def sparseOffsetConst (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (R : Finset ι)
    (j : ι) (a : ι → ℚ) : Counted ℚ := do
  let t ← csumFin (offsetTerm E θ x a) R
  let r ← coffset E θ x j
  csub t r

private theorem offsetTerm_fits (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (ha : ∀ i, Fits (a i) s) (x : D → Bool) (i : ι) :
    Fits (offsetTerm E θ x a i).val (s + sparseOffBits b (Fintype.card D)) :=
  (ha i).mul (sparseOff_fits hE hθ x i)

theorem sparseOffsetConst_fits (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (ha : ∀ i, Fits (a i) s) : Fits (sparseOffsetConst E θ x R j a).val
      (sparseOffsetBits b s (Fintype.card ι) (Fintype.card D)) := by
  have ht := (csumFin_fits _ R (fun i _ => offsetTerm_fits hE hθ ha x i)).mono
    (Nat.mul_le_mul_left _ (card_le_univ R))
  refine (ht.sub (sparseOff_fits hE hθ x j)).mono ?_
  rw [sparseOffsetBits, Nat.mul_succ]
  omega

def sparseOffsetConstCost (m n G W : ℕ) :=
  m * (m + (sparseOffCost m n G W + chg G W) + chg G W) + (sparseOffCost m n G W + chg G W)

theorem sparseOffsetConst_cost (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (ha : ∀ i, Fits (a i) s) (hb : 2*b ≤ G)
    (hg : sparseOffsetBits b s (Fintype.card ι) (Fintype.card D) ≤ G)
    (hm : Fintype.card ι ≤ W) (hn : Fintype.card D ≤ W) :
    (sparseOffsetConst E θ x R j a).cost ≤
      sparseOffsetConstCost (Fintype.card ι) (Fintype.card D) G W := by
  rw [sparseOffsetBits, Nat.mul_succ] at hg
  have ho := sparseOff_cost hE hθ hb (by omega) hn x
  have hf (i : ι) := (sparseOff_fits hE hθ x i).mono (show sparseOffBits b (Fintype.card D) ≤ G by omega)
  have ht := (csumFin_fits _ R (fun i _ => offsetTerm_fits hE hθ ha x i)).mono
    (Nat.mul_le_mul_left _ (card_le_univ R))
  unfold sparseOffsetConst sparseOffsetConstCost
  refine bind_add_le _ _ ?_ (bind_add_le _ _ (ho j) (op_le_chg (ht.mono (by omega)) (hf j)))
  refine (csumFin_cost _ R ?_ (fun i _ => offsetTerm_fits hE hθ ha x i) (card_le_univ R)).trans
    (sumB_le_chg (by omega) hm)
  intro i _
  unfold offsetTerm
  exact bind_add_le _ _ le_rfl (bind_add_le _ _ (ho i) (op_le_chg ((ha i).mono (by omega)) (hf i)))

variable [DecidableEq ι]

theorem sparseOffsetConst_val (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool)
    (I : IndependentSet (realRows L)) (j : ι) (ha : ∀ i : I.val, a i.val = solve L I.val (crossQ I j) i) :
    (sparseOffsetConst E θ x I.val j a).val = (differenceP E θ I j x).coeff 0 := by
  simp only [sparseOffsetConst, bind_val, csub_val, csumFin_val, offsetTerm, cmul_val, coffset_val,
    differenceP, rhoP, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_C, coeff_X_pow,
    Nat.zero_ne_add_one, ite_false, ite_true, sub_zero]
  rw [← sum_coe_sort I.val (fun i => a i * offQ E θ x i)]
  exact congrArg (· - offQ E θ x j) (sum_congr rfl fun i _ => by rw [ha i])

/-- In addition to two row-number lookups, membership and coefficient access,
charge both the range check and the comparison with the queried row number.
The queried row may itself belong to the selected set. -/
def sparseOffsetRead (c : ℚ) (R : Finset ι) (j : ι) (a : ι → ℚ) : ℕ → Counted ℚ
  | 0 => pure c
  | k+1 => do
      tick (4 * Fintype.card ι + 2 + (opCost k (Fintype.card ι) + opCost k (num j)))
      let v := if h : k < Fintype.card ι then
          let i := (Fintype.equivFin ι).symm ⟨k,h⟩
          if i ∈ R then a i else 0
        else 0
      csub (if k = num j then 1 else 0) v

theorem sparseOffsetRead_val (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool)
    (I : IndependentSet (realRows L)) (j : ι) (ha : ∀ i : I.val, a i.val = solve L I.val (crossQ I j) i)
    (k : ℕ) (hk : k < Fintype.card ι + 1) :
    (sparseOffsetRead (sparseOffsetConst E θ x I.val j a).val I.val j a k).val =
      (differenceP E θ I j x).coeff k := by
  cases k with
  | zero => exact sparseOffsetConst_val E θ x I j ha
  | succ k =>
      have h : k < Fintype.card ι := Nat.lt_of_succ_lt_succ hk
      let p := (Fintype.equivFin ι).symm ⟨k,h⟩
      have hp : num p = k := by simp [num,p]
      have he (i : ι) : k = num i ↔ i = p :=
        ⟨fun e => num_injective (e.symm.trans hp.symm), fun e => e.symm ▸ hp.symm⟩
      have hs : (∑ i : I.val, if k = num i.val then solve L I.val (crossQ I j) i else 0) =
          ∑ i ∈ I.val, if i = p then a i else 0 := by
        rw [← sum_coe_sort I.val (fun i => if i = p then a i else 0)]
        exact sum_congr rfl fun i _ => by simp only [he, ha i]
      rw [sparseOffsetRead, bind_val, csub_val, dite_eq_left h, differenceP_posCoeff, hs,
        Finset.sum_ite_eq']

def sparseOffsetReadCost (m G W : ℕ) :=
  4*m + 2 + (sparseIndexCost m + sparseIndexCost m) + chg G W

theorem sparseOffsetRead_cost_fits {c : ℚ} (hc : Fits c G) (ha : ∀ i, Fits (a i) s)
    (hs : s + 1 ≤ G) (k : ℕ) (hk : k < Fintype.card ι + 1) :
    (sparseOffsetRead c R j a k).cost ≤ sparseOffsetReadCost (Fintype.card ι) G W ∧
      Fits (sparseOffsetRead c R j a k).val G := by
  cases k with
  | zero => exact ⟨Nat.zero_le _, hc⟩
  | succ k =>
      have h₁ : Fits (if k = num j then (1 : ℚ) else 0) 0 := by
        split
        · exact Fits.one
        · exact Fits.zero
      have h₂ : Fits (if h : k < Fintype.card ι then
            let i := (Fintype.equivFin ι).symm ⟨k,h⟩
            if i ∈ R then a i else 0
          else 0) s := by
        split
        · dsimp only
          split
          · exact ha _
          · exact Fits.zero
        · exact Fits.zero
      have h : k ≤ Fintype.card ι := (Nat.lt_of_succ_lt_succ hk).le
      refine ⟨?_, (h₁.sub h₂).mono (by omega)⟩
      rw [sparseOffsetRead, bind_cost, tick_cost, csub_cost, sparseOffsetReadCost]
      exact Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add (sparseIndex_cost h le_rfl) (sparseIndex_cost h (num_lt j).le)))
        (op_le_chg (h₁.mono (Nat.zero_le G)) (h₂.mono (by omega)))

def sparseOffset (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (R : Finset ι)
    (j : ι) (a : ι → ℚ) : Counted Bool := do
  let c ← sparseOffsetConst E θ x R j a
  tick (opCost (Fintype.card ι) 1)
  sparseScan (Fintype.card ι + 1) (sparseOffsetRead c R j a)

theorem sparseOffset_val (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool)
    (I : IndependentSet (realRows L)) (j : ι) (ha : ∀ i : I.val, a i.val = solve L I.val (crossQ I j) i) :
    (sparseOffset E θ x I.val j a).val = polySign (differenceP E θ I j x) := by
  rw [sparseOffset, bind_val, bind_val]
  exact sparseScan_val _ _ _ (sparseOffsetRead_val E θ x I j ha) (differenceP_high E θ I j x)

def sparseOffsetCost (m n G W : ℕ) := sparseOffsetConstCost m n G W +
  (sparseIndexCost (m + 1) + sparseScanCost (m + 1) (sparseOffsetReadCost m G W) G)

theorem sparseOffset_cost (hE : ∀ i k, Fits (E i k) b) (hθ : ∀ i, Fits (θ i) b)
    (ha : ∀ i, Fits (a i) s) (hb : 2*b ≤ G)
    (hg : sparseOffsetBits b s (Fintype.card ι) (Fintype.card D) ≤ G)
    (hm : Fintype.card ι ≤ W) (hn : Fintype.card D ≤ W) (x : D → Bool) (j : ι) :
    (sparseOffset E θ x R j a).cost ≤ sparseOffsetCost (Fintype.card ι) (Fintype.card D) G W := by
  have hc := (sparseOffsetConst_fits (x := x) (j := j) (R := R) hE hθ ha).mono hg
  have hs : s + 1 ≤ G := by rw [sparseOffsetBits, Nat.mul_succ] at hg; omega
  have hr := sparseOffsetRead_cost_fits (R := R) (j := j) (W := W) hc ha hs
  unfold sparseOffset sparseOffsetCost
  refine bind_add_le _ _ (sparseOffsetConst_cost hE hθ ha hb hg hm hn) ?_
  refine bind_add_le _ _ ?_ (sparseScan_cost _ (fun k hk => (hr k hk).1) (fun k hk => (hr k hk).2))
  rw [tick_cost, ← Nat.cast_one (R := ℚ)]
  exact sparseIndex_cost (Nat.le_succ _) (Nat.le_add_left _ _)

#print axioms sparseOffset_val
#print axioms sparseOffset_cost

end
end ThresholdCounting.Gcost
