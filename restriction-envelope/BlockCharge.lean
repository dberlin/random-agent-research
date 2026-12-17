import EntropyEnvelope
import ParityList

noncomputable section
namespace RestrictionEnvelope.Obstruction
open Finset Real
open scoped Classical

variable {ι B α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq B]

/-- The actual uniform word law, on all Boolean words. -/
def uniform (_ : ι → Bool) : ℝ := (Fintype.card (ι → Bool) : ℝ)⁻¹

theorem uniform_pos (x : ι → Bool) : 0 < uniform x := by
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_sum : ∑ x : ι → Bool, uniform x = 1 := by
  simp [uniform]

private def flip (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun x k => if k = i then !(x k) else x k) (by
    intro x
    funext k
    by_cases h : k = i <;> simp [h])

omit [Fintype ι] in
private theorem flip_apply (i k : ι) (x : ι → Bool) :
    flip i x k = if k = i then !(x k) else x k := rfl

variable (tag : ι → B)

private theorem flip_parity (i : ι) (x : ι → Bool) :
    evenBlock tag (flip i x) (tag i) ↔ ¬evenBlock tag x (tag i) := by
  let s := univ.filter fun k => tag k = tag i
  have hi : i ∈ s := by simp [s]
  let f (y : ι → Bool) (k : ι) := if y k then (1 : ℕ) else 0
  have rest : ∑ k ∈ s.erase i, f (flip i x) k = ∑ k ∈ s.erase i, f x k := by
    apply sum_congr rfl
    intro k hk
    simp [f, flip_apply, (mem_erase.mp hk).1]
  change Even (∑ k ∈ s, f (flip i x) k) ↔ ¬Even (∑ k ∈ s, f x k)
  rw [← sum_erase_add _ _ hi, ← sum_erase_add s (f x) hi, rest]
  cases h : x i <;> simp [f, flip_apply, h, Nat.even_add_one]

private theorem default_mass (i : ι) :
    (∑ x, if evenBlock tag x (tag i) then uniform x else 0) = 1 / 2 := by
  let f := fun x => if evenBlock tag x (tag i) then uniform x else 0
  have both : (∑ x, f x) + ∑ x, f (flip i x) = 1 := by
    rw [← sum_add_distrib, ← uniform_sum (ι := ι)]
    apply sum_congr rfl
    intro x _
    by_cases hx : evenBlock tag x (tag i) <;> simp [f, flip_parity, hx, uniform]
  rw [Equiv.sum_comp] at both
  change (∑ x, f x) = _
  linarith

variable (L : (ι → Bool) → α)
  (labels : ∀ x y, L x = L y ↔ pattern tag (fun _ => True) x = pattern tag (fun _ => True) y)

omit [DecidableEq ι] in
include labels in
private theorem parity_of_eq (x y : ι → Bool) (h : L x = L y) (i : ι) :
    evenBlock tag x (tag i) ↔ evenBlock tag y (tag i) := by
  have e := congrFun ((labels x y).mp h) i
  by_cases hx : evenBlock tag x (tag i) <;> by_cases hy : evenBlock tag y (tag i) <;>
    simp_all only [pattern, true_and, not_true_eq_false, not_false_eq_true, ite_false,
      ite_true, reduceCtorEq, iff_self]

include labels in
private theorem pair_preserves (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ht : tag j = tag i) (x : ι → Bool) (hx : evenBlock tag x (tag i)) :
    observation id L s (flip j (flip i x)) = observation id L s x := by
  have he : evenBlock tag (flip j (flip i x)) (tag i) := by
    have e := flip_parity tag j (flip i x)
    rw [ht, flip_parity] at e
    exact e.mpr (not_not.mpr hx)
  refine Prod.ext ((labels _ _).mpr ?_) ?_
  · funext k
    by_cases h : tag k = tag i
    · simp [pattern, h, he, hx]
    have unchanged : ∀ a, tag a = tag k → flip j (flip i x) a = x a := by
      intro a ha
      have ai : a ≠ i := fun eq => h (ha.symm.trans (congrArg tag eq))
      have aj : a ≠ j := fun eq => h (ha.symm.trans ((congrArg tag eq).trans ht))
      simp [flip_apply, ai, aj]
    by_cases hk : evenBlock tag x (tag k) <;>
      simp [pattern, evenBlock_congr tag _ _ _ unchanged, unchanged k rfl, hk]
  · funext k
    by_cases ki : k = i
    · simp [observation, ki, hi]
    by_cases kj : k = j
    · simp [observation, kj, hj]
    simp [observation, flip_apply, ki, kj]

include labels in
/-- On a default fibre, flip two live bits. This injects either half of the
 fibre into the other, without any assumption on the other blocks. -/
private theorem pair_mass (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (ht : tag j = tag i) (x : ι → Bool) (hx : evenBlock tag x (tag i)) :
    let Y := observation id L s
    2 * fibreMass uniform (fun y => (Y y, y i)) (Y x, x i) ≤ fibreMass uniform Y (Y x) := by
  intro Y
  let e := (flip i).trans (flip j)
  let f := fun y : ι → Bool =>
    @ite ℝ ((Y y, y i) = (Y x, x i)) (Classical.propDecidable _) (uniform y) 0
  change 2 * (∑ y, f y) ≤ _
  rw [two_mul]
  conv_lhs => rhs; rw [← e.sum_comp f]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have bit : e y i = !(y i) := by simp [e, flip_apply, ne]
  have obs : Y (e y) = Y x ↔ Y y = Y x := by
    constructor
    · intro h
      have hy := (parity_of_eq tag L labels (e y) x (congrArg Prod.fst h) i).mpr hx
      have hp := flip_parity tag j (flip i y)
      rw [ht, flip_parity] at hp
      have ey := not_not.mp (hp.mp hy)
      exact (pair_preserves tag L labels s hi hj ht y ey).symm.trans h
    · intro h
      have ey := (parity_of_eq tag L labels y x (congrArg Prod.fst h) i).mpr hx
      exact (pair_preserves tag L labels s hi hj ht y ey).trans h
  simp only [f, Prod.mk.injEq, obs, bit]
  by_cases h : Y y = Y x <;> cases y i <;> cases x i <;> simp [h, uniform]

private def marginal (s : Finset ι) (i : ι) :=
  conditionalEntropy uniform (fun x : ι → Bool => x i) (observation id L s)

include labels in
private theorem pair_entropy (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (ht : tag j = tag i) : 1 / 2 ≤ marginal L s i := by
  let Y := observation id L s
  let W := fun x : ι → Bool => (Y x, x i)
  have two : 0 < log 2 := log_pos (by norm_num)
  apply (le_div_iff₀ two).mpr
  rw [← default_mass tag i, sum_mul]
  apply sum_le_sum
  intro x _
  have pos := (uniform_pos x).trans_le (atom_le_mass (fun y => (uniform_pos y).le) W x)
  change _ ≤ uniform x * (log (fibreMass uniform Y (Y x)) - log (fibreMass uniform W (W x)))
  by_cases hx : evenBlock tag x (tag i)
  · rw [ite_eq_left hx]
    have h := log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) pos)
      (pair_mass tag L labels s hi hj ne ht x hx)
    rw [log_mul (by norm_num) pos.ne'] at h
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr h) (uniform_pos x).le
  · rw [ite_eq_right hx, zero_mul]
    apply mul_nonneg (uniform_pos x).le
    apply sub_nonneg.mpr
    apply log_le_log pos
    unfold fibreMass
    apply sum_le_sum
    intro y _
    by_cases h : W y = W x
    · have he : Y y = Y x := congrArg Prod.fst h
      simp [h, he]
    · rw [ite_eq_right h]
      split <;> first | exact (uniform_pos y).le | exact le_rfl

include labels in
private theorem singleton_entropy (s : Finset ι) (i : ι)
    (only : ∀ k ∈ s, tag k = tag i → k = i) : marginal L s i = 0 := by
  let Y := observation id L s
  have det : ∀ x y, Y x = Y y → x i = y i := by
    intro x y h
    by_contra hne
    have eq := parity_of_eq tag L labels x y (congrArg Prod.fst h) i
    have e : evenBlock tag (flip i x) (tag i) ↔ evenBlock tag y (tag i) := by
      apply evenBlock_congr
      intro k hk
      by_cases ki : k = i
      · subst k
        rw [flip_apply, ite_eq_left rfl]
        cases h₁ : x i <;> cases h₂ : y i <;> simp_all
      have out : k ∉ s := fun hs => ki (only k hs hk)
      simpa [Y, observation, out, flip_apply, ki] using congrFun (congrArg Prod.snd h) k
    rw [flip_parity] at e
    exact not_iff_self (e.trans eq.symm)
  have mass (x : ι → Bool) :
      fibreMass uniform (fun y => (Y y, y i)) (Y x, x i) = fibreMass uniform Y (Y x) := by
    apply sum_congr rfl
    intro y _
    by_cases h : Y y = Y x
    · simp [h, det y x h]
    · simp [h]
  change conditionalEntropy uniform (fun x => x i) Y = 0
  simp [conditionalEntropy, mass]

private theorem marginal_mono (s t : Finset ι) (sub : s ⊆ t) (i : ι) :
    marginal L s i ≤ marginal L t i := by
  let hide := fun z : α × (ι → Bool) => (z.1, fun k => if k ∈ t then false else z.2 k)
  have eq : observation (ι := ι) id L t = fun x => hide (observation id L s x) := by
    funext x
    refine Prod.ext rfl ?_
    funext k
    by_cases hk : k ∈ s
    · simp [observation, hide, sub hk]
    · simp [observation, hide, hk]
  unfold marginal
  rw [eq]
  exact conditionalEntropy_coarsen _ _ _ hide (fun x => (uniform_pos x).le)

/-- A block earns a charge as soon as two distinct coordinates are live. -/
def twoLive (b : B) (s : Finset ι) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ tag i = b ∧ tag j = b

def charge (b : B) (s : Finset ι) : ℝ := if twoLive tag b s then 1 / 2 else 0

include labels in
private theorem charge_step (s : Finset ι) (j : ι) (hj : j ∉ s) (b : B) :
    charge tag b (insert j s) - charge tag b s ≤
      if b = tag j then ∑ i ∈ s, (marginal L (insert j s) i - marginal L s i) else 0 := by
  have mono := fun i (_ : i ∈ s) => sub_nonneg.mpr (marginal_mono L s _ (subset_insert j s) i)
  have nn : 0 ≤ if b = tag j then ∑ i ∈ s, (marginal L (insert j s) i - marginal L s i) else 0 :=
    ite_nonneg (sum_nonneg mono) le_rfl
  unfold charge
  by_cases old : twoLive tag b s
  · rw [ite_eq_left old]; split <;> linarith
  rw [ite_eq_right old, sub_zero]
  by_cases new : twoLive tag b (insert j s)
  · rw [ite_eq_left new]
    have witness : b = tag j ∧ ∃ i ∈ s, tag i = b := by
      obtain ⟨a, ha, c, hc, ne, ea, ec⟩ := new
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hc with rfl | hc'
      · exact (ne rfl).elim
      · exact ⟨ea.symm, c, hc', ec⟩
      · exact ⟨ec.symm, a, ha', ea⟩
      · exact (old ⟨a, ha', c, hc', ne, ea, ec⟩).elim
    obtain ⟨rfl, i, hi, ht⟩ := witness
    rw [ite_eq_left rfl]
    refine le_trans ?_ (single_le_sum mono hi)
    have h₀ := singleton_entropy tag L labels s i (by
      intro k hk he
      by_contra ne
      exact old ⟨k, hk, i, hi, ne, he.trans ht, ht⟩)
    rw [h₀, sub_zero]
    exact pair_entropy tag L labels _ (mem_insert_of_mem hi) (mem_insert_self j s)
      (fun e => hj (e ▸ hi)) ht.symm
  · rwa [ite_eq_right new]

include labels in
/-- For any selection of blocks, the actual sum of conditional marginal
entropies minus the actual conditional joint entropy pays all block charges.
When a second coordinate is inserted, the first gains at least half a bit;
the new coordinate's own entropy cancels by the chain rule. -/
theorem block_charge (blocks : Finset B) (s : Finset ι) :
    ∑ b ∈ blocks, charge tag b s ≤
      liveMarginals uniform id L s - residualEntropy uniform id L s := by
  induction s using Finset.induction_on with
  | empty => simp [charge, twoLive, liveMarginals, residualEntropy_empty]
  | @insert j s hj ih =>
    let gain := fun i => marginal L (insert j s) i - marginal L s i
    have nn : 0 ≤ ∑ i ∈ s, gain i :=
      sum_nonneg fun i _ => sub_nonneg.mpr (marginal_mono L s _ (subset_insert j s) i)
    have step := sum_le_sum (s := blocks) fun b _ => charge_step tag L labels s j hj b
    rw [sum_sub_distrib, sum_ite_eq'] at step
    have bound : (∑ b ∈ blocks, charge tag b (insert j s)) - ∑ b ∈ blocks, charge tag b s ≤
        ∑ i ∈ s, gain i := step.trans (by split <;> first | exact le_rfl | exact nn)
    have chain := residualEntropy_insert uniform id L s j hj
    change _ - _ = marginal L (insert j s) j at chain
    change _ ≤ (∑ i ∈ insert j s, marginal L (insert j s) i) - _
    change _ ≤ (∑ i ∈ s, marginal L s i) - _ at ih
    unfold gain at bound
    rw [sum_sub_distrib] at bound
    rw [sum_insert hj]
    linarith only [chain, bound, ih]

#print axioms uniform_sum
#print axioms block_charge
end RestrictionEnvelope.Obstruction
