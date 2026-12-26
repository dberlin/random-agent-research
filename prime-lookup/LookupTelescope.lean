module

public import Mathlib

@[expose] public section

namespace PrimeLookup

open scoped BigOperators

noncomputable section

variable {p : ℕ} {I : Type*}

/-- The fair-bit averaging operator on residue predicates. -/
def lookupStep (f : ZMod p → ℝ) (s : ZMod p) : ℝ := (f s + f (s + 1)) / 2

/-- Half the forward difference. -/
def lookupGradient (f : ZMod p → ℝ) (s : ZMod p) : ℝ := (f (s + 1) - f s) / 2

def lookupSign (b : Bool) : ℝ := if b then 1 else -1

def lookupSum (z : I → Bool) (L : List I) : ZMod p :=
  (L.map fun i => if z i then (1 : ZMod p) else 0).sum

theorem lookupStep_split (f : ZMod p → ℝ) (s : ZMod p) (b : Bool) :
    f (s + if b then 1 else 0) = lookupStep f s + lookupSign b * lookupGradient f s := by
  cases b <;> simp [lookupStep, lookupSign, lookupGradient] <;> ring

/-- Reveal the bits in list order. Only the strict prefix enters each multiplier.
No restriction on the predicate, the modulus, repetitions, or the joint law of the bits. -/
theorem lookupTelescope (f : ZMod p → ℝ) (s : ZMod p) (z : I → Bool) (L : List I) :
    f (s + lookupSum z L) = lookupStep^[L.length] f s +
      ∑ j : Fin L.length, lookupSign (z (L.get j)) *
        lookupGradient (lookupStep^[L.length - (j.val + 1)] f)
          (s + lookupSum z (L.take j.val)) := by
  induction L generalizing s with
  | nil => simp [lookupSum]
  | cons a L ih =>
    have h (K : List I) : s + lookupSum z (a :: K) =
        s + (if z a then 1 else 0) + lookupSum z K := by simp [lookupSum, add_assoc]
    rw [h, ih, lookupStep_split (lookupStep^[L.length] f) s (z a)]
    erw [Fin.sum_univ_succ (n := L.length)]
    simp [lookupSum, Function.iterate_succ_apply', add_assoc]

/-- The unindexed list-of-bits form. -/
theorem lookupTelescope_bits (f : ZMod p → ℝ) (s : ZMod p) (bits : List Bool) :
    f (s + lookupSum id bits) = lookupStep^[bits.length] f s +
      ∑ j : Fin bits.length, lookupSign (bits.get j) *
        lookupGradient (lookupStep^[bits.length - (j.val + 1)] f)
          (s + lookupSum id (bits.take j.val)) :=
  lookupTelescope f s id bits

section Addresses

variable {Ω U : Type*} [DecidableEq I]

/-- Resampling an address not read by a list leaves its sum unchanged. -/
theorem lookupSum_update (Y : U → Bool) (x : I → U) (L : List I) {i : I}
    (hi : i ∉ L) (u : U) :
    lookupSum (p := p) (Y ∘ Function.update x i u) L = lookupSum (Y ∘ x) L := by
  unfold lookupSum
  congr 1
  apply List.map_congr_left
  intro a ha
  have h : a ≠ i := fun e => hi (e ▸ ha)
  simp only [Function.comp_apply, Function.update_of_ne h]

/-- In particular the gradient multiplier does not read the current address. -/
theorem lookupPrefix_update (Y : U → Bool) (x : I → U) (L : List I) (hd : L.Nodup)
    (j : Fin L.length) (u : U) :
    lookupSum (p := p) (Y ∘ Function.update x (L.get j) u) (L.take j.val) =
      lookupSum (Y ∘ x) (L.take j.val) := by
  apply lookupSum_update
  intro h
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at e
  rw [List.length_take] at hk
  have hkj : (⟨k, (lt_min_iff.mp hk).2⟩ : Fin L.length) = j := hd.get_inj_iff.mp e
  exact (lt_min_iff.mp hk).1.ne (congrArg Fin.val hkj)

variable [Fintype I] [Fintype U] [Nonempty U] [Fintype Ω]

/-- Swap the selected uniform coordinate with a fresh uniform address. The environment
`Ω` may contain the whole table, other inputs, and independent circuit coins. -/
theorem expect_resampleAddress (i : I) (g : Ω × (I → U) → ℝ) :
    (𝔼 w, g w) = 𝔼 w : Ω × (I → U), 𝔼 u : U, g (w.1, Function.update w.2 i u) := by
  let swap : (Ω × (I → U)) × U → (Ω × (I → U)) × U :=
    fun ⟨⟨ω, x⟩, u⟩ => ((ω, Function.update x i u), x i)
  have hs : Function.Involutive swap := by
    rintro ⟨⟨ω, x⟩, u⟩
    simp [swap, Function.update_idem]
  have h := Fintype.expect_equiv (hs.toPerm swap) (fun w => g (swap w).1)
    (fun w => g w.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const, swap] using h.symm

/-- Expected absolute correlation of one free-address row, not the absolute value
of its expectation. The outer copy of `x i` is overwritten in the inner average. -/
def lookupRow (Y : Ω → U → Bool) (V : Ω → (I → U) → ℝ) (i : I) : ℝ :=
  𝔼 w : Ω × (I → U), |𝔼 u : U, lookupSign (Y w.1 u) * V w.1 (Function.update w.2 i u)|

/-- A bounded multiplier may depend on everything except the resampled address. -/
theorem lookupRow_mul_le (Y : Ω → U → Bool) (V : Ω → (I → U) → ℝ) (i : I)
    (a : Ω → (I → U) → ℝ) (ha : ∀ ω x u, a ω (Function.update x i u) = a ω x)
    {G : ℝ} (hg : ∀ ω x, |a ω x| ≤ G) :
    |𝔼 w : Ω × (I → U), lookupSign (Y w.1 (w.2 i)) * a w.1 w.2 * V w.1 w.2| ≤
      G * lookupRow Y V i := by
  rw [expect_resampleAddress i, lookupRow, Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  rintro ⟨ω, x⟩ -
  simp only [Function.update_self, ha, mul_right_comm (lookupSign _) (a ω x),
    ← Finset.expect_mul, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg ω x) (abs_nonneg _)

variable [Nonempty Ω] [NeZero p]

/-- Correlation transfer for distinct selected pointers. The initial residue may read
any unselected addresses. No bound on the row correlations is assumed here. -/
theorem lookupCorrelation_le (f : ZMod p → ℝ) (L : List I) (hd : L.Nodup)
    (Y : Ω → U → Bool) (V : Ω → (I → U) → ℝ) (hv : ∀ ω x, |V ω x| ≤ 1)
    (s : Ω → (I → U) → ZMod p)
    (hs : ∀ i ∈ L, ∀ ω x u, s ω (Function.update x i u) = s ω x) :
    |𝔼 w : Ω × (I → U), f (s w.1 w.2 + lookupSum (Y w.1 ∘ w.2) L) * V w.1 w.2| ≤
      ‖lookupStep^[L.length] f‖ + ∑ j : Fin L.length,
        ‖lookupGradient (lookupStep^[L.length - (j.val + 1)] f)‖ * lookupRow Y V (L.get j) := by
  simp only [lookupTelescope f, add_mul, Finset.sum_mul, Finset.expect_add_distrib,
    Finset.expect_sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    rintro ⟨ω, x⟩ -
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hv ω x)).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    apply lookupRow_mul_le Y V (L.get j) (fun ω x =>
      lookupGradient (lookupStep^[L.length - (j.val + 1)] f)
        (s ω x + lookupSum (Y ω ∘ x) (L.take j.val)))
    · intro ω x u
      rw [hs _ (L.get_mem j), lookupPrefix_update _ _ _ hd]
    · intro ω x
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ _

/-- A common bound on the selected row correlations factors out of the gradient sum. -/
theorem lookupCorrelation_uniform_le (f : ZMod p → ℝ) (L : List I) (hd : L.Nodup)
    (Y : Ω → U → Bool) (V : Ω → (I → U) → ℝ) (hv : ∀ ω x, |V ω x| ≤ 1)
    (s : Ω → (I → U) → ZMod p)
    (hs : ∀ i ∈ L, ∀ ω x u, s ω (Function.update x i u) = s ω x)
    {R : ℝ} (hr : ∀ i ∈ L, lookupRow Y V i ≤ R) :
    |𝔼 w : Ω × (I → U), f (s w.1 w.2 + lookupSum (Y w.1 ∘ w.2) L) * V w.1 w.2| ≤
      ‖lookupStep^[L.length] f‖ +
        (∑ k ∈ Finset.range L.length, ‖lookupGradient (lookupStep^[k] f)‖) * R := by
  refine (lookupCorrelation_le f L hd Y V hv s hs).trans (add_le_add le_rfl ?_)
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm
    (fun j : Fin L.length => ‖lookupGradient (lookupStep^[j.val] f)‖), Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hr _ (L.get_mem j)) (norm_nonneg _)

/-- Error-to-correlation transfer for a sign predicate of the full lookup sum.
`K` lists the outside blocks and `L` the selected blocks. Independence of the
initial residue from each selected address follows from their disjointness. -/
theorem lookupAdvantage_le (f : ZMod p → ℝ) (hf : ∀ r, |f r| = 1)
    (K L : List I) (hd : L.Nodup) (hdis : ∀ i ∈ L, i ∉ K)
    (Y : Ω → U → Bool) (V : Ω → (I → U) → ℝ) (hv : ∀ ω x, |V ω x| = 1)
    {R δ : ℝ} (hr : ∀ i ∈ L, lookupRow Y V i ≤ R)
    (herr : (𝔼 w : Ω × (I → U),
      if f (lookupSum (Y w.1 ∘ w.2) (K ++ L)) = V w.1 w.2 then (0 : ℝ) else 1) ≤ 1/2 - δ) :
    2 * δ ≤ ‖lookupStep^[L.length] f‖ +
      (∑ k ∈ Finset.range L.length, ‖lookupGradient (lookupStep^[k] f)‖) * R := by
  have hsign (a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) :
      a * b = 1 - 2 * (if a = b then 0 else 1) := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with rfl | rfl <;> norm_num
  have h := lookupCorrelation_uniform_le f L hd Y V (fun ω x => (hv ω x).le)
    (fun ω x => lookupSum (Y ω ∘ x) K)
    (fun i hi ω x u => lookupSum_update (Y ω) x K (hdis i hi) u) hr
  refine le_trans ?_ ((le_abs_self _).trans h)
  have happ (z : I → Bool) : lookupSum (p := p) z K + lookupSum z L = lookupSum z (K ++ L) := by
    simp [lookupSum]
  simp only [happ, hsign _ _ (hf _) (hv _ _), Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  linarith

end Addresses

end

end PrimeLookup
