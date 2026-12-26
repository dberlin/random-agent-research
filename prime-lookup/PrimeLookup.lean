module

public import LookupSupport
public import LookupMoment
public import LookupMix


@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators

variable {I U E : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Nonempty U] [Fintype E] {p : ℕ}

/-- The full lookup sum, partitioned into the chosen and unchosen addresses. -/
theorem lookupSum_partition (z : I → Bool) (s : Finset I) :
    lookupSum (p := p) z (sᶜ.toList ++ s.toList) =
      ∑ i, if z i then (1 : ZMod p) else 0 := by
  unfold lookupSum
  rw [List.map_append, List.sum_append, Finset.sum_map_toList, Finset.sum_map_toList,
    Finset.sum_compl_add_sum]

variable [NeZero p]

/-- Uniform error versus the number of wires, from the two per-restriction inputs:
wire survival probabilities and a log-support bound in natural units. The selected
addresses, correlation estimates and decay are derived, not supplied. -/
theorem lookupWireBound {r t : ℕ} (hr : 1 ≤ r) (ht : t ≤ Fintype.card I)
    (A : E → Finset I) (live : E → I → (I → U) → Prop)
    (hoff : ∀ e i, i ∉ A e → ∀ x, ¬ live e i x)
    (hprob : ∀ e i, i ∈ A e → enableProb (live e i) ≤ 1 / (2 : ℝ) ^ ((A e).card - 1))
    (V : (U → Bool) → (I → U) → ℝ) (hv : ∀ y x, |V y x| = 1)
    {a c δ : ℝ} (hc : 0 ≤ c)
    (hcount : ∀ i x, Real.log (lookupRowCount V i x) ≤
      a + c * (liveCount live i x : ℝ) ^ r)
    (f : ZMod p → ℝ) (hf : ∀ s, |f s| = 1)
    (herr : (𝔼 w : (U → Bool) × (I → U),
      if f (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) = V w.1 w.2 then (0 : ℝ) else 1)
      ≤ 1/2 - δ) :
    2 * δ ≤ |𝔼 x, f x| + 2 * lookupDecay p t + lookupGradientCap p *
      Real.sqrt (2 * (Real.log 2 + (a + c * ((r : ℝ) * Fintype.card E /
        (↑(Fintype.card I - t + 1) : ℝ)) ^ r)) / Fintype.card U) := by
  obtain ⟨s, hs, hcheap⟩ := exists_cheap_liveMoment hr A live hoff hprob ht
  have hlen : s.toList.length = t := s.length_toList.trans hs
  have hdis : ∀ i ∈ s.toList, i ∉ sᶜ.toList := by
    intro i hi
    exact fun hj => (mem_compl.mp (mem_toList.mp hj)) (mem_toList.mp hi)
  let H := a + c * ((r : ℝ) * Fintype.card E / (↑(Fintype.card I - t + 1) : ℝ)) ^ r
  have hrow : ∀ i ∈ s.toList, lookupRow id V i ≤
      Real.sqrt (2 * (Real.log 2 + H) / Fintype.card U) := by
    intro i hi
    apply lookupRow_le_of_mean_log V hv
    refine (Finset.expect_le_expect (fun x _ => hcount i x)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Fintype.expect_eq_sum_div_card]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcheap i (mem_toList.mp hi)) hc)
  have h := lookupAdvantage_le f hf sᶜ.toList s.toList s.nodup_toList hdis id V hv hrow
    (by simpa only [lookupSum_partition, id_eq, Function.comp_apply] using herr)
  rw [hlen] at h
  exact h.trans (lookupMix_le f hf t (Real.sqrt_nonneg _))

/-- Finite advantage bound from a lower codebook and the actual upper gates.
No bound on output-row cardinality or degree profile of the circuit is assumed. -/
theorem lookupEncodedWireBound {r t e : ℕ} {es : List ℕ+} (hp : p.Prime)
    (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r) (ht : t ≤ Fintype.card I)
    (A : E → Finset I) (live : E → I → (I → U) → Prop)
    (hoff : ∀ j i, i ∉ A j → ∀ x, ¬ live j i x)
    (hprob : ∀ j i, i ∈ A j → enableProb (live j i) ≤ 1 / (2 : ℝ) ^ ((A j).card - 1))
    (V : (U → Bool) → (I → U) → ℝ) (hv : ∀ y x, |V y x| = 1)
    {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hrows : ∀ i x, RowPresentation p e es κ (liveCount live i x) V i x)
    (f : ZMod p → ℝ) (hf : ∀ s, |f s| = 1)
    (herr : (𝔼 w : (U → Bool) × (I → U),
      if f (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) = V w.1 w.2 then (0 : ℝ) else 1)
      ≤ 1/2 - δ) :
    2 * δ ≤ |𝔼 x, f x| + 2 * lookupDecay p t + lookupGradientCap p *
      Real.sqrt (2 * (Real.log 2 + (e * Real.log p + (κ + e * Real.log p) *
        ((r : ℝ) * Fintype.card E / (↑(Fintype.card I - t + 1) : ℝ)) ^ r)) / Fintype.card U) := by
  exact lookupWireBound hr ht A live hoff hprob V hv
    (add_nonneg hκ (mul_nonneg (Nat.cast_nonneg e) (Real.log_natCast_nonneg p)))
    (fun i x => (hrows i x).log_bound hp hκ hr hd) f hf herr

end PrimeLookup
