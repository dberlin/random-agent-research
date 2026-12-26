module

public import LookupExact

@[expose] public section

namespace PrimeLookup

open Filter Finset
open scoped BigOperators

section
variable {I U E : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Nonempty U] [Fintype E] {p : ℕ}


variable [NeZero p]

/-- Uniform correlation bound for a centered, unit-bounded residue statistic. -/
theorem lookupCenteredWireBound {r t : ℕ} (hr : 1 ≤ r) (ht : t ≤ Fintype.card I)
    (A : E → Finset I) (live : E → I → (I → U) → Prop)
    (hoff : ∀ e i, i ∉ A e → ∀ x, ¬ live e i x)
    (hprob : ∀ e i, i ∈ A e → enableProb (live e i) ≤ 1 / (2 : ℝ) ^ ((A e).card - 1))
    (V : (U → Bool) → (I → U) → ℝ) (hv : ∀ y x, |V y x| = 1)
    {a c : ℝ} (hc : 0 ≤ c)
    (hcount : ∀ i x, Real.log (lookupRowCount V i x) ≤
      a + c * (liveCount live i x : ℝ) ^ r)
    (g : ZMod p → ℝ) (hg : ∀ z, |g z| ≤ 1) (hzero : (𝔼 z, g z) = 0) :
    |𝔼 w : (U → Bool) × (I → U),
      g (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) * V w.1 w.2| ≤
    2 * lookupDecay p t + lookupGradientCap p *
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
  have h := lookupCorrelation_uniform_le g s.toList s.nodup_toList id V (fun y x => (hv y x).le)
    (fun y x => lookupSum (y ∘ x) sᶜ.toList)
    (fun i hi y x u => lookupSum_update y x sᶜ.toList (hdis i hi) u) hrow
  have happ (z : I → Bool) : lookupSum (p := p) z sᶜ.toList + lookupSum z s.toList =
      ∑ i, if z i then (1 : ZMod p) else 0 := by
    rw [← lookupSum_partition z s]
    simp [lookupSum]
  simp only [hlen, id_eq, happ, Function.comp_apply] at h
  have hn : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun x => by
    rw [Real.norm_eq_abs]; exact hg x
  have hs' := lookupStep_norm_le g t
  rw [hzero, abs_zero, zero_add] at hs'
  refine h.trans (add_le_add (hs'.trans ?_) (mul_le_mul_of_nonneg_right
    ((lookupGradient_sum_le g t).trans ?_) (Real.sqrt_nonneg _)))
  · nlinarith only [mul_le_mul_of_nonneg_left hn (lookupDecay_nonneg p t)]
  · have hcap : 0 ≤ lookupGradientCap p := by unfold lookupGradientCap; positivity
    exact mul_le_of_le_one_right hcap hn

end

/-- Fixed positive correlation with a centered unit-bounded statistic forces
Ω(B M^(1/r)) outgoing bottom wires. -/
theorem physicalCenteredWireLowerBound {p e q r : ℕ} {es : List ℕ+} [NeZero p]
    (hp : p.Prime) (hq : 4 ≤ q) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r)
    (g : ZMod p → ℝ) (hg : ∀ z, |g z| ≤ 1) (hzero : (𝔼 z, g z) = 0)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ b₀ t : ℕ, 1 ≤ t ∧ ∀ (b : ℕ), b₀ ≤ b →
      ∀ {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
        [∀ g, Fintype (J g)], 2 * t ≤ Fintype.card I →
      ∀ (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool),
        (∀ g, LowerSignal q (F g)) → ∀ (test : ZMod (p ^ e) → ℝ), (∀ z, |test z| = 1) →
      ∀ (wt : ι → ℤ) (S : Finset ι) (offset : ℤ) (f : ι → (G → Bool) → Bool),
        (∀ j ∈ S, UpperSignal p G es (f j)) →
        γ ≤ (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
          g (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) *
            physicalOutput W F test wt S offset f w.1 w.2) →
        c * Fintype.card I * ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) ≤ Fintype.card (Σ g, J g) := by
  let gap := γ / 2
  have hgap : 0 < gap := half_pos hγ
  obtain ⟨t, ht, hdecay⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((lookupDecay_tendsto p).eventually (gt_mem_nhds (half_pos hgap)))).exists
  have hcap : 0 < lookupGradientCap p := by
    have := hp.pos
    unfold lookupGradientCap
    positivity
  let z := gap / lookupGradientCap p
  have hz : 0 < z := div_pos hgap hcap
  let A := Real.log 2 + e * Real.log p
  let C := Real.log (↑(2 * q) : ℝ) + e * Real.log p
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (Real.log_natCast_nonneg p)
  have hA : 0 ≤ A := add_nonneg (Real.log_pos (by norm_num)).le he
  have hC : 0 < C := add_pos_of_pos_of_nonneg (Real.log_pos (by
    exact_mod_cast (show 1 < 2 * q by omega))) he
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (4 * A / z ^ 2)))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(z ^ 2 / (4 * C)) ^ (1 / (r : ℝ)) / (2 * r), by positivity, b₀, t, ht, ?_⟩
  intro b hb I G ι J _ _ _ _ hB W F hF test htest wt S offset f hf hcorr
  have hκ := Real.log_natCast_nonneg (2 * q)
  have h := lookupCenteredWireBound hr (show t ≤ Fintype.card I by omega)
    (fun j => (W j).A) (fun j => (W j).live) (BottomWire.hoff W) (BottomWire.hprob W)
    (physicalOutput W F test wt S offset f) (fun _ _ => htest _) (add_nonneg hκ he)
    (fun i x => (physicalRows hq W F hF test wt S offset f hf i x).log_bound hp hκ hr hd)
    g hg hzero
  have hbound := hcorr.trans ((le_abs_self _).trans h)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hbound
  apply invertWireBound hr hB hA hC hz (by positivity) (Nat.cast_nonneg _) (hb₀ b hb)
  rw [show z = gap / lookupGradientCap p from rfl, div_le_iff₀ hcap, mul_comm _ (lookupGradientCap p)]
  rw [← add_assoc (Real.log 2) (e * Real.log p)] at hbound
  change lookupDecay p t < gap / 2 at hdecay
  unfold A C gap at *
  linarith only [hbound, hdecay]

end PrimeLookup
