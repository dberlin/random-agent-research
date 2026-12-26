module

public import LookupLower
public import LookupPhysical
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

/-- The physical second layer. The parameter q bounds all group orders and
may also be used for the local code alphabets of thresholds and symmetric gates. -/
inductive LowerSignal (q : ℕ) : {J : Type} → [Fintype J] → ((J → Bool) → Bool) → Prop where
  | threshold {J : Type} [Fintype J] (w : J → ℝ) (t : ℝ) :
      LowerSignal q (thresholdGate w t)
  | symmetric {J : Type} [Fintype J] (test : ℕ → Bool) :
      LowerSignal q (symmetricGate (J := J) test)
  | group {J A : Type} [Fintype J] [Fintype A] [AddCommGroup A]
      (w : J → A) (b : A) (S : Set A) (h : Fintype.card A ≤ q) :
      LowerSignal q (groupGate w b S)
  | skip : LowerSignal q (fun x : Unit → Bool => x ())

theorem LowerSignal.budget {J : Type} [Fintype J] {q : ℕ} {F : (J → Bool) → Bool}
    (h : LowerSignal q F) (hq : 4 ≤ q) : GateBudget q F := by
  cases h with
  | threshold w t => exact gateBudget_threshold w t (by omega)
  | symmetric test => exact gateBudget_symmetric test hq
  | group w b S h => exact gateBudget_group w b S h
  | skip => exact gateBudget_skip (by omega)

theorem UpperSignal.relabel {p : ℕ} {α β : Type} {es : List ℕ+} {f : (α → Bool) → Bool}
    (hf : UpperSignal p α es f) (proj : α → β) :
    UpperSignal p β es (fun x => f (fun j => x (proj j))) := by
  induction hf with
  | input i => exact .input (proj i)
  | constant es b => exact .constant es b
  | compl _ ih => exact .compl ih
  | skip a _ ih => exact .skip a ih
  | @gate a es ι g w S c f _ ih =>
    exact .gate a g w S c (fun j x => f j (fun u => x (proj u))) ih

section Physical

variable {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
  [∀ g, Fintype (J g)] {b p e q : ℕ} {es : List ℕ+}

/-- Each pin of each second-layer gate, including an identity skip, accounts
for a distinct outgoing occurrence. The upper circuit can share these signals. -/
noncomputable def physicalOutput (W : (Σ g, J g) → BottomWire I b)
    (F : ∀ g, (J g → Bool) → Bool) (test : ZMod (p ^ e) → ℝ)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) : ℝ :=
  test ((c : ZMod (p ^ e)) + ∑ j ∈ S, (wt j : ZMod (p ^ e)) *
    (f j (fun g => F g (fun a => (W ⟨g, a⟩).eval y x))).toNat)

theorem physicalRows (hq : 4 ≤ q) (W : (Σ g, J g) → BottomWire I b)
    (F : ∀ g, (J g → Bool) → Bool) (hF : ∀ g, LowerSignal q (F g))
    (test : ZMod (p ^ e) → ℝ) (wt : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (G → Bool) → Bool) (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (i : I) (x : I → Fin b → Bool) :
    RowPresentation p e es (Real.log (↑(2 * q) : ℝ))
      (liveCount (fun j => (W j).live) i x) (physicalOutput W F test wt S c f) i x := by
  let L := BottomWire.liveSet W i x
  let bot := fun y u j => (W j).eval y (Function.update x i u)
  obtain ⟨α, β, K, iα, iβ, iK, proj, decode, hm, hK, rows⟩ :=
    lowerRows (show 1 ≤ q by omega) L bot (BottomWire.known W i x) (by
      intro y
      obtain ⟨k, v, hv⟩ := BottomWire.rows W i x y
      refine ⟨k, v, ?_⟩
      intro u j
      unfold bot L
      rw [hv u j]
      by_cases hj : j ∈ BottomWire.liveSet W i x <;> simp [hj])
      F (fun g => (hF g).budget hq)
  refine RowPresentation.intro test wt S c (fun j z => f j (fun g => z (proj g)))
    (fun j hj => (hf j hj).relabel proj) decode ?_ hm ?_
  · intro y
    obtain ⟨k, w, hw⟩ := rows y
    refine ⟨k, w, ?_⟩
    funext u
    have he := funext (hw u)
    change (fun g => F g (fun a => (W ⟨g, a⟩).eval y (Function.update x i u))) = _ at he
    unfold physicalOutput upperRow
    rw [he]
  · obtain ⟨k, _, _⟩ := rows (fun _ => false)
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨k⟩
    rw [← mul_pow] at hK
    have hlog := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < Fintype.card K)
      (Nat.cast_le.mpr hK)
    rw [Nat.cast_pow, Real.log_pow, mul_comm] at hlog
    exact hlog

/-- Finite uniform advantage bound for the physical mixed second layer and
prime-power upper circuit. There are no survival, codebook or row-count premises. -/
theorem physicalWireBound [NeZero p] {r t : ℕ} (hp : p.Prime) (hq : 4 ≤ q)
    (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r) (ht : t ≤ Fintype.card I)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerSignal q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) {δ : ℝ}
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if target (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) =
        physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ) else 1) ≤ 1/2 - δ) :
    2 * δ ≤ |𝔼 x, target x| + 2 * lookupDecay p t + lookupGradientCap p *
      Real.sqrt (2 * (Real.log 2 + (e * Real.log p + (Real.log (↑(2 * q) : ℝ) + e * Real.log p) *
        ((r : ℝ) * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)) ^ r)) /
          (2 : ℝ) ^ b) := by
  have h := lookupEncodedWireBound hp hr hd ht (fun j => (W j).A) (fun j => (W j).live)
    (BottomWire.hoff W) (BottomWire.hprob W) (physicalOutput W F test wt S c f)
    (fun _ _ => htest _) (Real.log_natCast_nonneg (2 * q))
    (physicalRows hq W F hF test wt S c f hf) target htarget herr
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

end Physical

end PrimeLookup
