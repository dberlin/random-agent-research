module

public import LookupCovariance
public import LookupEntropy

@[expose] public section

namespace PrimeLookup

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

section Abstract

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] {p : ℕ}

/-- The sum of all lookups modulo `p`. -/
def lookupTotal (w : (U → Bool) × (I → U)) : ZMod p := ∑ i, if w.1 (w.2 i) then 1 else 0

theorem centeredRow_one [Nonempty U] (i : I) :
    centeredRow (fun (_ : U → Bool) (_ : I → U) => (1 : ℝ)) i = 0 := by
  have h : ∀ y : U → Bool, (𝔼 u, (lookupBit (y u) - tableMean y)) = 0 := by
    intro y
    simp only [Finset.expect_sub_distrib, Fintype.expect_const]
    unfold tableMean
    exact sub_self _
  simp only [centeredRow, mul_one, h, abs_zero, Finset.expect_const_zero]

omit [Fintype I] in
theorem lookupRowCount_comp_le (V : (U → Bool) → (I → U) → ℝ) (φ : ℝ → ℝ) (i : I)
    (x : I → U) : lookupRowCount (fun y x => φ (V y x)) i x ≤ lookupRowCount V i x := by
  unfold lookupRowCount
  have h : (fun (y : U → Bool) u => φ (V y (Function.update x i u))) =
      (fun (r : U → ℝ) u => φ (r u)) ∘ (fun y u => V y (Function.update x i u)) := rfl
  rw [h, ← Finset.image_image]
  exact Finset.card_image_le

private theorem abs_three {a b c α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |a + b - c * α| ≤ |a| + |b| + |c| := by
  have h1 := abs_sub (a + b) (c * α)
  have h2 := abs_add_le a b
  have h3 : |c * α| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact mul_le_of_le_one_right (abs_nonneg _) hα1
  linarith

/-- The covariance of the centred target with a `[0,1]`-valued event: the selected
addresses pay their centred row correlations, and the rest is exponentially small. -/
theorem covariance_le [NeZero p] [Nonempty U] (f : ZMod p → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (s : Finset I) (V : (U → Bool) → (I → U) → ℝ) (h0 : ∀ y x, 0 ≤ V y x)
    (h1 : ∀ y x, V y x ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ s, centeredRow V i ≤ R) :
    |𝔼 w : (U → Bool) × (I → U), (f (lookupTotal w) -
        𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) * V w.1 w.2| ≤
      2 * tiltCap p * R + (2 * tiltDecay p s.card + 2 * tiltDecay p (Fintype.card I) +
        8 * Real.exp (-(Fintype.card U : ℝ) / 8)) ∧
    |(𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) - 𝔼 z, f z| ≤
      2 * tiltDecay p (Fintype.card I) + 4 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
  let g : (U → Bool) × (I → U) → ℝ := fun w => goodInd w.1
  let D : (U → Bool) × (I → U) → ℝ := fun w => f (lookupTotal w) - 𝔼 z, f z
  let v : (U → Bool) × (I → U) → ℝ := fun w => V w.1 w.2
  have hg0 : ∀ w, 0 ≤ g w := fun w => goodInd_nonneg _
  have hg1 : ∀ w, g w ≤ 1 := fun w => goodInd_le_one _
  have hμ : |𝔼 z, f z| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ => hf z)
  have hD : ∀ w, |D w| ≤ 2 := fun w => (abs_sub _ _).trans (by linarith [hf (lookupTotal w)])
  have hbad : (𝔼 w : (U → Bool) × (I → U), (1 - g w)) ≤
      2 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
    have h := badTable_prob (U := U)
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simpa only [g, Fintype.expect_const] using h
  have hdis : ∀ i ∈ s.toList, i ∉ sᶜ.toList := by
    intro i hi
    exact fun hj => (mem_compl.mp (mem_toList.mp hj)) (mem_toList.mp hi)
  have hA := goodCovariance_le f hf sᶜ.toList s.toList s.nodup_toList hdis V h0 h1 hR
    (fun i hi => hr i (mem_toList.mp hi))
  have hB := goodCovariance_le f hf [] (univ : Finset I).toList (nodup_toList _)
    (fun _ _ => List.not_mem_nil) (fun (_ : U → Bool) (_ : I → U) => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (R := 0) le_rfl
    (fun i _ => (centeredRow_one i).le)
  have e1 : ∀ w : (U → Bool) × (I → U),
      lookupSum (p := p) (w.1 ∘ w.2) (sᶜ.toList ++ s.toList) = lookupTotal w :=
    fun w => lookupSum_partition _ s
  have e2 : ∀ w : (U → Bool) × (I → U),
      lookupSum (p := p) (w.1 ∘ w.2) ([] ++ (univ : Finset I).toList) = lookupTotal w := by
    intro w
    simp [lookupSum, lookupTotal, Finset.sum_map_toList]
  simp only [e1, length_toList] at hA
  simp only [e2, length_toList, card_univ, mul_one, mul_zero, add_zero] at hB
  have hbad1 : |𝔼 w, (1 - g w) * D w * v w| ≤ 4 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
    refine (Finset.abs_expect_le _ _).trans ?_
    have hpt : ∀ w, |(1 - g w) * D w * v w| ≤ 2 * (1 - g w) := by
      intro w
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg1 w)),
        abs_of_nonneg (h0 w.1 w.2)]
      have a1 := mul_le_mul_of_nonneg_left (hD w) (sub_nonneg.mpr (hg1 w))
      have a2 := mul_le_mul_of_nonneg_left (h1 w.1 w.2)
        (mul_nonneg (sub_nonneg.mpr (hg1 w)) (abs_nonneg (D w)))
      linarith
    refine (Finset.expect_le_expect fun w _ => hpt w).trans ?_
    rw [← Finset.mul_expect]
    linarith
  have hbad2 : |𝔼 w, (1 - g w) * D w| ≤ 4 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
    refine (Finset.abs_expect_le _ _).trans ?_
    have hpt : ∀ w, |(1 - g w) * D w| ≤ 2 * (1 - g w) := by
      intro w
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg1 w))]
      have a1 := mul_le_mul_of_nonneg_left (hD w) (sub_nonneg.mpr (hg1 w))
      linarith
    refine (Finset.expect_le_expect fun w _ => hpt w).trans ?_
    rw [← Finset.mul_expect]
    linarith
  have hν : (𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) - 𝔼 z, f z =
      (𝔼 w, g w * D w) + 𝔼 w, (1 - g w) * D w := by
    rw [← Finset.expect_add_distrib]
    have e : ∀ w, g w * D w + (1 - g w) * D w = f (lookupTotal w) - 𝔼 z, f z := by
      intro w
      simp only [D]
      ring
    simp only [e]
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
  have hν' : |(𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) - 𝔼 z, f z| ≤
      2 * tiltDecay p (Fintype.card I) + 4 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
    rw [hν]
    exact (abs_add_le _ _).trans (add_le_add hB hbad2)
  refine ⟨?_, hν'⟩
  have hα0 : 0 ≤ 𝔼 w, v w := Finset.expect_nonneg fun w _ => h0 _ _
  have hα1 : (𝔼 w, v w) ≤ 1 := Finset.expect_le Finset.univ_nonempty fun w _ => h1 _ _
  have e3 : ∀ w : (U → Bool) × (I → U), (f (lookupTotal w) -
      𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) * V w.1 w.2 =
      g w * D w * v w + (1 - g w) * D w * v w -
        ((𝔼 w' : (U → Bool) × (I → U), f (lookupTotal w')) - 𝔼 z, f z) * v w := by
    intro w
    simp only [D, v]
    ring
  simp only [e3]
  rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]
  refine (abs_three hα0 hα1).trans ?_
  have hA' : |𝔼 w, g w * D w * v w| ≤ 2 * tiltDecay p s.card + 2 * tiltCap p * R := hA
  linarith

end Abstract

section Physical

variable {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
  [∀ g, Fintype (J g)] {b p e q r : ℕ} {es : List ℕ+}

/-- The description cost per live wire in nats, on restrictions with a live wire. -/
def finiteCost (p e q : ℕ) : ℝ := Real.log 2 * (1 + lookupA p e + lookupC p e q)

/-- The mixing and exceptional-table error, exponentially small in the number of
addresses. -/
def finiteError (p b B t : ℕ) : ℝ :=
  2 * tiltDecay p t + 2 * tiltDecay p B + 8 * Real.exp (-(2 : ℝ) ^ b / 8)

theorem physicalOutput_update_of_no_live (W : (Σ g, J g) → BottomWire I b)
    (F : ∀ g, (J g → Bool) → Bool) (test : ZMod (p ^ e) → ℝ)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (i : I) (x : I → Fin b → Bool)
    (h0 : liveCount (fun j => (W j).live) i x = 0) (y : (Fin b → Bool) → Bool)
    (u : Fin b → Bool) :
    physicalOutput W F test wt S c f y (Function.update x i u) =
      physicalOutput W F test wt S c f y x := by
  have hnl : ∀ j, ¬ (W j).live i x := by
    intro j hj
    have hm : j ∈ (Finset.univ.filter fun e => (W e).live i x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    unfold liveCount at h0
    rw [Finset.card_eq_zero.mp h0] at hm
    exact absurd hm (Finset.notMem_empty _)
  have he : ∀ j, (W j).eval y (Function.update x i u) = (W j).eval y x :=
    fun j => (W j).eval_update_of_not_live i x (hnl j) y u
  unfold physicalOutput
  simp only [he]

theorem lookupA_nonneg (hp : p.Prime) : 0 ≤ lookupA p e := by
  unfold lookupA
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hp.one_lt.le))

theorem lookupC_nonneg (hp : p.Prime) (hq : 1 ≤ q) : 0 ≤ lookupC p e q := by
  have hκ : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (by exact_mod_cast hq)
  have := lookupA_nonneg (e := e) hp
  unfold lookupC
  linarith

theorem finiteCost_pos (hp : p.Prime) (hq : 1 ≤ q) : 0 < finiteCost p e q := by
  have h1 := lookupA_nonneg (e := e) hp
  have h2 := lookupC_nonneg (e := e) hp hq
  unfold finiteCost
  exact mul_pos (Real.log_pos one_lt_two) (by linarith)

/-- The covariance inequality in the proof of Theorem 6, for the physical circuit:
`φ ∘ V` is any `[0,1]`-valued event read off the circuit output. -/
theorem physicalCovariance [NeZero p] (hp : p.Prime) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : lookupDegree p es (e - 1) ≤ r) {t : ℕ} (ht : t ≤ Fintype.card I)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, GateBudget q (F g)) (test : ZMod (p ^ e) → ℝ)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (φ : ℝ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z, φ z ≤ 1)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| ≤ 1) :
    |𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool), (target (lookupTotal w) -
        𝔼 w' : ((Fin b → Bool) → Bool) × (I → Fin b → Bool), target (lookupTotal w')) *
        φ (physicalOutput W F test wt S c f w.1 w.2)| ≤
      2 * tiltCap p * Real.sqrt (finiteCost p e q *
        (lookupK r * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)) ^ r *
        (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
          φ (physicalOutput W F test wt S c f w.1 w.2)) / (2 * (2 : ℝ) ^ b)) +
      finiteError p b (Fintype.card I) t := by
  let live := fun (j : Σ g, J g) => (W j).live
  let V := physicalOutput W F test wt S c f
  let Ev : ((Fin b → Bool) → Bool) → (I → Fin b → Bool) → ℝ := fun y x => φ (V y x)
  let X := lookupK r * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)
  obtain ⟨s, hs, hcheap⟩ := exists_cheap_subset
    (fun i => liveMoment r live i ^ (1 / (r : ℝ)))
    (fun i => Real.rpow_nonneg (liveMoment_nonneg r live i) _)
    (sum_liveMoment_le_K hr (fun j => (W j).A) live (BottomWire.hoff W) (BottomWire.hprob W)) ht
  have hmom : ∀ i ∈ s, liveMoment r live i ≤ X ^ r := by
    intro i hi
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (liveMoment_nonneg r live i) _)
      (hcheap i hi) r
    rwa [one_div (r : ℝ), Real.rpow_inv_natCast_pow (liveMoment_nonneg r live i) (by omega)]
      at hpow
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA := lookupA_nonneg (e := e) hp
  have hC := lookupC_nonneg (e := e) hp hq
  have hc1 := finiteCost_pos (e := e) hp hq
  have hcard : (Fintype.card (Fin b → Bool) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hα0 : 0 ≤ 𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool), Ev w.1 w.2 :=
    Finset.expect_nonneg fun w _ => hφ0 _
  have hrow : ∀ i ∈ s, centeredRow Ev i ≤ Real.sqrt (finiteCost p e q * X ^ r *
      (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool), Ev w.1 w.2) /
        (2 * (2 : ℝ) ^ b)) := by
    intro i hi
    have hle := centeredRow_le Ev (fun _ _ => hφ0 _) (fun _ _ => hφ1 _) i
      (fun x => finiteCost p e q * (liveCount live i x : ℝ) ^ r)
      (fun x => mul_nonneg hc1.le (by positivity)) (by
        intro x
        by_cases hm : liveCount live i x = 0
        · left
          intro y u u'
          simp only [Ev, V]
          rw [physicalOutput_update_of_no_live W F test wt S c f i x hm y u,
            physicalOutput_update_of_no_live W F test wt S c f i x hm y u']
        · right
          have hpos : 0 < (lookupRowCount Ev i x : ℝ) := by
            exact_mod_cast card_pos.mpr
              (univ_nonempty.image (fun y a => Ev y (Function.update x i a)))
          have hcomp : Real.log (lookupRowCount Ev i x) ≤ Real.log (lookupRowCount V i x) :=
            Real.log_le_log hpos (by exact_mod_cast lookupRowCount_comp_le V φ i x)
          have hbits := (physicalRowCount_logb hp hq W F hF test wt S c f hf i x).trans
            (rowCost_le hq hr hd _)
          have hle : Real.log (lookupRowCount V i x) =
              Real.log 2 * Real.logb 2 (lookupRowCount V i x) := by
            unfold Real.logb
            field_simp
          have hnat : Real.log (lookupRowCount V i x) ≤ Real.log 2 *
              (lookupA p e + lookupC p e q * (liveCount live i x : ℝ) ^ r) := by
            rw [hle]
            exact mul_le_mul_of_nonneg_left hbits h2.le
          have hm1 : (1 : ℝ) ≤ (liveCount live i x : ℝ) ^ r :=
            one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
          have h3 : 1 + lookupA p e + lookupC p e q * (liveCount live i x : ℝ) ^ r ≤
              (1 + lookupA p e + lookupC p e q) * (liveCount live i x : ℝ) ^ r := by
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lookupA p e)
              (sub_nonneg.mpr hm1)]
          have h4 := mul_le_mul_of_nonneg_left h3 h2.le
          unfold finiteCost
          rw [mul_assoc]
          linarith)
    refine hle.trans (Real.sqrt_le_sqrt ?_)
    rw [← Finset.mul_expect, ← liveMoment_eq_expect, hcard]
    have h5 := mul_le_mul_of_nonneg_left (hmom i hi) hc1.le
    have h6 := mul_le_mul_of_nonneg_right h5 hα0
    exact div_le_div_of_nonneg_right h6 (by positivity)
  have hcov := (covariance_le target htarget s Ev (fun _ _ => hφ0 _) (fun _ _ => hφ1 _)
    (Real.sqrt_nonneg _) hrow).1
  rw [hs, hcard] at hcov
  exact hcov

end Physical

section Algebra

/-- From uniform agreement to a covariance: orient the majority constant `σ` and test
against the event of disagreeing with it. -/
theorem advantage_cov {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F V : Ω → ℝ)
    (hF : ∀ x, |F x| = 1) (hV : ∀ x, |V x| = 1) {δ : ℝ}
    (herr : (𝔼 x, if F x = V x then (0 : ℝ) else 1) ≤ 1 / 2 - δ) :
    ∃ φ : ℝ → ℝ, (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧
      2 * δ - |𝔼 x, F x| ≤ -2 * |𝔼 x, F x| * (𝔼 x, φ (V x)) +
        2 * |𝔼 x, (F x - 𝔼 y, F y) * φ (V x)| := by
  set ν := 𝔼 x, F x with hν
  let σ : ℝ := if 0 ≤ ν then 1 else -1
  have hσν : σ * ν = |ν| := by
    by_cases h : 0 ≤ ν
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (not_le.mp h)]
  have hσ : |σ| = 1 := by by_cases h : 0 ≤ ν <;> simp [σ, h]
  let φ : ℝ → ℝ := fun z => if z = σ then 0 else 1
  refine ⟨φ, fun z => by by_cases h : z = σ <;> simp [φ, h],
    fun z => by by_cases h : z = σ <;> simp [φ, h], ?_⟩
  have hsign : ∀ x, V x = σ * (1 - 2 * φ (V x)) := by
    intro x
    rcases (abs_eq zero_le_one).mp (hV x) with a | a <;>
      rcases (abs_eq zero_le_one).mp hσ with b | b <;> simp [φ, a, b] <;> norm_num
  have herr' : ∀ x, (if F x = V x then (0 : ℝ) else 1) = (1 - F x * V x) / 2 := by
    intro x
    rcases (abs_eq zero_le_one).mp (hF x) with a | a <;>
      rcases (abs_eq zero_le_one).mp (hV x) with b | b <;> simp [a, b] <;> norm_num
  have hFV : 2 * δ ≤ 𝔼 x, F x * V x := by
    simp only [herr'] at herr
    rw [← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const] at herr
    linarith
  set α := 𝔼 x, φ (V x)
  set cov := 𝔼 x, (F x - ν) * φ (V x)
  have hpt : ∀ x, F x * V x = σ * F x - 2 * σ * ((F x - ν) * φ (V x)) -
      2 * (σ * ν) * φ (V x) := by
    intro x
    conv_lhs => rw [hsign x]
    ring
  have hE : (𝔼 x, F x * V x) = σ * ν - 2 * σ * cov - 2 * (σ * ν) * α := by
    simp only [hpt, Finset.expect_sub_distrib, ← Finset.mul_expect]
    rfl
  rw [hσν] at hE
  have hc : -(2 * σ * cov) ≤ 2 * |cov| := by
    have := neg_abs_le (σ * cov)
    rw [abs_mul, hσ, one_mul] at this
    linarith
  linarith

/-- The quadratic optimisation in `√α`, with the error absorbed. -/
theorem finite_algebra {Γ n α Y ε : ℝ} (hΓ : 0 < Γ) (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε0 : 0 ≤ ε) (hεY : ε ≤ Y) (hεY2 : ε ≤ Y ^ 2)
    (h : Γ ≤ -2 * n * α + 2 * (Y * Real.sqrt α + ε)) : Γ * (Γ + n) ≤ 19 * Y ^ 2 := by
  set a := Real.sqrt α with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg α
  have ha2 : a ^ 2 = α := Real.sq_sqrt hα0
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.sqrt_le_one.mpr hα1
  have hY : 0 ≤ Y := hε0.trans hεY
  rw [← ha2] at h
  have h1 : Γ ≤ 4 * Y := by nlinarith [mul_nonneg hn0 (sq_nonneg a)]
  have h2 : Γ * n ≤ Y ^ 2 / 2 + 2 * ε := by
    have hq := sq_nonneg (Y - 2 * n * a)
    nlinarith [mul_le_mul_of_nonneg_left h hn0, mul_nonneg hε0 (sub_nonneg.mpr hn1)]
  nlinarith

/-- Undo the moment power. -/
theorem invert_power {r : ℕ} (hr : 1 ≤ r) {K B W Q : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hW : 0 ≤ W) (hQ : 0 ≤ Q) (h : Q ≤ K * (W / B) ^ r) :
    (1 / K) ^ (1 / (r : ℝ)) * B * Q ^ (1 / (r : ℝ)) ≤ W := by
  have hx : 0 ≤ W / B := div_nonneg hW hB.le
  have h1 : Q / K ≤ (W / B) ^ r := by rw [div_le_iff₀ hK]; linarith
  have hroot := Real.rpow_le_rpow (div_nonneg hQ hK.le) h1 (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [one_div (r : ℝ), Real.pow_rpow_inv_natCast hx (by omega), div_eq_mul_one_div Q K,
    Real.mul_rpow hQ (by positivity), ← one_div] at hroot
  have := mul_le_mul_of_nonneg_left hroot hB.le
  rw [mul_div_cancel₀ _ hB.ne'] at this
  linarith [this]

end Algebra

section Bias

variable {p : ℕ}

/-- `∑_z f(z) = p - 2k` for a sign predicate, `k` the number of negative values. -/
theorem sign_sum_eq (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1) [NeZero p] :
    ∑ z, f z = (p : ℝ) - 2 * ((univ.filter fun z => f z ≠ 1).card : ℝ) := by
  have hpt : ∀ z, f z = 1 - 2 * (if f z ≠ 1 then (1 : ℝ) else 0) := by
    intro z
    rcases (abs_eq zero_le_one).mp (hf z) with a | a
    · simp [a]
    · rw [a]; norm_num
  rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp [ZMod.card]

/-- For odd `p` a sign predicate has `|μ| ≥ 1/p`. -/
theorem odd_mean_ge (hp : p.Prime) (hp2 : p ≠ 2) (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    1 / (p : ℝ) ≤ |𝔼 z, f z| := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sign_sum_eq f hf, abs_div, abs_of_pos hp0]
  apply div_le_div_of_nonneg_right _ hp0.le
  set k := (univ.filter fun z => f z ≠ 1).card
  have hne : (p : ℤ) - 2 * k ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := hodd
    omega
  have h1 : (1 : ℤ) ≤ |(p : ℤ) - 2 * k| := Int.one_le_abs hne
  have : ((|(p : ℤ) - 2 * k| : ℤ) : ℝ) = |(p : ℝ) - 2 * k| := by push_cast; rfl
  rw [← this]
  exact_mod_cast h1

/-- A nonconstant sign predicate has `|μ| ≤ 1 - 2/p`. -/
theorem nonconstant_mean_le [NeZero p] (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1)
    (hn : ∃ x y, f x ≠ f y) : |𝔼 z, f z| ≤ 1 - 2 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sign_sum_eq f hf, abs_div, abs_of_pos hp0]
  obtain ⟨x, y, hxy⟩ := hn
  set S := univ.filter fun z => f z ≠ 1
  have hk1 : 1 ≤ S.card := by
    apply Finset.card_pos.mpr
    by_cases hx : f x = 1
    · exact ⟨y, by simp [S]; intro hy; exact hxy (hx.trans hy.symm)⟩
    · exact ⟨x, by simp [S, hx]⟩
  have hk2 : S.card ≤ p - 1 := by
    have hlt : S.card < (univ : Finset (ZMod p)).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have hx := Finset.ext_iff.mp he x
      have hy := Finset.ext_iff.mp he y
      simp [S] at hx hy
      rcases (abs_eq zero_le_one).mp (hf x) with a | a <;>
        rcases (abs_eq zero_le_one).mp (hf y) with b | b <;> simp_all
    rw [Finset.card_univ, ZMod.card] at hlt
    omega
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hk1' : (1 : ℝ) ≤ S.card := by exact_mod_cast hk1
  have hk2' : (S.card : ℝ) ≤ p - 1 := by
    have : ((p - 1 : ℕ) : ℝ) = p - 1 := by push_cast [Nat.cast_sub hp1]; ring
    rw [← this]; exact_mod_cast hk2
  have he : (1 - 2 / (p : ℝ)) * p = p - 2 := by field_simp
  rw [div_le_iff₀ hp0, he, abs_le]
  constructor <;> linarith

end Bias

end

end PrimeLookup
