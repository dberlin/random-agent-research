module

public import Basic
public import RefinedDefs
public import FirstStage
public import SliceCross

@[expose] public section

/-! # Theorem 4: the finite argument (paper, "A refined recurrence on the slice")

`refined_finite`: under the model hypotheses of Theorem 1 and the explicit numerical
hypotheses `RefinedParams` (thresholds `t`, sample sizes `m`, cap `h`, parameter `ε`),
a cost bound `T` is impossible.  The proof balances with `λ = 1 + ε`, `ζ = γ = ε`, takes a
good set `F` of slice probability at least `1/2` (two Markov steps), and covers `F` by
first-crossing events whose slice probabilities are bounded stage by stage:
stage 1 by the nonadaptive simulation (`nonadaptive_slice_crossing`, applied to the
modified first-batch test), stages `k ≥ 2` and the output stage by the finite simulation of
Theorem 2 on the slice (`slice_crossing`). -/

namespace AdaptiveSearch

open Finset

/-! ## The profile coefficient for general increasing thresholds -/

/-- Summation by parts: for a cumulative profile `D` with `D 0 = 0` bounded by `u`, and
nonincreasing nonnegative weights `c`, `∑_{ℓ<r} (D_{ℓ+1} - D_ℓ) c_ℓ ≤ ∑_{ℓ<r} u_{ℓ+1} c_ℓ`. -/
theorem abel_profile (D u c : ℕ → ℝ) (hD0 : D 0 = 0) (hDm : ∀ ℓ, D ℓ ≤ D (ℓ + 1))
    (r : ℕ) (hDu : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r → D ℓ ≤ u ℓ) (hc0 : ∀ ℓ, 0 ≤ c ℓ)
    (hca : ∀ ℓ, ℓ + 1 < r → c (ℓ + 1) ≤ c ℓ) :
    ∑ ℓ ∈ range r, (D (ℓ + 1) - D ℓ) * c ℓ ≤ ∑ ℓ ∈ range r, u (ℓ + 1) * c ℓ := by
  have hDnn : ∀ ℓ, 0 ≤ D ℓ := by
    intro ℓ
    induction ℓ with
    | zero => rw [hD0]
    | succ ℓ ih => exact ih.trans (hDm ℓ)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  have key : ∀ j, 1 ≤ j → j ≤ r → ∑ ℓ ∈ range j, (D (ℓ + 1) - D ℓ) * c ℓ ≤
      ∑ ℓ ∈ range j, u (ℓ + 1) * c ℓ - (u j - D j) * c (j - 1) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      simp [hD0]
      linarith
    | succ j hj ih =>
      intro hjr
      have ih' := ih (by omega)
      rw [sum_range_succ, sum_range_succ]
      have hcj : c j ≤ c (j - 1) := by
        have := hca (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      have hu := hDu j hj (by omega)
      have h1 := mul_le_mul_of_nonneg_left hcj (sub_nonneg.2 hu)
      have h2 := mul_nonneg (hDnn j) (hc0 j)
      have h4 := mul_nonneg (sub_nonneg.2 hu) (hc0 j)
      simp only [Nat.add_sub_cancel]
      linarith
  have h := key r hr le_rfl
  have hu := hDu r hr le_rfl
  have h3 := mul_nonneg (sub_nonneg.2 hu) (hc0 (r - 1))
  linarith

theorem sigmaS_eq (t : ℕ → ℝ) (k : ℕ) :
    sigmaS t k = ∑ ℓ ∈ range (k - 1), Real.sqrt (t (ℓ + 1) / t k) := by
  unfold sigmaS
  rw [sum_Ico_eq_sum_range]
  exact sum_congr rfl fun ℓ _ => by rw [add_comm]

theorem sigmaS_nonneg (t : ℕ → ℝ) (k : ℕ) : 0 ≤ sigmaS t k :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The profile coefficient of Theorem 2 for `δ_ℓ = √(t_{ℓ+1} t_k)` (`ℓ + 1 < k`),
`δ_{k-1} = 0`, at a point where the cumulative loads `D_ℓ` are within `t_ℓ` for `ℓ ≤ k`. -/
theorem profile_general {t : ℕ → ℝ} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (htpos : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → 0 < t ℓ) (htm : ∀ ℓ, 1 ≤ ℓ → ℓ < k → t ℓ ≤ t (ℓ + 1))
    (D : ℕ → ℝ) (hD0 : D 0 = 0) (hDm : ∀ ℓ, D ℓ ≤ D (ℓ + 1))
    (hDt : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → D ℓ ≤ t ℓ) {r : ℕ} (hr : r < k) :
    Real.exp (∑ ℓ ∈ range r, (D (ℓ + 1) - D ℓ) /
        (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0)) *
      (1 / (m : ℝ) + ∑ ℓ ∈ range (r + 1),
          (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) + (D (r + 1) - D r)) ≤
      Cstage t m k := by
  have htk := htpos k hk le_rfl
  have hsq : ∀ ℓ, ℓ + 1 < k →
      Real.sqrt (t (ℓ + 1) * t k) = t k * Real.sqrt (t (ℓ + 1) / t k) := by
    intro ℓ hℓ
    have h1 := htpos (ℓ + 1) (by omega) (by omega)
    rw [show t (ℓ + 1) * t k = (t (ℓ + 1) / t k) * t k ^ 2 by field_simp,
      Real.sqrt_mul (div_pos h1 htk).le, Real.sqrt_sq htk.le]
    ring
  have hDnn : ∀ ℓ, 0 ≤ D ℓ := by
    intro ℓ
    induction ℓ with
    | zero => rw [hD0]
    | succ ℓ ih => exact ih.trans (hDm ℓ)
  -- exponent
  have hexp : ∑ ℓ ∈ range r, (D (ℓ + 1) - D ℓ) /
      (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) ≤ sigmaS t k := by
    have e1 : ∑ ℓ ∈ range r, (D (ℓ + 1) - D ℓ) /
        (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) =
        ∑ ℓ ∈ range r, (D (ℓ + 1) - D ℓ) * (1 / Real.sqrt (t (ℓ + 1) * t k)) := by
      refine sum_congr rfl fun ℓ hℓ => ?_
      rw [ite_eq_left (by have := mem_range.1 hℓ; omega)]
      ring
    rw [e1]
    have hab := abel_profile D (fun ℓ => t ℓ) (fun ℓ => 1 / Real.sqrt (t (ℓ + 1) * t k)) hD0
      hDm r (fun ℓ h1 h2 => hDt ℓ h1 (by omega)) (fun ℓ => by positivity) (by
        intro ℓ hℓ
        have h1 := htpos (ℓ + 1) (by omega) (by omega)
        have h2 := htm (ℓ + 1) (by omega) (by omega)
        refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos h1 htk)) ?_
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h2 htk.le))
    refine hab.trans ?_
    rw [sigmaS_eq]
    have e2 : ∀ ℓ ∈ range r, t (ℓ + 1) * (1 / Real.sqrt (t (ℓ + 1) * t k)) =
        Real.sqrt (t (ℓ + 1) / t k) := by
      intro ℓ hℓ
      have hl : ℓ + 1 < k := by have := mem_range.1 hℓ; omega
      have h1 := htpos (ℓ + 1) (by omega) (by omega)
      rw [hsq ℓ hl]
      have hs : 0 < Real.sqrt (t (ℓ + 1) / t k) := Real.sqrt_pos.2 (div_pos h1 htk)
      have hss : Real.sqrt (t (ℓ + 1) / t k) ^ 2 = t (ℓ + 1) / t k :=
        Real.sq_sqrt (div_pos h1 htk).le
      have ht1 : t (ℓ + 1) = t k * Real.sqrt (t (ℓ + 1) / t k) ^ 2 := by
        rw [hss]; field_simp
      calc t (ℓ + 1) * (1 / (t k * Real.sqrt (t (ℓ + 1) / t k)))
          = (t k * Real.sqrt (t (ℓ + 1) / t k) ^ 2) *
              (1 / (t k * Real.sqrt (t (ℓ + 1) / t k))) := by rw [← ht1]
        _ = _ := by field_simp
    rw [sum_congr rfl e2]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun _ _ _ => Real.sqrt_nonneg _
  -- the δ sum
  have hdel : ∑ ℓ ∈ range (r + 1), (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) ≤
      t k * sigmaS t k := by
    calc ∑ ℓ ∈ range (r + 1), (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0)
        ≤ ∑ ℓ ∈ range (r + 1), t k *
            (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) / t k) else 0) :=
          sum_le_sum fun ℓ _ => by
            split_ifs with h
            · rw [hsq ℓ h]
            · simp
      _ ≤ ∑ ℓ ∈ range (k - 1 + 1), t k *
            (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) / t k) else 0) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun ℓ _ _ => mul_nonneg htk.le (by split_ifs <;> simp [Real.sqrt_nonneg])
      _ = t k * sigmaS t k := by
          rw [sum_range_succ, ite_eq_right (by omega), mul_zero, add_zero, sigmaS_eq, mul_sum]
          exact sum_congr rfl fun ℓ hℓ => by
            rw [ite_eq_left (by have := mem_range.1 hℓ; omega)]
  -- the current load
  have hcur : D (r + 1) - D r ≤ t k := by
    have h1 := hDt (r + 1) (by omega) (by omega)
    have h2 : ∀ j, r + 1 ≤ j → j ≤ k → t (r + 1) ≤ t j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih => exact fun hjk => (ih (by omega)).trans (htm j (by omega) (by omega))
    linarith [hDnn r, h2 k (by omega) le_rfl]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hinner : 0 ≤ 1 / (m : ℝ) + ∑ ℓ ∈ range (r + 1),
      (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) + (D (r + 1) - D r) := by
    have h1 : 0 ≤ ∑ ℓ ∈ range (r + 1),
        (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) :=
      sum_nonneg fun ℓ _ => by split_ifs <;> simp [Real.sqrt_nonneg]
    have h2 : 0 ≤ D (r + 1) - D r := sub_nonneg.2 (hDm r)
    positivity
  calc _ ≤ Real.exp (sigmaS t k) * (1 / (m : ℝ) + t k * sigmaS t k + t k) :=
        mul_le_mul (Real.exp_le_exp.2 hexp) (by linarith) hinner (Real.exp_pos _).le
    _ = Cstage t m k := by
        unfold Cstage
        field_simp
        ring

/-! ## Stage unions on the slice -/

/-- Markov's inequality for a finite weight function. -/
theorem markov_mass {Ω : Type*} [Fintype Ω] (μ g : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) {τ c : ℝ}
    (hτ : 0 < τ) (h : ∑ x, μ x * g x ≤ c) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ univ.filter (fun x => τ < g x), μ x ≤ c / τ := by
  rw [le_div_iff₀ hτ, sum_filter, sum_mul]
  refine le_trans (sum_le_sum fun x _ => ?_) h
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_left hx.le (hμ x)
  · rw [zero_mul]; exact mul_nonneg (hμ x) (hg x)

section Stages

variable {W K d : ℕ} {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
  {lam : ℝ} (hlam : 0 ≤ lam) {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)

/-- All live loads through batch `k` are within the thresholds `t`. -/
def prefOK4 (lam : ℝ) (p : Fin W → ℝ) (K : ℕ) (t : ℕ → ℝ) (k : ℕ) (x : Fin W → Bool) : Prop :=
  ∀ j, 0 < p j → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → prunedLoad 𝒜 lam p K j ℓ x ≤ t ℓ

noncomputable instance prefOK4.decidable (lam : ℝ) (p : Fin W → ℝ) (K : ℕ) (t : ℕ → ℝ)
    (k : ℕ) (x : Fin W → Bool) : Decidable (prefOK4 𝒜 lam p K t k x) :=
  Classical.propDecidable _

include hp in
/-- A stage `k ≥ 1` on the slice, through the finite simulation of Theorem 2 applied to the
first `k` batches of the pruned algorithm. -/
theorem slice_stage_union {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {t : ℕ → ℝ} {mm : ℕ}
    (hmm : 1 ≤ mm) (htpos : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → 0 < t ℓ)
    (htm : ∀ ℓ, 1 ≤ ℓ → ℓ < k → t ℓ ≤ t (ℓ + 1))
    (hK : ∑ j, p j = K) (hKW : K ≤ W) (hV : 0 < ∑ j, p j * (1 - p j))
    (F : Finset (Fin W → Bool)) (hF : ∀ x ∈ F, wt x = K ∧ 0 < bernLaw p x)
    {κ : ℝ} (hFκ : ∀ x ∈ F, ∑ j, p j * (1 - p j) * prunedLoad 𝒜 lam p K j d x ≤
      κ * ∑ j, p j * (1 - p j))
    (acc : {i // 0 < p i} → (Fin W → Bool) → ℝ)
    (b : {i // 0 < p i} → σ × (Fin d × Finset (Fin W) × Fin (W + 1) → Bool) →
      (Fin W → Bool) → Prop) [∀ i s x, Decidable (b i s x)]
    (hb : ∀ i s x y,
      (∀ j ∈ ((prunedAlg 𝒜 lam p K hlam hp).tree s).askedBefore k x, y j = x j) →
        (b i s y ↔ b i s x))
    (hacc : ∀ i x, acc i x =
      ∑ s, if b i s x then (prunedAlg 𝒜 lam p K hlam hp).q s else 0)
    {s a' Rr : ℝ} {f : {i // 0 < p i} → ℝ} (hmean : ∀ i, testMean (bernLaw p) (acc i) ≤ f i)
    (hfa : ∀ i, f i ≤ a') (hsum : ∑ i, f i ≤ Rr * a') (ha' : 0 < a')
    (hgap : Cstage t mm k ≤ s - a') :
    ∑ i, ∑ x ∈ univ.filter (fun x => x ∈ F ∧ s ≤ acc i x ∧ prefOK4 𝒜 lam p K t k x),
        sliceLaw p K x ≤
      Rr * Real.exp (Bstage κ (Real.log ((W : ℝ) - K + 1)) mm - psi s a' / Cstage t mm k) := by
  classical
  set PA := prunedAlg 𝒜 lam p K hlam hp with hPA
  have hpos := pbin_univ_pos hKW hp hK
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have htk := htpos k hk1 le_rfl
  have hC : 0 < Cstage t mm k := by
    unfold Cstage
    have hσ := sigmaS_nonneg t k
    have hm0 : (0 : ℝ) < mm := Nat.cast_pos.2 (by omega)
    positivity
  have hq0 := PA.q_nonneg
  have hq1 := PA.q_sum
  refine (weightedUnion (P := bernLaw p) (Q := sliceLaw p K) (t := acc)
    (E := fun i => univ.filter (fun x => x ∈ F ∧ s ≤ acc i x ∧ prefOK4 𝒜 lam p K t k x))
    (f := f) (s := s) (a := a') (R := Rr) (C := Cstage t mm k)
    (B := Bstage κ (Real.log ((W : ℝ) - K + 1)) mm) hP0 (sliceLaw_nonneg hp)
    (absCont_sliceLaw hpos)
    (fun i x => by
      rw [hacc]
      exact ⟨sum_nonneg fun s _ => by split_ifs; exacts [hq0 s, le_rfl],
        (sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hq0 s]).trans hq1.le⟩)
    (fun i x hx => (mem_filter.1 hx).2.2.1) ha' hC hgap hmean hfa hsum ?_).1
  intro i hE _
  have hfun : (fun x => ∑ s, if b i s x then PA.q s else 0) = acc i := (funext (hacc i)).symm
  have hCp : ∀ x ∈ univ.filter (fun x => x ∈ F ∧ s ≤ acc i x ∧ prefOK4 𝒜 lam p K t k x),
      ∀ j, 0 < p j → p j < 1 → ∀ r < k,
      Real.exp (∑ ℓ ∈ Finset.range r, (PA.trunc k).firstProb j ℓ x /
          (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0)) *
        (1 / (mm : ℝ) + ∑ ℓ ∈ Finset.range (r + 1),
          (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) +
            (PA.trunc k).firstProb j r x) ≤ Cstage t mm k := by
    intro x hx j hj _ r hr
    have hpre := (mem_filter.1 hx).2.2.2
    have hfp : ∀ ℓ, ℓ < k → (PA.trunc k).firstProb j ℓ x =
        prunedLoad 𝒜 lam p K j (ℓ + 1) x - prunedLoad 𝒜 lam p K j ℓ x := by
      intro ℓ hℓ
      have h0 : (PA.trunc k).firstProb j ℓ x = PA.firstProb j ℓ x := rfl
      rw [h0, hPA, prunedAlg_firstProb 𝒜 hlam hp (lt_of_lt_of_le hℓ hkd)]
      unfold prunedLoad
      rw [sum_range_succ]
      ring
    have H := profile_general hk1 hmm htpos htm (fun ℓ => prunedLoad 𝒜 lam p K j ℓ x)
      (by simp [prunedLoad]) (fun ℓ => prunedLoad_mono 𝒜 hlam hp j (Nat.le_succ ℓ) x)
      (fun ℓ h1 h2 => hpre j hj ℓ h1 h2) hr
    have e1 : ∀ ℓ ∈ range r, (PA.trunc k).firstProb j ℓ x /
          (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) =
        (prunedLoad 𝒜 lam p K j (ℓ + 1) x - prunedLoad 𝒜 lam p K j ℓ x) /
          (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) :=
      fun ℓ hℓ => by rw [hfp ℓ ((mem_range.1 hℓ).trans hr)]
    rw [sum_congr rfl e1, hfp r hr]
    exact H
  have hκp : ∀ x ∈ univ.filter (fun x => x ∈ F ∧ s ≤ acc i x ∧ prefOK4 𝒜 lam p K t k x),
      ∑ j, p j * (1 - p j) * (PA.trunc k).load j x ≤ κ * ∑ j, p j * (1 - p j) := by
    intro x hx
    refine le_trans (sum_le_sum fun j _ => ?_) (hFκ x (mem_filter.1 hx).2.1)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2))
    have h1 : (PA.trunc k).load j x =
        ∑ s', if j ∈ (PA.tree s').askedBefore k x then PA.q s' else 0 := rfl
    rw [h1, hPA, prunedAlg_askedBefore 𝒜 hlam hp hkd]
    exact prunedLoad_mono 𝒜 hlam hp j hkd x
  have key := slice_crossing (PA.trunc k) hk1 hp hK hKW hV _
    (fun x hx => hF x (mem_filter.1 hx).2.1) hE (b i) (hb i)
    (fun ℓ => if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0)
    (fun ℓ => by split_ifs <;> simp [Real.sqrt_nonneg])
    (fun ℓ hℓ => by
      simp only [hℓ, ↓reduceIte]
      exact Real.sqrt_pos.2 (mul_pos (htpos _ (by omega) (by omega)) htk))
    mm hmm hC.le hCp hκp
  have hq : (PA.trunc k).q = PA.q := rfl
  rw [hq, hfun] at key
  exact key

theorem askedBefore_one {ι A O : Type*} [DecidableEq ι] {d : ℕ} (T : BatchAlg ι A O d)
    (x : ι → A) : T.askedBefore 1 x = T.query 0 x := by
  rw [BatchAlg.askedBefore_succ, BatchAlg.askedBefore_zero, empty_union]

theorem query_zero_const {ι A O : Type*} {d : ℕ} (T : BatchAlg ι A O d) (x y : ι → A) :
    T.query 0 y = T.query 0 x :=
  T.query_consistent 0 x y fun _ h => absurd h (Nat.not_lt_zero _)

include hlam hp in
/-- Stage 1 on the slice: the modified first-batch test (seeds whose first batch exposes
more than a fraction `h` of the variance read nothing and reject), simulated by `m`
independent first batches. -/
theorem first_stage_union (hd : 2 ≤ d) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j)) {a h t2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hh0 : 0 < h)
    (hh1 : h ≤ 1) (hbal : ∀ i, 0 < p i → meanLoad 𝒜 lam p K i ≤ a) {Rr : ℝ}
    (hsum : ∑ j, meanLoad 𝒜 lam p K j ≤ Rr * a)
    (F : Finset (Fin W → Bool)) (hF : ∀ x ∈ F, wt x = K ∧ 0 < bernLaw p x)
    (mm : ℕ) (hmm : 1 ≤ mm) (hgap : Cfirst a mm ≤ t2 - a / h - a) :
    ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x => x ∈ F ∧ t2 ≤ prunedLoad 𝒜 lam p K i 2 x),
        sliceLaw p K x ≤
      Rr * Real.exp (Bfirst a h (Real.log ((W : ℝ) - K + 1)) mm -
        psi (t2 - a / h) a / Cfirst a mm) := by
  classical
  set PA := prunedAlg 𝒜 lam p K hlam hp with hPA
  set V := ∑ j, p j * (1 - p j) with hVdef
  have hv0 : ∀ j, 0 ≤ p j * (1 - p j) := fun j => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)
  have hpos := pbin_univ_pos hKW hp hK
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have hq0 := PA.q_nonneg
  have hq1 := PA.q_sum
  let x0 : Fin W → Bool := fun _ => false
  let Q0 : _ → Finset (Fin W) := fun s => (PA.tree s).query 0 x0
  let good : _ → Prop := fun s => ∑ j ∈ Q0 s, p j * (1 - p j) ≤ h * V
  let Q : _ → Finset (Fin W) := fun s => if good s then Q0 s else ∅
  let b : {i // 0 < p i} → _ → (Fin W → Bool) → Prop := fun i s x =>
    (i : Fin W) ∈ (PA.tree s).askedBefore 2 x ∧ good s
  let acc : {i // 0 < p i} → (Fin W → Bool) → ℝ := fun i x => ∑ s, if b i s x then PA.q s else 0
  -- the first batch load
  have hload1 : ∀ j, (∑ s, if j ∈ Q0 s then PA.q s else 0) = prunedLoad 𝒜 lam p K j 1 x0 := by
    intro j
    rw [← prunedAlg_askedBefore 𝒜 hlam hp (by omega : 1 ≤ d) j x0]
    refine sum_congr rfl fun s _ => ?_
    rw [askedBefore_one]
  have hl1 : ∀ j, 0 < p j → prunedLoad 𝒜 lam p K j 1 x0 ≤ a := fun j hj =>
    (prunedLoad_one_le_meanLoad 𝒜 hlam hp (by omega) j x0).trans (hbal j hj)
  -- the excluded seeds have mass at most a / h
  have hbad : (∑ s, if good s then 0 else PA.q s) ≤ a / h := by
    have hpt : ∀ s, (if good s then 0 else PA.q s) ≤
        PA.q s * (∑ j ∈ Q0 s, p j * (1 - p j)) / (h * V) := by
      intro s
      by_cases hg : good s
      · simp only [hg, ↓reduceIte]
        exact div_nonneg (mul_nonneg (hq0 s) (sum_nonneg fun j _ => hv0 j))
          (mul_pos hh0 hV).le
      · simp only [hg, ↓reduceIte]
        rw [le_div_iff₀ (mul_pos hh0 hV)]
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hg)) (hq0 s)
    refine (sum_le_sum fun s _ => hpt s).trans ?_
    rw [← sum_div, div_le_div_iff₀ (mul_pos hh0 hV) hh0]
    have e : ∑ s, PA.q s * ∑ j ∈ Q0 s, p j * (1 - p j) =
        ∑ j, p j * (1 - p j) * ∑ s, (if j ∈ Q0 s then PA.q s else 0) := by
      have e1 : ∀ s, PA.q s * ∑ j ∈ Q0 s, p j * (1 - p j) =
          ∑ j, p j * (1 - p j) * (if j ∈ Q0 s then PA.q s else 0) := by
        intro s
        simp only [mul_ite, mul_zero]
        rw [sum_ite_mem, univ_inter, mul_sum]
        exact sum_congr rfl fun j _ => mul_comm _ _
      rw [sum_congr rfl fun s _ => e1 s, sum_comm]
      exact sum_congr rfl fun j _ => by rw [mul_sum]
    rw [e]
    have h2 : ∑ j, p j * (1 - p j) * ∑ s, (if j ∈ Q0 s then PA.q s else 0) ≤ a * V := by
      rw [hVdef, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [hload1]
      rcases (hp j).1.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [mul_comm a]
        exact mul_le_mul_of_nonneg_left (hl1 j h0) (hv0 j)
    nlinarith [mul_le_mul_of_nonneg_right h2 hh0.le]
  -- acceptance bounds
  have hPAab : ∀ (i : Fin W) x,
      (∑ s, if i ∈ (PA.tree s).askedBefore 2 x then PA.q s else 0) =
        prunedLoad 𝒜 lam p K i 2 x := fun i x => prunedAlg_askedBefore 𝒜 hlam hp hd i x
  have hacc_le : ∀ (i : {i // 0 < p i}) x, acc i x ≤ prunedLoad 𝒜 lam p K i 2 x := by
    intro i x
    rw [← hPAab]
    show (∑ s, if b i s x then PA.q s else 0) ≤ _
    refine sum_le_sum fun s _ => ?_
    by_cases h1 : b i s x
    · have h2 : (i : Fin W) ∈ (PA.tree s).askedBefore 2 x := h1.1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]; split_ifs <;> simp [hq0 s]
  have hacc_ge : ∀ (i : {i // 0 < p i}) x, prunedLoad 𝒜 lam p K i 2 x - a / h ≤ acc i x := by
    intro i x
    rw [← hPAab]
    show _ ≤ (∑ s, if b i s x then PA.q s else 0)
    have hpt : ∀ s, (if (i : Fin W) ∈ (PA.tree s).askedBefore 2 x then PA.q s else 0) ≤
        (if b i s x then PA.q s else 0) + (if good s then 0 else PA.q s) := by
      intro s
      by_cases hg : good s
      · by_cases hm : (i : Fin W) ∈ (PA.tree s).askedBefore 2 x
        · have hb' : b i s x := ⟨hm, hg⟩
          simp only [hb', hg, hm, ↓reduceIte, add_zero, le_refl]
        · have hb' : ¬ b i s x := fun h => hm h.1
          simp only [hb', hm, ↓reduceIte]; split_ifs; linarith [hq0 s]
      · have hb' : ¬ b i s x := fun h => hg h.2
        simp only [hb', hg, ↓reduceIte, zero_add]
        split_ifs <;> simp [hq0 s]
    have := sum_le_sum fun s (_ : s ∈ univ) => hpt s
    rw [sum_add_distrib] at this
    linarith
  have hacc01 : ∀ i x, 0 ≤ acc i x ∧ acc i x ≤ 1 := fun i x =>
    ⟨sum_nonneg fun s _ => by split_ifs; exacts [hq0 s, le_rfl],
      (sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hq0 s]).trans hq1.le⟩
  have hb : ∀ i s x y, (∀ j ∈ Q s, y j = x j) → (b i s y ↔ b i s x) := by
    intro i s x y hxy
    by_cases hg : good s
    · have h1 : ∀ j ∈ (PA.tree s).askedBefore 1 x, y j = x j := by
        intro j hj
        rw [askedBefore_one, query_zero_const _ x0 x] at hj
        exact hxy j (by simp only [Q, hg, ↓reduceIte]; exact hj)
      have h2 : (PA.tree s).askedBefore 2 y = (PA.tree s).askedBefore 2 x := by
        rw [BatchAlg.askedBefore_succ, BatchAlg.askedBefore_succ (PA.tree s) 1 x,
          BatchAlg.askedBefore_congr _ h1, BatchAlg.query_congr _ h1]
      simp only [b, h2]
    · simp [b, hg]
  have hC : 0 < Cfirst a mm := by
    unfold Cfirst
    have h1 : (1 - a) ^ mm < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact div_pos ha0 (by linarith)
  have hmean : ∀ i, testMean (bernLaw p) (acc i) ≤ meanLoad 𝒜 lam p K (i : Fin W) := fun i =>
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((hacc_le i x).trans (prunedLoad_mono 𝒜 hlam hp i hd x)) (hP0 x)
  refine (weightedUnion (P := bernLaw p) (Q := sliceLaw p K) (t := acc)
    (E := fun i => univ.filter (fun x => x ∈ F ∧ t2 ≤ prunedLoad 𝒜 lam p K i 2 x))
    (f := fun i => meanLoad 𝒜 lam p K (i : Fin W)) (s := t2 - a / h) (a := a) (R := Rr)
    (C := Cfirst a mm) (B := Bfirst a h (Real.log ((W : ℝ) - K + 1)) mm) hP0
    (sliceLaw_nonneg hp) (absCont_sliceLaw hpos) hacc01
    (fun i x hx => by have := hacc_ge i x; have := (mem_filter.1 hx).2.2; linarith)
    ha0 hC hgap hmean (fun i => hbal i i.2)
    ((sum_subtype_le_of_nonneg _ _ fun j => meanLoad_nonneg 𝒜 hlam hp j).trans hsum) ?_).1
  intro i hE _
  refine nonadaptive_slice_crossing hq0 hq1 Q (b i) (hb i) hp hK hKW hV _
    (fun x hx => hF x (mem_filter.1 hx).2.1) hE ha0 ha1 hh0 hh1 ?_ ?_ mm hmm
  · intro j hj _
    refine le_trans (sum_le_sum fun s _ => ?_) ((hload1 j).trans_le (hl1 j hj))
    by_cases hg : good s
    · simp [Q, hg]
    · simp only [Q, hg, ↓reduceIte, notMem_empty]; split_ifs <;> simp [hq0 s]
  · intro s _
    by_cases hg : good s
    · simp only [Q, hg, ↓reduceIte]; exact hg
    · simp only [Q, hg, ↓reduceIte, sum_empty]; exact (mul_pos hh0 hV).le

end Stages

theorem Cstage_pos {t : ℕ → ℝ} {m k : ℕ} (ht : 0 < t k) (hm : 1 ≤ m) : 0 < Cstage t m k := by
  unfold Cstage
  have hσ := sigmaS_nonneg t k
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  positivity

/-- With zero variance the product law is a point mass. -/
theorem bernLaw_eq_one_of_V_zero {W : ℕ} {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hV : ∑ j, p j * (1 - p j) = 0) {x : Fin W → Bool} (hx : 0 < bernLaw p x) :
    bernLaw p x = 1 := by
  have hv : ∀ j, p j * (1 - p j) = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)).1 hV j
      (mem_univ j)
  unfold bernLaw prodLaw at hx ⊢
  have hne := prod_ne_zero_iff.1 hx.ne'
  refine prod_eq_one fun j _ => ?_
  have h1 := hne j (mem_univ j)
  simp only [bern] at h1 ⊢
  rcases mul_eq_zero.1 (hv j) with h0 | h0
  · rw [h0] at h1 ⊢
    split_ifs at h1 ⊢ <;> simp_all
  · have h0' : p j = 1 := by linarith
    rw [h0'] at h1 ⊢
    split_ifs at h1 ⊢ <;> simp_all

/-- **Theorem 4, finite form.**  Under the model of Theorem 1 (Brouwer's fixed-point theorem
for the balancing step, `1 ≤ K < W`, a randomized `d`-batch algorithm finding a one with
probability at least `α` on every input of weight `K`, expected cost at most `T` there) and
the numerical conditions `RefinedParams` for `R = W - K + 1`, there is a contradiction. -/
theorem refined_finite {W K d : ℕ} (hfp : SearchBalance.Brouwer W) (hK1 : 1 ≤ K)
    (hKW : K < W) (hd : 2 ≤ d) {σ : Type*} [Fintype σ]
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {α T ε h : ℝ} {t : ℕ → ℝ} {m : ℕ → ℕ}
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T)
    (hP : RefinedParams ((W : ℝ) - K + 1) α ε T d t m h) : False := by
  classical
  set R : ℝ := (W : ℝ) - K + 1 with hRdef
  have hR0 : 0 < R := by
    have h : (K : ℝ) + 1 ≤ W := by exact_mod_cast hKW
    rw [hRdef]; linarith
  have hε := hP.ε_pos
  have hε1 := hP.ε_le_one
  have hT := hP.T_pos
  have hlam0 : (0 : ℝ) ≤ 1 + ε := by linarith
  obtain ⟨p, hp, hK, hbal⟩ := exists_balanced hfp hK1 hKW 𝒜 (lam := 1 + ε) (ζ := ε) (γ := ε)
    (by linarith) hε.le hε hT hcost
  set a := t 1 with hadef
  have ha_eq : a = (1 + 3 * ε) * T / R := hP.t_one
  have ha : 0 < a := by rw [ha_eq]; positivity
  set a0 := (1 + 3 * ε) / (ε * R) with ha0def
  have ha0 : 0 < a0 := by positivity
  have hbalL : ∀ i, 0 < p i → meanLoad 𝒜 (1 + ε) p K i ≤ a := fun i hi =>
    (hbal i hi).1.trans_eq (by rw [ha_eq]; ring)
  have hbalS : ∀ i, 0 < p i → sliceLoad 𝒜 (1 + ε) p K i ≤ a / ε := fun i hi => by
    rw [le_div_iff₀ hε, mul_comm]
    exact (hbal i hi).2.1.trans_eq (by rw [ha_eq]; ring)
  have hbalO : ∀ i, 0 < p i → meanOut 𝒜 (1 + ε) p K i ≤ a0 := fun i hi =>
    (hbal i hi).2.2.trans_eq (by rw [ha0def]; ring)
  have hpos := pbin_univ_pos hKW.le hp hK
  have hS := isLaw_sliceLaw (K := K) hp hpos
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  set V := ∑ j, p j * (1 - p j) with hVdef
  have hv0 : ∀ j, 0 ≤ p j * (1 - p j) := fun j => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)
  -- the loss from pruning, with `λ = 1 + ε`
  have hloss : ∑ x, sliceLaw p K x * prunedMiss 𝒜 (1 + ε) p K x ≤ 512 * a / ε ^ 2 := by
    refine (prunedMiss_slice_le 𝒜 hp hK hKW.le (by linarith) ha.le hbalL).trans ?_
    have h1e : (1 + ε) ≠ 0 := by linarith
    have e : (1 + ε) * (1 - 1 / (1 + ε)) ^ 2 = ε ^ 2 / (1 + ε) := by field_simp; ring
    rw [e, div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hε1 ha.le]
  -- the variance-weighted load on the slice
  have hpot : ∑ x, sliceLaw p K x * ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x ≤
      a / ε * V := by
    have e : ∑ x, sliceLaw p K x * ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x =
        ∑ j, p j * (1 - p j) * sliceLoad 𝒜 (1 + ε) p K j := by
      unfold sliceLoad
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
    rw [e, hVdef, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases (hp j).1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [mul_comm (a / ε)]
      exact mul_le_mul_of_nonneg_left (hbalS j h0) (hv0 j)
  -- the good set `F`
  set F := univ.filter (fun x => wt x = K ∧ 0 < bernLaw p x ∧
      prunedMiss 𝒜 (1 + ε) p K x ≤ 2048 * a / ε ^ 2 ∧
      ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x ≤ 4 * a / ε * V) with hFdef
  have hFmem : ∀ x ∈ F, wt x = K ∧ 0 < bernLaw p x := fun x hx =>
    ⟨(mem_filter.1 hx).2.1, (mem_filter.1 hx).2.2.1⟩
  have hFmass : 1 / 2 ≤ ∑ x ∈ F, sliceLaw p K x := by
    have hB1 : ∑ x ∈ univ.filter (fun x => 2048 * a / ε ^ 2 < prunedMiss 𝒜 (1 + ε) p K x),
        sliceLaw p K x ≤ 1 / 4 :=
      (markov_mass (sliceLaw p K) (fun x => prunedMiss 𝒜 (1 + ε) p K x) (sliceLaw_nonneg hp)
        (by positivity : (0 : ℝ) < 2048 * a / ε ^ 2) hloss
        (fun x => prunedMiss_nonneg 𝒜 hlam0 hp x)).trans_eq (by field_simp; ring)
    have hB2 : ∑ x ∈ univ.filter (fun x => 4 * a / ε * V <
        ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x), sliceLaw p K x ≤ 1 / 4 := by
      rcases (sum_nonneg fun j _ => hv0 j : 0 ≤ V).eq_or_lt with hV0 | hV0
      · have hz : ∀ j, p j * (1 - p j) = 0 := fun j =>
          (sum_eq_zero_iff_of_nonneg fun j _ => hv0 j).1 hV0.symm j (mem_univ j)
        have he : univ.filter (fun x => 4 * a / ε * V <
            ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x) = ∅ := by
          refine filter_eq_empty_iff.2 fun x _ => ?_
          have hV0' : V = 0 := hV0.symm
          simp [hV0', hz]
        rw [he, sum_empty]; norm_num
      · refine (markov_mass (sliceLaw p K)
          (fun x => ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x) (sliceLaw_nonneg hp)
          (by positivity : (0 : ℝ) < 4 * a / ε * V) hpot (fun x => sum_nonneg fun j _ =>
            mul_nonneg (hv0 j) (prunedLoad_nonneg 𝒜 hlam0 hp j d x))).trans_eq ?_
        rw [div_eq_iff (by positivity)]
        ring
    have hpt : ∀ x, sliceLaw p K x ≤ (if x ∈ F then sliceLaw p K x else 0) +
        (if 2048 * a / ε ^ 2 < prunedMiss 𝒜 (1 + ε) p K x then sliceLaw p K x else 0) +
        (if 4 * a / ε * V < ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x
          then sliceLaw p K x else 0) := by
      intro x
      have hs0 := sliceLaw_nonneg hp (K := K) x
      by_cases hxF : x ∈ F
      · simp only [hxF, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [hxF, ↓reduceIte, zero_add]
        rcases hs0.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hw : wt x = K := by
            by_contra hw
            rw [sliceLaw_eq] at h0
            simp [hw] at h0
          have hb : 0 < bernLaw p x := by
            rw [sliceLaw_eq] at h0
            simp only [hw, ↓reduceIte] at h0
            exact (div_pos_iff_of_pos_right hpos).1 h0
          have hc : ¬ (prunedMiss 𝒜 (1 + ε) p K x ≤ 2048 * a / ε ^ 2 ∧
              ∑ j, p j * (1 - p j) * prunedLoad 𝒜 (1 + ε) p K j d x ≤ 4 * a / ε * V) :=
            fun hc => hxF (mem_filter.2 ⟨mem_univ _, hw, hb, hc⟩)
          rw [not_and_or] at hc
          rcases hc with h1 | h1
          · rw [not_le] at h1
            simp only [h1, ↓reduceIte]
            split_ifs <;> linarith
          · rw [not_le] at h1
            simp only [h1, ↓reduceIte]
            split_ifs <;> linarith
    have hsum := sum_le_sum fun x (_ : x ∈ univ) => hpt x
    rw [hS.2, sum_add_distrib, sum_add_distrib, sum_ite_mem, univ_inter, ← sum_filter,
      ← sum_filter] at hsum
    linarith
  -- the case of zero variance: a point mass
  rcases (sum_nonneg fun j _ => hv0 j : 0 ≤ V).eq_or_lt with hV0 | hV
  · obtain ⟨x, hx⟩ : F.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hFmass
      norm_num at hFmass
    obtain ⟨hw, hPx⟩ := hFmem x hx
    obtain ⟨i, hxi, hout⟩ := hvalid x hw
    have hlive := live_of_pos hp hPx hxi
    have h1 := bernLaw_eq_one_of_V_zero hp hV0.symm hPx
    have hge := prunedOut_ge 𝒜 hlam0 hp (K := K) i x
    have hmiss := (mem_filter.1 hx).2.2.2.1
    have hmo : prunedOut 𝒜 (1 + ε) p K i x ≤ meanOut 𝒜 (1 + ε) p K i := by
      unfold meanOut
      have h2 := single_le_sum (f := fun y => bernLaw p y * prunedOut 𝒜 (1 + ε) p K i y)
        (fun y _ => mul_nonneg (hP0 y) (prunedOut_nonneg 𝒜 hlam0 hp i y)) (mem_univ x)
      simp only [h1, one_mul] at h2
      exact h2
    have hC := Cstage_pos (hP.t_pos d (by omega) le_rfl) (hP.m_pos d (by omega) le_rfl)
    have hg := hP.out_gap
    have hO := hbalO i hlive
    have h24 : 2048 * a / ε ^ 2 ≤ 4096 * a / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- positive variance: the stage bounds
  have hsumL : ∑ j, meanLoad 𝒜 (1 + ε) p K j ≤ R * a := by
    have h1 := sum_meanLoad_le 𝒜 hlam0 hp hpos hcost
    have e : R * a = (1 + 3 * ε) * T := by rw [ha_eq]; field_simp
    rw [e]
    nlinarith
  have hst1 : ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x =>
      x ∈ F ∧ t 2 ≤ prunedLoad 𝒜 (1 + ε) p K i 2 x), sliceLaw p K x ≤ 1 / (8 * d) :=
    (first_stage_union 𝒜 hlam0 hp hd hK hKW.le hV ha (by rw [ha_eq]; exact hP.a_lt_one)
      hP.h_pos hP.h_le_one hbalL hsumL F hFmem (m 1) (hP.m_pos 1 le_rfl (by omega))
      hP.first_gap).trans hP.first_exp
  have hstk : ∀ k, 2 ≤ k → k < d → ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x =>
      x ∈ F ∧ t (k + 1) ≤ prunedLoad 𝒜 (1 + ε) p K i (k + 1) x ∧
        prefOK4 𝒜 (1 + ε) p K t k x), sliceLaw p K x ≤ 1 / (8 * d) := by
    intro k hk2 hkd
    refine le_trans (slice_stage_union 𝒜 hlam0 hp (k := k) (by omega) hkd.le (mm := m k)
      (hP.m_pos k (by omega) hkd.le) (fun ℓ h1 h2 => hP.t_pos ℓ h1 (by omega))
      (fun ℓ h1 h2 => hP.t_mono ℓ h1 (by omega)) hK hKW.le hV F hFmem (κ := 4 * a / ε)
      (fun x hx => (mem_filter.1 hx).2.2.2.2)
      (fun i x => prunedLoad 𝒜 (1 + ε) p K i (k + 1) x)
      (fun i s x => (i : Fin W) ∈
        ((prunedAlg 𝒜 (1 + ε) p K hlam0 hp).tree s).askedBefore (k + 1) x)
      ?_ ?_ (f := fun i => meanLoad 𝒜 (1 + ε) p K i) ?_ (fun i => hbalL i i.2) ?_ ha
      (hP.stage_gap k hk2 hkd)) (hP.stage_exp k hk2 hkd)
    · intro i s x y hxy
      rw [BatchAlg.askedBefore_succ, BatchAlg.askedBefore_succ _ k x,
        BatchAlg.askedBefore_congr _ hxy, BatchAlg.query_congr _ hxy]
    · exact fun i x => (prunedAlg_askedBefore 𝒜 hlam0 hp (by omega : k + 1 ≤ d) i x).symm
    · exact fun i => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (prunedLoad_mono 𝒜 hlam0 hp i (by omega : k + 1 ≤ d) x) (hP0 x)
    · exact (sum_subtype_le_of_nonneg _ _ fun j => meanLoad_nonneg 𝒜 hlam0 hp j).trans hsumL
  have hRa0 : 1 ≤ R * a0 := by
    have e : R * a0 = (1 + 3 * ε) / ε := by rw [ha0def]; field_simp
    rw [e, le_div_iff₀ hε]
    linarith
  have hout : ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x =>
      x ∈ F ∧ α - 4096 * a / ε ^ 2 ≤ prunedOut 𝒜 (1 + ε) p K i x ∧
        prefOK4 𝒜 (1 + ε) p K t d x), sliceLaw p K x ≤ 1 / (8 * d) := by
    refine le_trans (slice_stage_union 𝒜 hlam0 hp (k := d) (by omega) le_rfl (mm := m d)
      (hP.m_pos d (by omega) le_rfl) (fun ℓ h1 h2 => hP.t_pos ℓ h1 h2)
      (fun ℓ h1 h2 => hP.t_mono ℓ h1 h2) hK hKW.le hV F hFmem (κ := 4 * a / ε)
      (fun x hx => (mem_filter.1 hx).2.2.2.2)
      (fun i x => prunedOut 𝒜 (1 + ε) p K i x)
      (fun i s x => ((prunedAlg 𝒜 (1 + ε) p K hlam0 hp).tree s).out x = some (i : Fin W))
      ?_ ?_ (f := fun i => meanOut 𝒜 (1 + ε) p K i) (fun i => le_rfl) (fun i => hbalO i i.2)
      ?_ ha0 hP.out_gap) hP.out_exp
    · intro i s x y hxy
      have h1 := ((prunedAlg 𝒜 (1 + ε) p K hlam0 hp).tree s).out_consistent x y
        fun r' hr' j hj => hxy j (BatchAlg.query_subset_askedBefore _ hr' x hj)
      rw [h1]
    · exact fun i x => (prunedAlg_outProb 𝒜 hlam0 hp i x).symm
    · exact ((sum_subtype_le_of_nonneg _ _ fun j => meanOut_nonneg 𝒜 hlam0 hp j).trans
        (sum_meanOut_le 𝒜 hlam0 hp)).trans hRa0
  -- the cover of `F`
  let E1 : {i // 0 < p i} → Finset (Fin W → Bool) := fun i =>
    univ.filter (fun x => x ∈ F ∧ t 2 ≤ prunedLoad 𝒜 (1 + ε) p K i 2 x)
  let Ek : ℕ → {i // 0 < p i} → Finset (Fin W → Bool) := fun k i =>
    univ.filter (fun x => x ∈ F ∧ t (k + 1) ≤ prunedLoad 𝒜 (1 + ε) p K i (k + 1) x ∧
      prefOK4 𝒜 (1 + ε) p K t k x)
  let Eo : {i // 0 < p i} → Finset (Fin W → Bool) := fun i =>
    univ.filter (fun x => x ∈ F ∧ α - 4096 * a / ε ^ 2 ≤ prunedOut 𝒜 (1 + ε) p K i x ∧
      prefOK4 𝒜 (1 + ε) p K t d x)
  let E : ℕ × {i // 0 < p i} → Finset (Fin W → Bool) := fun c =>
    if c.1 = d then Eo c.2 else if c.1 = 1 then E1 c.2 else Ek c.1 c.2
  have hcover : ∀ x ∈ F, ∃ c ∈ Icc 1 d ×ˢ (univ : Finset {i // 0 < p i}), x ∈ E c := by
    intro x hx
    by_contra hne
    push Not at hne
    obtain ⟨hw, hPx⟩ := hFmem x hx
    obtain ⟨i, hxi, houtx⟩ := hvalid x hw
    have hlive := live_of_pos hp hPx hxi
    have hpre : ∀ k, k ≤ d → prefOK4 𝒜 (1 + ε) p K t k x := by
      intro k
      induction k with
      | zero =>
        intro _ j _ ℓ h1 h0
        omega
      | succ k ih =>
        intro hk j hj ℓ h1 hℓ
        rcases Nat.lt_or_ge ℓ (k + 1) with hlt | hge
        · exact ih (by omega) j hj ℓ h1 (by omega)
        · obtain rfl : ℓ = k + 1 := by omega
          rcases Nat.lt_or_ge k 2 with hk2 | hk2
          · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
            · exact (prunedLoad_one_le_meanLoad 𝒜 hlam0 hp (K := K) (by omega) j x).trans
                (hbalL j hj)
            · have hn := hne (1, ⟨j, hj⟩)
                (mem_product.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, mem_univ _⟩)
              have e : E (1, ⟨j, hj⟩) = E1 ⟨j, hj⟩ := by
                simp [E, show (1 : ℕ) ≠ d by omega]
              rw [e] at hn
              exact le_of_lt (not_le.1 fun h' => hn (mem_filter.2 ⟨mem_univ _, hx, h'⟩))
          · have hn := hne (k, ⟨j, hj⟩)
              (mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, mem_univ _⟩)
            have e : E (k, ⟨j, hj⟩) = Ek k ⟨j, hj⟩ := by
              simp [E, show k ≠ d by omega, show k ≠ 1 by omega]
            rw [e] at hn
            exact le_of_lt (not_le.1 fun h' =>
              hn (mem_filter.2 ⟨mem_univ _, hx, h', ih (by omega)⟩))
    have hn := hne (d, ⟨i, hlive⟩) (mem_product.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, mem_univ _⟩)
    have e : E (d, ⟨i, hlive⟩) = Eo ⟨i, hlive⟩ := by simp [E]
    rw [e] at hn
    refine hn (mem_filter.2 ⟨mem_univ _, hx, ?_, hpre d le_rfl⟩)
    have hge := prunedOut_ge 𝒜 hlam0 hp (K := K) i x
    have hmiss := (mem_filter.1 hx).2.2.2.1
    have h24 : 2048 * a / ε ^ 2 ≤ 4096 * a / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    show α - 4096 * a / ε ^ 2 ≤ prunedOut 𝒜 (1 + ε) p K i x
    linarith
  have hcov := mass_le_of_cover (sliceLaw p K) (sliceLaw_nonneg hp) F _ E hcover
  rw [sum_product] at hcov
  have hbound : ∀ k ∈ Icc 1 d, ∑ i : {i // 0 < p i}, ∑ x ∈ E (k, i), sliceLaw p K x ≤
      1 / (8 * d) := by
    intro k hk
    obtain ⟨hk1, hkd⟩ := mem_Icc.1 hk
    by_cases hkd' : k = d
    · have e : ∀ i, E (k, i) = Eo i := fun i => by simp [E, hkd']
      simp only [e]
      exact hout
    · by_cases hk1' : k = 1
      · have e : ∀ i, E (k, i) = E1 i := fun i => by
          subst hk1'
          simp [E, show (1 : ℕ) ≠ d by omega]
        simp only [e]
        exact hst1
      · have e : ∀ i, E (k, i) = Ek k i := fun i => by simp [E, hkd', hk1']
        simp only [e]
        exact hstk k (by omega) (by omega)
  have htot := (sum_le_sum hbound).trans_eq (show ∑ _k ∈ Icc 1 d, 1 / (8 * (d : ℝ)) = 1 / 8 by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
    field_simp)
  linarith

end AdaptiveSearch
