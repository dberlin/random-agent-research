module

public import Basic
public import PruneDefs
public import Pruning
public import BatchProfile
public import RevealTheory
public import WeightedCross
public import CrossingNumerics
public import SliceLower
public import SearchBalance
public import PruneLoss

@[expose] public section

/-! # Theorem 1 (finite bound)

First crossings and the finite bound (paper, "First crossings and the finite bound"):
the pruned algorithm under a balanced product law, the crossing events for the batch loads
and for the output, one divergence bound per crossing through Theorem 2 applied to the
truncation to the first `k` batches, the weighted union over the coordinates and the
final contradiction on the good half of the slice. -/

namespace AdaptiveSearch

open Finset

/-! ## Generic preliminaries -/

/-- The first `k` batches of a deterministic algorithm, with trivial output. -/
def BatchAlg.trunc {ι A O : Type*} {d : ℕ} (T : BatchAlg ι A O d) (k : ℕ) :
    BatchAlg ι A Unit k where
  query := T.query
  out := fun _ => ()
  query_consistent := T.query_consistent
  out_consistent := fun _ _ _ => rfl

/-- The first `k` batches of a randomized algorithm. -/
def RandAlg.trunc {σ ι A O : Type*} [Fintype σ] {d : ℕ} (ℬ : RandAlg σ ι A O d) (k : ℕ) :
    RandAlg σ ι A Unit k where
  q := ℬ.q
  q_nonneg := ℬ.q_nonneg
  q_sum := ℬ.q_sum
  tree s := (ℬ.tree s).trunc k

section CondLaw

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The law `P(· ∣ E)`. -/
noncomputable def condLaw (P : Ω → ℝ) (E : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ E then P x / ∑ y ∈ E, P y else 0

theorem sum_condLaw_mul (P : Ω → ℝ) (E : Finset Ω) (g : Ω → ℝ) :
    ∑ x, condLaw P E x * g x = eventAcceptance P g E := by
  unfold condLaw eventAcceptance
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, univ_inter, Finset.sum_div]
  exact sum_congr rfl fun x _ => by ring

theorem isLaw_condLaw {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) {E : Finset Ω}
    (hE : 0 < ∑ x ∈ E, P x) : IsLaw (condLaw P E) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold condLaw
    split_ifs
    · exact div_nonneg (hP x) hE.le
    · exact le_rfl
  · have h := sum_condLaw_mul P E fun _ => 1
    simp only [mul_one, eventAcceptance] at h
    rw [h]
    exact div_self hE.ne'

omit [Fintype Ω] in
theorem mem_of_condLaw_pos {P : Ω → ℝ} {E : Finset Ω} {x : Ω} (hx : 0 < condLaw P E x) :
    x ∈ E := by
  by_contra h
  simp [condLaw, h] at hx

omit [Fintype Ω] in
theorem absCont_condLaw {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (E : Finset Ω) :
    AbsCont (condLaw P E) P := by
  intro x hx
  have hmem := mem_of_condLaw_pos hx
  rcases (hP x).eq_or_lt with h0 | h0
  · simp [condLaw, hmem, ← h0] at hx
  · exact h0

theorem klDiv_condLaw {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) {E : Finset Ω}
    (hE : 0 < ∑ x ∈ E, P x) : klDiv (condLaw P E) P = Real.log (1 / ∑ x ∈ E, P x) := by
  unfold klDiv
  have key : ∀ x, condLaw P E x * Real.log (condLaw P E x / P x) =
      condLaw P E x * Real.log (1 / ∑ y ∈ E, P y) := by
    intro x
    unfold condLaw
    split_ifs with h
    · rcases (hP x).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · congr 2
        field_simp
    · simp
  rw [sum_congr rfl fun x _ => key x, ← sum_mul, (isLaw_condLaw hP hE).2, one_mul]

end CondLaw

theorem sum_seed_swap {σ Ω : Type*} [Fintype σ] [Fintype Ω] (q : σ → ℝ) (m : Ω → ℝ)
    (b : σ → Ω → Prop) [∀ s x, Decidable (b s x)] :
    ∑ s, q s * ∑ x, (if b s x then m x else 0) = ∑ x, m x * ∑ s, if b s x then q s else 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

theorem mass_le_of_cover {Ω κ : Type*} [DecidableEq Ω] (Q : Ω → ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (F : Finset Ω) (I : Finset κ) (E : κ → Finset Ω) (h : ∀ x ∈ F, ∃ c ∈ I, x ∈ E c) :
    ∑ x ∈ F, Q x ≤ ∑ c ∈ I, ∑ x ∈ E c, Q x := by
  calc ∑ x ∈ F, Q x ≤ ∑ x ∈ F, ∑ c ∈ I, (if x ∈ E c then Q x else 0) :=
        sum_le_sum fun x hx => by
          obtain ⟨c, hc, hxc⟩ := h x hx
          have h1 := single_le_sum (f := fun c => if x ∈ E c then Q x else 0)
            (fun c _ => by split_ifs; exacts [hQ x, le_rfl]) hc
          have h2 : (if x ∈ E c then Q x else 0) = Q x := by simp [hxc]
          exact le_of_eq_of_le h2.symm h1
    _ = ∑ c ∈ I, ∑ x ∈ F, (if x ∈ E c then Q x else 0) := sum_comm
    _ ≤ _ := sum_le_sum fun c _ => by
          rw [sum_ite_mem]
          exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hQ x

theorem sum_subtype_le_of_nonneg {ι : Type*} [Fintype ι] (q : ι → Prop) [DecidablePred q]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ i : {i // q i}, f i ≤ ∑ i, f i :=
  (Finset.sum_subtype (univ.filter q) (fun x => by simp) f).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i)

/-- One crossing, in general form: Theorem 2 for a `k`-batch algorithm and the law
conditioned on an event `E`, followed by data processing to a test bit determined by the
seed and the transcript. -/
theorem crossing_generic {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Fintype A] [DecidableEq A] {k : ℕ} (ℬ : RandAlg σ ι A O k) (hk : 1 ≤ k)
    {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (E : Finset (ι → A))
    (hE : 0 < ∑ x ∈ E, prodLaw P x)
    (b : σ → (ι → A) → Prop) [∀ s x, Decidable (b s x)]
    (hb : ∀ s x y, (∀ i ∈ (ℬ.tree s).asked x, y i = x i) → (b s y ↔ b s x))
    (δ : ℕ → ℝ) (hδ : ∀ ℓ, ℓ + 1 < k → 0 < δ ℓ) (hδd : δ (k - 1) = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ E, ∀ j, Stochastic P j → ∀ r < k,
      Real.exp (∑ ℓ ∈ Finset.range r, ℬ.firstProb j ℓ x / δ ℓ) *
        (∑ ℓ ∈ Finset.range (r + 1), δ ℓ + ℬ.firstProb j r x) ≤ C) :
    binaryKL (eventAcceptance (prodLaw P) (fun x => ∑ s, if b s x then ℬ.q s else 0) E)
        (testMean (prodLaw P) fun x => ∑ s, if b s x then ℬ.q s else 0) ≤
      C * Real.log (1 / ∑ x ∈ E, prodLaw P x) := by
  have hν := isLaw_prodLaw hP
  have hμ := isLaw_condLaw hν.1 hE
  have hac := absCont_condLaw hν.1 E
  have h1 := batchProfile ℬ hP hμ hac hk δ hδ hδd hC0
    fun x hx j hj r hr => hC x (mem_of_condLaw_pos hx) j hj r hr
  rw [RandAlg.transcriptDiv_eq, klDiv_condLaw hν.1 hE] at h1
  have h2 := Reveal.binaryKL_le_div_mix ℬ.q_nonneg ℬ.q_sum (fun s => (ℬ.tree s).toReveal) b hb
    hμ hν hac
  rw [sum_seed_swap ℬ.q (condLaw (prodLaw P) E) b, sum_seed_swap ℬ.q (prodLaw P) b,
    sum_condLaw_mul] at h2
  exact h2.trans h1

/-! ## The search algorithm -/

theorem isLaw_bern {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) : IsLaw (bern π) :=
  ⟨bern_nonneg h0 h1, by rw [Fintype.sum_bool]; simp [bern]⟩

section Search

variable {W K d : ℕ} {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
  {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)

theorem stochastic_live {p : Fin W → ℝ} {j : Fin W} (h : Stochastic (fun j => bern (p j)) j) :
    0 < p j := by
  have h1 := h false
  simp only [bern] at h1
  simpa using h1

include hp in
theorem bernLaw_nonneg (x : Fin W → Bool) : 0 ≤ bernLaw p x :=
  (isLaw_prodLaw fun j => isLaw_bern (hp j).1 (hp j).2).1 x

include hp in
theorem live_of_pos {x : Fin W → Bool} (hx : 0 < bernLaw p x) {i : Fin W} (hi : x i = true) :
    0 < p i := by
  rcases (hp i).1.eq_or_lt with h | h
  · exfalso
    have h0 : bernLaw p x = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [bern, hi, ← h])
    linarith
  · exact h

/-- All live loads through batch `k` are within their thresholds. -/
def prefOK (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (p : Fin W → ℝ) (K : ℕ) (a L : ℝ)
    (k : ℕ) (x : Fin W → Bool) : Prop :=
  ∀ j, 0 < p j → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → prunedLoad 𝒜 2 p K j ℓ x ≤ thr a L ℓ

noncomputable instance prefOK.decidable (p : Fin W → ℝ) (K : ℕ) (a L : ℝ) (k : ℕ)
    (x : Fin W → Bool) : Decidable (prefOK 𝒜 p K a L k x) := Classical.propDecidable _

/-- The crossing event of stage `m` (`m + 1 < d`: load of `i` through batch `m + 2` reaches
its threshold; `m + 1 = d`: output probability of `i` at least `α / 2`), with all earlier
live loads within their thresholds. -/
def stageEv (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (p : Fin W → ℝ) (K : ℕ)
    (a L α : ℝ) (m : ℕ) (i : Fin W) (x : Fin W → Bool) : Prop :=
  if m + 1 < d then
    thr a L (m + 1 + 1) ≤ prunedLoad 𝒜 2 p K i (m + 1 + 1) x ∧ prefOK 𝒜 p K a L (m + 1) x
  else α / 2 ≤ prunedOut 𝒜 2 p K i x ∧ prefOK 𝒜 p K a L d x

noncomputable instance stageEv.decidable (p : Fin W → ℝ) (K : ℕ) (a L α : ℝ) (m : ℕ)
    (i : Fin W) (x : Fin W → Bool) : Decidable (stageEv 𝒜 p K a L α m i x) :=
  Classical.propDecidable _

theorem stageEv_of_lt {p : Fin W → ℝ} {a L α : ℝ} {m : ℕ} (h : m + 1 < d) (i : Fin W)
    (x : Fin W → Bool) : stageEv 𝒜 p K a L α m i x ↔
      thr a L (m + 1 + 1) ≤ prunedLoad 𝒜 2 p K i (m + 1 + 1) x ∧
        prefOK 𝒜 p K a L (m + 1) x := by
  unfold stageEv
  simp only [h, ↓reduceIte]

theorem stageEv_of_not_lt {p : Fin W → ℝ} {a L α : ℝ} {m : ℕ} (h : ¬ m + 1 < d) (i : Fin W)
    (x : Fin W → Bool) : stageEv 𝒜 p K a L α m i x ↔
      α / 2 ≤ prunedOut 𝒜 2 p K i x ∧ prefOK 𝒜 p K a L d x := by
  unfold stageEv
  simp only [h, ↓reduceIte]

/-- One crossing for the pruned algorithm at stage `k`: the profile coefficient of the
first `k` batches is at most `3.2 t_k` on an event with all live loads within their
thresholds. -/
theorem stage_crossing {a L : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (ha : 0 < a)
    (hnL : ((d - 1 : ℕ) : ℝ) ≤ L) (E : Finset (Fin W → Bool))
    (hE : 0 < ∑ x ∈ E, bernLaw p x) (hpre : ∀ x ∈ E, prefOK 𝒜 p K a L k x)
    (b : σ × (Fin d × Finset (Fin W) × Fin (W + 1) → Bool) → (Fin W → Bool) → Prop)
    [∀ s x, Decidable (b s x)]
    (hb : ∀ s x y,
      (∀ i ∈ ((prunedAlg 𝒜 2 p K zero_le_two hp).tree s).askedBefore k x, y i = x i) →
        (b s y ↔ b s x)) :
    binaryKL (eventAcceptance (bernLaw p)
          (fun x => ∑ s, if b s x then (prunedAlg 𝒜 2 p K zero_le_two hp).q s else 0) E)
        (testMean (bernLaw p)
          fun x => ∑ s, if b s x then (prunedAlg 𝒜 2 p K zero_le_two hp).q s else 0) ≤
      3.2 * thr a L k * Real.log (1 / ∑ x ∈ E, bernLaw p x) := by
  have htpos : ∀ i, i ≤ d → 0 < thr a L i := fun i hi =>
    thr_pos' ha ((Nat.cast_le.2 (Nat.sub_le_sub_right hi 1)).trans hnL)
  refine crossing_generic ((prunedAlg 𝒜 2 p K zero_le_two hp).trunc k) hk1
    (P := fun j => bern (p j)) (fun j => isLaw_bern (hp j).1 (hp j).2) E hE b hb
    (fun ℓ => if ℓ + 1 < k then Real.sqrt (thr a L (ℓ + 1) * thr a L k) else 0) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [hℓ, ↓reduceIte]
    exact Real.sqrt_pos.2 (mul_pos (htpos _ (by omega)) (htpos _ hkd))
  · have h : ¬ (k - 1 + 1 < k) := by omega
    simp only [h, ↓reduceIte]
  · exact (mul_pos (by norm_num) (htpos k hkd)).le
  · intro x hx j hj r hr
    have hlive := stochastic_live hj
    have hfp : ∀ ℓ, ℓ < k → ((prunedAlg 𝒜 2 p K zero_le_two hp).trunc k).firstProb j ℓ x =
        prunedLoad 𝒜 2 p K j (ℓ + 1) x - prunedLoad 𝒜 2 p K j ℓ x := by
      intro ℓ hℓ
      have h0 : ((prunedAlg 𝒜 2 p K zero_le_two hp).trunc k).firstProb j ℓ x =
          (prunedAlg 𝒜 2 p K zero_le_two hp).firstProb j ℓ x := rfl
      rw [h0, prunedAlg_firstProb 𝒜 zero_le_two hp (lt_of_lt_of_le hℓ hkd)]
      unfold prunedLoad
      rw [sum_range_succ]
      ring
    have H := profile_coeff_le hk1 (thr a L) (fun ℓ => prunedLoad 𝒜 2 p K j ℓ x)
      (fun i _ hi => htpos i (hi.trans hkd))
      (fun i hi1 hik => six_thr_le ha hi1 (by omega) hnL) (by simp [prunedLoad])
      (fun i _ => prunedLoad_mono 𝒜 zero_le_two hp j (Nat.le_succ i) x)
      (fun i hi1 hik => hpre x hx j hlive i hi1 hik) hr
    have e1 : ∀ ℓ ∈ range r,
        ((prunedAlg 𝒜 2 p K zero_le_two hp).trunc k).firstProb j ℓ x /
            (if ℓ + 1 < k then Real.sqrt (thr a L (ℓ + 1) * thr a L k) else 0) =
          (prunedLoad 𝒜 2 p K j (ℓ + 1) x - prunedLoad 𝒜 2 p K j ℓ x) /
            (if ℓ + 1 < k then Real.sqrt (thr a L (ℓ + 1) * thr a L k) else 0) :=
      fun ℓ hℓ => by rw [hfp ℓ ((mem_range.1 hℓ).trans hr)]
    rw [sum_congr rfl e1, hfp r hr]
    exact H

/-- The weighted union over the live coordinates at stage `k`, for a general family of
tests determined by the first `k` batches. -/
theorem stage_union {a L : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (ha : 0 < a)
    (hnL : ((d - 1 : ℕ) : ℝ) ≤ L) (acc : {i // 0 < p i} → (Fin W → Bool) → ℝ)
    (b : {i // 0 < p i} → σ × (Fin d × Finset (Fin W) × Fin (W + 1) → Bool) →
      (Fin W → Bool) → Prop) [∀ i s x, Decidable (b i s x)]
    (hb : ∀ i s x y,
      (∀ j ∈ ((prunedAlg 𝒜 2 p K zero_le_two hp).tree s).askedBefore k x, y j = x j) →
        (b i s y ↔ b i s x))
    (hacc : ∀ i x, acc i x =
      ∑ s, if b i s x then (prunedAlg 𝒜 2 p K zero_le_two hp).q s else 0)
    {s a' Rr : ℝ} {f : {i // 0 < p i} → ℝ} (hmean : ∀ i, testMean (bernLaw p) (acc i) ≤ f i)
    (hfa : ∀ i, f i ≤ a') (hsum : ∑ i, f i ≤ Rr * a') (hRr : 0 ≤ Rr) (ha' : 0 < a')
    (hgap : 3.2 * thr a L k ≤ s - a') (hpsi : 3.2 * L * thr a L k ≤ psi s a') :
    ∑ i, ∑ x ∈ univ.filter (fun x => s ≤ acc i x ∧ prefOK 𝒜 p K a L k x), bernLaw p x ≤
      Rr * Real.exp (-L) := by
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have hC : 0 < 3.2 * thr a L k :=
    mul_pos (by norm_num)
      (thr_pos' ha ((Nat.cast_le.2 (Nat.sub_le_sub_right hkd 1)).trans hnL))
  have hq0 := (prunedAlg 𝒜 2 p K zero_le_two hp).q_nonneg
  have hq1 := (prunedAlg 𝒜 2 p K zero_le_two hp).q_sum
  have hW := (weightedUnion (P := bernLaw p) (Q := bernLaw p) (t := acc)
    (E := fun i => univ.filter (fun x => s ≤ acc i x ∧ prefOK 𝒜 p K a L k x)) (f := f)
    (s := s) (a := a') (R := Rr) (C := 3.2 * thr a L k) (B := 0) hP0 hP0 (fun x h => h)
    (fun i x => by
      rw [hacc]
      exact ⟨sum_nonneg fun s _ => by split_ifs; exacts [hq0 s, le_rfl],
        (sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hq0 s]).trans hq1.le⟩)
    (fun i x hx => (mem_filter.1 hx).2.1) ha' hC hgap hmean hfa hsum
    (fun i hpos _ => by
      have h := stage_crossing 𝒜 hp hk1 hkd ha hnL _ hpos
        (fun x hx => (mem_filter.1 hx).2.2) (b i) (hb i)
      have hfun : acc i =
          fun x => ∑ s, if b i s x then (prunedAlg 𝒜 2 p K zero_le_two hp).q s else 0 :=
        funext (hacc i)
      rw [← hfun] at h
      rw [add_zero]
      exact h)).1
  refine hW.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hRr)
  rw [zero_sub, neg_le_neg_iff, le_div_iff₀ hC]
  have e : L * (3.2 * thr a L k) = 3.2 * L * thr a L k := by ring
  rw [e]
  exact hpsi

include hp in
/-- Traffic stage `k` (`1 ≤ k < d`): the test "the tree requests `i` by batch `k + 1`". -/
theorem traffic_union {a L : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 1 ≤ d) (ha : 0 < a)
    (hnL : ((d - 1 : ℕ) : ℝ) ≤ L) (hbal : ∀ i, 0 < p i → meanLoad 𝒜 2 p K i ≤ a) {Rr : ℝ}
    (hRr : 0 ≤ Rr) (hsum : ∑ j, meanLoad 𝒜 2 p K j ≤ Rr * a) :
    ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x =>
        thr a L (k + 1) ≤ prunedLoad 𝒜 2 p K i (k + 1) x ∧ prefOK 𝒜 p K a L k x),
      bernLaw p x ≤ Rr * Real.exp (-L) := by
  refine stage_union 𝒜 hp hk1 (by omega) ha hnL (fun i x => prunedLoad 𝒜 2 p K i (k + 1) x)
    (fun i s x => (i : Fin W) ∈
      ((prunedAlg 𝒜 2 p K zero_le_two hp).tree s).askedBefore (k + 1) x) ?_ ?_
    (f := fun i => meanLoad 𝒜 2 p K i) ?_ (fun i => hbal i i.2) ?_ hRr ha
    (thr_gap ha hk1 (by omega) hnL) (psi_thr_ge ha hk1 (by omega) hnL)
  · intro i s x y h
    rw [BatchAlg.askedBefore_succ, BatchAlg.askedBefore_succ, BatchAlg.askedBefore_congr _ h,
      BatchAlg.query_congr _ h]
  · exact fun i x => (prunedAlg_askedBefore 𝒜 zero_le_two hp hkd i x).symm
  · exact fun i => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (prunedLoad_mono 𝒜 zero_le_two hp i hkd x) (bernLaw_nonneg hp x)
  · exact (sum_subtype_le_of_nonneg _ _ fun j => meanLoad_nonneg 𝒜 zero_le_two hp j).trans hsum

include hp in
/-- Output stage: the test "the tree outputs `i`", using all `d` batches. -/
theorem output_union {a L α a' Rr : ℝ} (hd : 1 ≤ d) (ha : 0 < a)
    (hnL : ((d - 1 : ℕ) : ℝ) ≤ L) (ha' : 0 < a')
    (hbal : ∀ i, 0 < p i → meanOut 𝒜 2 p K i ≤ a') (hRr : 0 ≤ Rr) (hsum : 1 ≤ Rr * a')
    (hgap : 3.2 * thr a L d ≤ α / 2 - a') (hpsi : 3.2 * L * thr a L d ≤ psi (α / 2) a') :
    ∑ i : {i // 0 < p i}, ∑ x ∈ univ.filter (fun x =>
        α / 2 ≤ prunedOut 𝒜 2 p K i x ∧ prefOK 𝒜 p K a L d x),
      bernLaw p x ≤ Rr * Real.exp (-L) := by
  refine stage_union 𝒜 hp hd le_rfl ha hnL (fun i x => prunedOut 𝒜 2 p K i x)
    (fun i s x => ((prunedAlg 𝒜 2 p K zero_le_two hp).tree s).out x = some (i : Fin W)) ?_ ?_
    (f := fun i => meanOut 𝒜 2 p K i) (fun i => le_rfl) (fun i => hbal i i.2) ?_ hRr ha'
    hgap hpsi
  · intro i s x y h
    have h1 := ((prunedAlg 𝒜 2 p K zero_le_two hp).tree s).out_consistent x y
      fun r' hr' j hj => h j (BatchAlg.query_subset_askedBefore _ hr' x hj)
    rw [h1]
  · exact fun i x => (prunedAlg_outProb 𝒜 zero_le_two hp i x).symm
  · exact ((sum_subtype_le_of_nonneg _ _ fun j => meanOut_nonneg 𝒜 zero_le_two hp j).trans
      (sum_meanOut_le 𝒜 zero_le_two hp)).trans hsum

include hp in
/-- The good half of the slice: Markov's inequality for the pruning probability. -/
theorem good_mass {a : ℝ} (ha : 0 < a) (hpos : 0 < pbin p univ (K : ℤ))
    (hloss : ∑ x, sliceLaw p K x * prunedMiss 𝒜 2 p K x ≤ 512 * a) :
    pbin p univ (K : ℤ) / 2 ≤ ∑ x ∈ univ.filter (fun x =>
      wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a), bernLaw p x := by
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have hS := isLaw_sliceLaw (K := K) hp hpos
  have hpt : ∀ x, sliceLaw p K x * (1024 * a) ≤
      (if wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a
        then bernLaw p x / pbin p univ (K : ℤ) else 0) * (1024 * a) +
        sliceLaw p K x * prunedMiss 𝒜 2 p K x := by
    intro x
    have hs0 := hS.1 x
    have hm0 := prunedMiss_nonneg 𝒜 zero_le_two hp (K := K) x
    by_cases hm : prunedMiss 𝒜 2 p K x ≤ 1024 * a
    · have h1 : sliceLaw p K x ≤
          (if wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a
            then bernLaw p x / pbin p univ (K : ℤ) else 0) := by
        unfold sliceLaw
        by_cases hw : wt x = K
        · rcases (hP0 x).eq_or_lt with h0 | h0
          · simp [hw, ← h0]
          · simp [hw, h0, hm]
        · simp [hw]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1024 * a)
      have h3 := mul_nonneg hs0 hm0
      linarith
    · have h1 : ¬ (wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a) :=
        fun h => hm h.2.2
      simp only [h1, ↓reduceIte, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hm) hs0
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => hpt x
  rw [← sum_mul, hS.2, sum_add_distrib, ← sum_mul, ← sum_filter, ← sum_div] at hsum
  have hhalf : 1 / 2 ≤ (∑ x ∈ univ.filter (fun x =>
      wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a), bernLaw p x) /
        pbin p univ (K : ℤ) := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) ha]
  rw [le_div_iff₀ hpos] at hhalf
  linarith

end Search

/-- The contradiction behind Theorem 1: a positive cost bound below both terms of the
finite bound is impossible.  The loss from pruning enters through `hloss`. -/
theorem search_contra {W K d : ℕ} (hfp : SearchBalance.Brouwer W) (hK1 : 1 ≤ K) (hKW : K < W)
    (hd : 1 ≤ d) {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
    {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T)
    (h16 : 16 ≤ α * ((W : ℝ) - K + 1)) (hn : (d : ℝ) - 1 ≤ Lpar d ((W : ℝ) - K + 1))
    (hloss : ∀ p : Fin W → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) → ∑ j, p j = K → ∀ a : ℝ, 0 ≤ a →
      (∀ j, 0 < p j → meanLoad 𝒜 2 p K j ≤ a) →
        ∑ x, sliceLaw p K x * prunedMiss 𝒜 2 p K x ≤ 256 * a / (2 * (1 - 1 / 2) ^ 2))
    (hT : 0 < T) (hT1 : T < α * ((W : ℝ) - K + 1) / 8192)
    (hT2 : T < α * ((W : ℝ) - K + 1) *
        Real.log (α * ((W : ℝ) - K + 1) / (4 * Real.exp 1)) /
      (25.6 * Lpar d ((W : ℝ) - K + 1) * Gpar (Lpar d ((W : ℝ) - K + 1)) (d - 1))) :
    False := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (W : ℝ) - K + 1 := ⟨_, rfl⟩
  rw [← hRdef] at h16 hn hT1 hT2
  have hR2 : 2 ≤ R := by
    have h : (K : ℝ) + 1 ≤ W := by exact_mod_cast hKW
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Lpar d R := ⟨_, rfl⟩
  obtain ⟨hL32, hL0⟩ := Lpar_ge hd hR1
  rw [← hLdef] at hn hT2 hL32 hL0
  have hnL : ((d - 1 : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    exact hn
  have hG : 0 < Gpar L (d - 1) := Gpar_pos hnL
  obtain ⟨p, hp, hK, hbal⟩ := exists_balanced hfp hK1 hKW 𝒜 (lam := 2) (ζ := 0) (γ := 2)
    (by norm_num) le_rfl (by norm_num) hT hcost
  rw [← hRdef] at hbal
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 4 * T / R := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  have hbalL : ∀ i, 0 < p i → meanLoad 𝒜 2 p K i ≤ a := fun i hi =>
    (hbal i hi).1.trans_eq (by rw [hadef]; norm_num)
  have hbalO : ∀ i, 0 < p i → meanOut 𝒜 2 p K i ≤ 2 / R := fun i hi =>
    (hbal i hi).2.2.trans_eq (by field_simp; norm_num)
  have hpos := pbin_univ_pos hKW.le hp hK
  have hπ := slice_lower_R hKW.le p hp hK
  rw [← hRdef] at hπ
  have hl : ∑ x, sliceLaw p K x * prunedMiss 𝒜 2 p K x ≤ 512 * a :=
    (hloss p hp hK a ha.le hbalL).trans_eq (by ring)
  have hF := good_mass 𝒜 hp ha hpos hl
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have hRa : R * a = 4 * T := by rw [hadef]; field_simp
  have hsumL : ∑ j, meanLoad 𝒜 2 p K j ≤ R * a := by
    have h := sum_meanLoad_le 𝒜 zero_le_two hp hpos hcost
    linarith
  have htd : thr a L d = 4 * T / R * Gpar L (d - 1) := by rw [hadef]; rfl
  -- the stages
  have hstage : ∀ m < d, ∑ i : {i // 0 < p i},
      ∑ x ∈ univ.filter (fun x => stageEv 𝒜 p K a L α m i x), bernLaw p x ≤
        R * Real.exp (-L) := by
    intro m hm
    by_cases h : m + 1 < d
    · have h1 := traffic_union 𝒜 hp (k := m + 1) (by omega) (by omega) ha hnL hbalL hR0.le hsumL
      refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h1
      exact congrArg (fun S => ∑ x ∈ S, bernLaw p x)
        (filter_congr fun x _ => stageEv_of_lt 𝒜 h i x)
    · have h1 := output_union 𝒜 hp (a := a) (L := L) (α := α) (a' := 2 / R) (Rr := R) hd ha hnL
        (by positivity) hbalO hR0.le (by rw [mul_div_cancel₀ _ hR0.ne']; norm_num)
        (by rw [htd]; exact out_gap hα hα1 hR1 h16 hT hG hL32 hL0 hT2)
        (by rw [htd]; exact psi_out_ge hα hα1 hR1 h16 hT hG hL32 hL0 hT2)
      refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h1
      exact congrArg (fun S => ∑ x ∈ S, bernLaw p x)
        (filter_congr fun x _ => stageEv_of_not_lt 𝒜 h i x)
  have htot : ∑ m ∈ range d, ∑ i : {i // 0 < p i},
      ∑ x ∈ univ.filter (fun x => stageEv 𝒜 p K a L α m i x), bernLaw p x ≤
        1 / (20 * Real.sqrt R) := by
    refine (sum_le_sum fun m hm => hstage m (mem_range.1 hm)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, hLdef]
    exact (union_cost hd hR1).le
  -- an input of the good half outside all crossing events
  have hex : ∃ x ∈ univ.filter (fun x =>
      wt x = K ∧ 0 < bernLaw p x ∧ prunedMiss 𝒜 2 p K x ≤ 1024 * a),
      ∀ m < d, ∀ i : {i // 0 < p i}, ¬ stageEv 𝒜 p K a L α m i x := by
    by_contra hne
    push Not at hne
    have hcov := mass_le_of_cover (bernLaw p) hP0 _ (range d ×ˢ univ)
      (fun c : ℕ × {i // 0 < p i} =>
        univ.filter (fun x => stageEv 𝒜 p K a L α c.1 c.2 x))
      (fun x hx => by
        obtain ⟨m, hm, i, hi⟩ := hne x hx
        exact ⟨(m, i), mem_product.2 ⟨mem_range.2 hm, mem_univ _⟩,
          mem_filter.2 ⟨mem_univ _, hi⟩⟩)
    rw [sum_product] at hcov
    have hsq : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
    have e1 : 1 / (20 * Real.sqrt R) = 1 / Real.sqrt R / 20 := by field_simp
    have e2 : 1 / (5 * Real.sqrt R) = 1 / Real.sqrt R / 5 := by field_simp
    have hinv : 0 < 1 / Real.sqrt R := by positivity
    rw [e1] at htot
    rw [e2] at hπ
    linarith
  obtain ⟨x, hx, hno⟩ := hex
  obtain ⟨hw, hPx, hmiss⟩ := (mem_filter.1 hx).2
  obtain ⟨i, hxi, hout⟩ := hvalid x hw
  have hlive : 0 < p i := live_of_pos hp hPx hxi
  have hpre : ∀ k, k ≤ d → prefOK 𝒜 p K a L k x := by
    intro k
    induction k with
    | zero =>
      intro _ j _ ℓ h1 h0
      omega
    | succ k ih =>
      intro hk j hj ℓ h1 hℓ
      rcases Nat.lt_or_ge ℓ (k + 1) with h | h
      · exact ih (by omega) j hj ℓ h1 (by omega)
      · have hℓk : ℓ = k + 1 := by omega
        subst hℓk
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          have h2 := prunedLoad_one_le_meanLoad 𝒜 zero_le_two hp (K := K) hd j x
          have ht1 : thr a L (0 + 1) = a := by simp [thr, Gpar]
          rw [ht1]
          exact h2.trans (hbalL j hj)
        · have hs := hno (k - 1) (by omega) ⟨j, hj⟩
          have hlt : k - 1 + 1 < d := by omega
          rw [stageEv_of_lt 𝒜 hlt] at hs
          have e : k - 1 + 1 = k := by omega
          rw [e] at hs
          exact le_of_lt (not_le.1 fun h' => hs ⟨h', ih (by omega)⟩)
  have hs := hno (d - 1) (by omega) ⟨i, hlive⟩
  rw [stageEv_of_not_lt 𝒜 (by omega : ¬ d - 1 + 1 < d)] at hs
  have hlt : prunedOut 𝒜 2 p K i x < α / 2 := not_le.1 fun h' => hs ⟨h', hpre d le_rfl⟩
  have hge := prunedOut_ge 𝒜 zero_le_two hp (K := K) i x
  have h1024 : 1024 * a < α / 2 := by
    have e : 1024 * a = 4096 * T / R := by rw [hadef]; ring
    rw [e, div_lt_iff₀ hR0]
    linarith
  linarith

/-- Theorem 1 (finite bound), with the loss from pruning as a hypothesis. -/
theorem search_lower_bound_of_loss {W K d : ℕ} (hfp : SearchBalance.Brouwer W) (hK1 : 1 ≤ K)
    (hKW : K < W) (hd : 1 ≤ d) {σ : Type*} [Fintype σ]
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T)
    (h16 : 16 ≤ α * ((W : ℝ) - K + 1)) (hn : (d : ℝ) - 1 ≤ Lpar d ((W : ℝ) - K + 1))
    (hloss : ∀ p : Fin W → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) → ∑ j, p j = K → ∀ a : ℝ, 0 ≤ a →
      (∀ j, 0 < p j → meanLoad 𝒜 2 p K j ≤ a) →
        ∑ x, sliceLaw p K x * prunedMiss 𝒜 2 p K x ≤ 256 * a / (2 * (1 - 1 / 2) ^ 2)) :
    finiteBound α ((W : ℝ) - K + 1) d ≤ T := by
  by_contra hlt
  push Not at hlt
  have hT0 : 0 ≤ T := by
    obtain ⟨p, hp⟩ := SearchBalance.hypersimplex_nonempty hKW
    have hpb : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j => ⟨hp.1.1 j, hp.1.2 j⟩
    have hpos := pbin_univ_pos hKW.le hpb hp.2
    have h := sliceLaw_sum_le hpb hpos (fun x => 𝒜.expCost x) hcost
    have h0 : 0 ≤ ∑ x, sliceLaw p K x * 𝒜.expCost x := sum_nonneg fun x _ =>
      mul_nonneg (sliceLaw_nonneg hpb x)
        (sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s) (Nat.cast_nonneg _))
    linarith
  obtain ⟨T', hT'def⟩ : ∃ T' : ℝ, T' = (T + finiteBound α ((W : ℝ) - K + 1) d) / 2 := ⟨_, rfl⟩
  have hTT' : T < T' := by rw [hT'def]; linarith
  have hT'lt : T' < finiteBound α ((W : ℝ) - K + 1) d := by rw [hT'def]; linarith
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hT'lt
  exact search_contra hfp hK1 hKW hd 𝒜 hα hα1 hvalid (fun x hx => (hcost x hx).trans hTT'.le)
    h16 hn hloss (hT0.trans_lt hTT') h1 h2

/-- Theorem 1 (finite bound). `R = W - K + 1`, `L = Lpar d R`, `G = Gpar L (d-1)`;
`finiteBound α R d = min (αR/8192) (αR ln(αR/(4e)) / (25.6 L G))`. -/
theorem search_lower_bound {W K d : ℕ} (hfp : SearchBalance.Brouwer W) (hK1 : 1 ≤ K)
    (hKW : K < W) (hd : 1 ≤ d) {σ : Type*} [Fintype σ]
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T)
    (h16 : 16 ≤ α * ((W : ℝ) - K + 1)) (hn : (d : ℝ) - 1 ≤ Lpar d ((W : ℝ) - K + 1)) :
    finiteBound α ((W : ℝ) - K + 1) d ≤ T :=
  search_lower_bound_of_loss hfp hK1 hKW hd 𝒜 hα hα1 hvalid hcost h16 hn
    fun _ hp hK _ ha0 ha => prunedMiss_slice_le 𝒜 hp hK hKW.le (by norm_num) ha0 ha

end AdaptiveSearch
