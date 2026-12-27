module

public import Basic
public import ScoreIntegral
public import WeightedCross
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Reveal systems: chain rule, tower property, score inequality, data processing -/

namespace AdaptiveSearch

open Finset

section General

variable {Ω Θ : Type*} [Fintype Ω]

theorem sub_le_mul_log_div' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using hy.le
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, Real.log_div hy.ne' h.ne'] at hlog
  rw [Real.log_div h.ne' hy.ne']
  linarith only [hlog]

theorem sum_pushLaw_mul [Fintype Θ] [DecidableEq Θ] (μ : Ω → ℝ) (f : Ω → Θ) (F : Θ → ℝ) :
    ∑ t, pushLaw μ f t * F t = ∑ x, μ x * F (f x) := by
  unfold pushLaw
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp

theorem pushLaw_nonneg [DecidableEq Θ] {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : Ω → Θ) (t : Θ) :
    0 ≤ pushLaw μ f t :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hμ x]

theorem le_pushLaw [DecidableEq Θ] {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : Ω → Θ) (x : Ω) :
    μ x ≤ pushLaw μ f (f x) := by
  have h := Finset.single_le_sum (f := fun z => if f z = f x then μ z else 0)
    (fun z _ => by split_ifs <;> simp [hμ z]) (mem_univ x)
  simpa [pushLaw] using h

theorem isLaw_pushLaw [Fintype Θ] [DecidableEq Θ] {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → Θ) :
    IsLaw (pushLaw μ f) := by
  refine ⟨pushLaw_nonneg hμ.1 f, ?_⟩
  have h := sum_pushLaw_mul μ f (fun _ => 1)
  simpa [hμ.2] using h

theorem absCont_pushLaw [DecidableEq Θ] {μ ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (hac : AbsCont μ ν) (f : Ω → Θ) : AbsCont (pushLaw μ f) (pushLaw ν f) := by
  intro t ht
  by_contra hcon
  have h0 : ∀ x, (if f x = t then μ x else 0) ≤ 0 := by
    intro x
    split_ifs with hx
    · by_contra hpos
      have := hac x (not_le.mp hpos)
      have h2 := le_pushLaw hν f x
      rw [hx] at h2
      exact hcon (this.trans_le h2)
    · exact le_rfl
  exact absurd ht (not_lt.mpr (Finset.sum_nonpos fun x _ => h0 x))

theorem klDiv_nonneg {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hac : AbsCont μ ν) :
    0 ≤ klDiv μ ν := by
  have h : ∀ x, μ x - ν x ≤ μ x * Real.log (μ x / ν x) := by
    intro x
    rcases (hμ.1 x).eq_or_lt with h | h
    · rw [← h]; simpa using hν.1 x
    · exact sub_le_mul_log_div' h.le (hac x h)
  have hs := Finset.sum_le_sum fun x (_ : x ∈ univ) => h x
  rw [Finset.sum_sub_distrib, hμ.2, hν.2] at hs
  unfold klDiv
  linarith only [hs]

/-- Data processing for relative entropy under a map. -/
theorem klDiv_pushLaw_le [Fintype Θ] [DecidableEq Θ] {μ ν : Ω → ℝ} (hμ : IsLaw μ)
    (hν : IsLaw ν) (hac : AbsCont μ ν) (f : Ω → Θ) :
    klDiv (pushLaw μ f) (pushLaw ν f) ≤ klDiv μ ν := by
  have e1 : klDiv (pushLaw μ f) (pushLaw ν f) =
      ∑ x, μ x * Real.log (pushLaw μ f (f x) / pushLaw ν f (f x)) :=
    sum_pushLaw_mul μ f fun t => Real.log (pushLaw μ f t / pushLaw ν f t)
  have h : ∀ x, μ x - ν x * (pushLaw μ f (f x) / pushLaw ν f (f x)) ≤
      μ x * Real.log (μ x / ν x) -
        μ x * Real.log (pushLaw μ f (f x) / pushLaw ν f (f x)) := by
    intro x
    have ha := pushLaw_nonneg hμ.1 f (f x)
    have hb := pushLaw_nonneg hν.1 f (f x)
    rcases (hμ.1 x).eq_or_lt with h | h
    · rw [← h]
      simpa using mul_nonneg (hν.1 x) (div_nonneg ha hb)
    · have hn := hac x h
      have ha' := h.trans_le (le_pushLaw hμ.1 f x)
      have hb' := hn.trans_le (le_pushLaw hν.1 f x)
      have hy : 0 < ν x * (pushLaw μ f (f x) / pushLaw ν f (f x)) :=
        mul_pos hn (div_pos ha' hb')
      have h1 := sub_le_mul_log_div' h.le hy
      rw [Real.log_div h.ne' hy.ne', Real.log_mul hn.ne' (div_pos ha' hb').ne'] at h1
      rw [Real.log_div h.ne' hn.ne']
      linarith only [h1]
  have h2 : ∑ x, ν x * (pushLaw μ f (f x) / pushLaw ν f (f x)) ≤ 1 := by
    rw [← sum_pushLaw_mul ν f fun t => pushLaw μ f t / pushLaw ν f t,
      ← (isLaw_pushLaw hμ f).2]
    refine Finset.sum_le_sum fun t _ => ?_
    have ha := pushLaw_nonneg hμ.1 f t
    by_cases hb : pushLaw ν f t = 0
    · simpa [hb] using ha
    · rw [mul_div_cancel₀ _ hb]
  have hs := Finset.sum_le_sum fun x (_ : x ∈ univ) => h x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2, ← e1] at hs
  unfold klDiv at hs ⊢
  linarith only [hs, h2]

theorem pushLaw_pushLaw {Θ' : Type*} [Fintype Θ] [DecidableEq Θ] [DecidableEq Θ']
    (μ : Ω → ℝ) (g : Ω → Θ) (f : Θ → Θ') :
    pushLaw (pushLaw μ g) f = pushLaw μ (f ∘ g) := by
  funext t
  have h := sum_pushLaw_mul μ g fun s => if f s = t then 1 else 0
  simpa [pushLaw] using h

end General

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-! ## Product laws -/

theorem cyl_prodLaw {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (S : Finset ι) (x : ι → A) :
    cyl (prodLaw P) S x = ∏ j ∈ S, P j (x j) := by
  have h1 : ∀ y : ι → A, (if ∀ j ∈ S, y j = x j then prodLaw P y else 0) =
      ∏ j, (if j ∈ S → y j = x j then P j (y j) else 0) := by
    intro y
    by_cases h : ∀ j ∈ S, y j = x j
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (h j)]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj, hne⟩ := h
      exact (Finset.prod_eq_zero (mem_univ j) (by rw [ite_eq_right]; exact fun h => hne (h hj))).symm
  unfold cyl
  rw [Finset.sum_congr rfl fun y _ => h1 y, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => univ) (fun j a => if j ∈ S → a = x j then P j a else 0),
    ← Finset.univ_inter S, ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, (hP j).2]

omit [DecidableEq A] in
theorem isLaw_prodLaw {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) : IsLaw (prodLaw P) := by
  refine ⟨fun x => Finset.prod_nonneg fun j _ => (hP j).1 _, ?_⟩
  unfold prodLaw
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ) (fun j a => P j a)]
  exact Finset.prod_eq_one fun j _ => (hP j).2

/-! ## Cylinders -/

theorem cyl_nonneg {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset ι) (x : ι → A) :
    0 ≤ cyl μ S x :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> simp [hμ y]

theorem le_cyl {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset ι) (x : ι → A) :
    μ x ≤ cyl μ S x := by
  have h := Finset.single_le_sum (f := fun y => if ∀ j ∈ S, y j = x j then μ y else 0)
    (fun y _ => by split_ifs <;> simp [hμ y]) (mem_univ x)
  simpa [cyl] using h

theorem cyl_congr (μ : (ι → A) → ℝ) {S : Finset ι} {x x' : ι → A}
    (h : ∀ i ∈ S, x' i = x i) : cyl μ S x' = cyl μ S x := by
  unfold cyl
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (∀ j ∈ S, y j = x' j) ↔ ∀ j ∈ S, y j = x j :=
    forall₂_congr fun j hj => by rw [h j hj]
  rw [if_congr this rfl rfl]

/-! ## Transcripts -/

omit [Fintype ι] [Fintype A] [DecidableEq A] in
theorem transcriptOf_eq_iff (R : Reveal ι A) (x y : ι → A) :
    transcriptOf R.S y = transcriptOf R.S x ↔ ∀ j ∈ R.S x, y j = x j := by
  constructor
  · intro h j hj
    have h1 : R.S y = R.S x := congrArg Sigma.fst h
    have h2 : (if h : j ∈ R.S y then some (y j) else none) =
        (if h : j ∈ R.S x then some (x j) else none) :=
      congrFun (congrArg (fun τ : (s : Finset ι) × (s → A) =>
        fun j : ι => if h : j ∈ τ.1 then some (τ.2 ⟨j, h⟩) else none) h) j
    simpa [h1, hj] using h2
  · intro h
    have h1 : R.S y = R.S x := R.S_consistent h
    have key : ∀ (s t : Finset ι), s = t → (∀ j ∈ t, y j = x j) →
        (⟨s, fun j => y j⟩ : (s : Finset ι) × (s → A)) = ⟨t, fun j => x j⟩ := by
      rintro s _ rfl h
      congr 1
      funext j
      exact h j j.2
    exact key _ _ h1 h

theorem pushLaw_transcriptOf (R : Reveal ι A) (μ : (ι → A) → ℝ) (x : ι → A) :
    pushLaw μ (transcriptOf R.S) (transcriptOf R.S x) = cyl μ (R.S x) x := by
  unfold pushLaw cyl
  exact Finset.sum_congr rfl fun y _ => if_congr (transcriptOf_eq_iff R x y) rfl rfl

theorem Reveal.div_eq_transcriptKL (R : Reveal ι A) (μ ν : (ι → A) → ℝ) :
    R.div μ ν = transcriptKL R.S μ ν := by
  unfold transcriptKL klDiv Reveal.div
  rw [sum_pushLaw_mul μ (transcriptOf R.S) fun t =>
    Real.log (pushLaw μ (transcriptOf R.S) t / pushLaw ν (transcriptOf R.S) t)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [pushLaw_transcriptOf, pushLaw_transcriptOf]

/-! ## Data processing -/

theorem Reveal.div_nonneg (R : Reveal ι A) {μ ν : (ι → A) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hac : AbsCont μ ν) : 0 ≤ R.div μ ν := by
  rw [R.div_eq_transcriptKL]
  exact klDiv_nonneg (isLaw_pushLaw hμ _) (isLaw_pushLaw hν _) (absCont_pushLaw hν.1 hac _)

theorem Reveal.div_le_klDiv (R : Reveal ι A) {μ ν : (ι → A) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hac : AbsCont μ ν) : R.div μ ν ≤ klDiv μ ν := by
  rw [R.div_eq_transcriptKL]
  exact klDiv_pushLaw_le hμ hν hac _

/-- Data processing to a test bit computed from a seed and the transcript of that seed. -/
theorem Reveal.binaryKL_le_div_mix {σ : Type*} [Fintype σ] {q : σ → ℝ} (hq : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) (Rs : σ → Reveal ι A) (b : σ → (ι → A) → Prop)
    [∀ s x, Decidable (b s x)]
    (hb : ∀ s x y, (∀ i ∈ (Rs s).S x, y i = x i) → (b s y ↔ b s x))
    {μ ν : (ι → A) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hac : AbsCont μ ν) :
    binaryKL (∑ s, q s * ∑ x, if b s x then μ x else 0)
      (∑ s, q s * ∑ x, if b s x then ν x else 0) ≤ ∑ s, q s * (Rs s).div μ ν := by
  classical
  let g : σ × (ι → A) → σ × ((s : Finset ι) × (s → A)) :=
    fun p => (p.1, transcriptOf (Rs p.1).S p.2)
  let f' : σ × ((s : Finset ι) × (s → A)) → Bool :=
    fun p => decide (∃ x, transcriptOf (Rs p.1).S x = p.2 ∧ b p.1 x)
  let mix : ((ι → A) → ℝ) → σ × (ι → A) → ℝ := fun m p => q p.1 * m p.2
  have hlaw : ∀ m : (ι → A) → ℝ, IsLaw m → IsLaw (mix m) := by
    intro m hm
    refine ⟨fun p => mul_nonneg (hq _) (hm.1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [mix, ← Finset.mul_sum, hm.2, mul_one, hq1]
  have hac' : AbsCont (mix μ) (mix ν) := by
    intro p hp
    have hq0 : 0 < q p.1 := by
      rcases (hq p.1).eq_or_lt with h | h
      · simp [mix, ← h] at hp
      · exact h
    exact mul_pos hq0 (hac _ ((mul_pos_iff_of_pos_left hq0).mp hp))
  have hfg : ∀ s x, f' (g (s, x)) = decide (b s x) := by
    intro s x
    exact decide_eq_decide.mpr ⟨fun ⟨y, hy, hby⟩ =>
      (hb s x y ((transcriptOf_eq_iff _ x y).mp hy)).mp hby, fun h => ⟨x, rfl, h⟩⟩
  have e1 : ∀ m : (ι → A) → ℝ, pushLaw (mix m) (f' ∘ g) true =
      ∑ s, q s * ∑ x, if b s x then m x else 0 := by
    intro m
    unfold pushLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, hfg, decide_eq_true_eq, mix, mul_ite, mul_zero]
  have e0 : ∀ m : (ι → A) → ℝ, IsLaw m → pushLaw (mix m) (f' ∘ g) false =
      1 - ∑ s, q s * ∑ x, if b s x then m x else 0 := by
    intro m hm
    have h := (isLaw_pushLaw (hlaw m hm) (f' ∘ g)).2
    rw [Fintype.sum_bool, e1] at h
    linarith only [h]
  have epush : ∀ (m : (ι → A) → ℝ) (s : σ) (x : ι → A),
      pushLaw (mix m) g (g (s, x)) = q s * cyl m ((Rs s).S x) x := by
    intro m s x
    unfold pushLaw cyl
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [g, mix, Prod.mk.injEq, true_and, transcriptOf_eq_iff, mul_ite, mul_zero]
    · intro s' _ hs'
      simp [g, hs']
    · intro h
      exact absurd (mem_univ s) h
  have e2 : klDiv (pushLaw (mix μ) g) (pushLaw (mix ν) g) = ∑ s, q s * (Rs s).div μ ν := by
    unfold klDiv
    rw [sum_pushLaw_mul (mix μ) g fun t =>
      Real.log (pushLaw (mix μ) g t / pushLaw (mix ν) g t), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold Reveal.div
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change q s * μ x * Real.log (pushLaw (mix μ) g (g (s, x)) / pushLaw (mix ν) g (g (s, x))) = _
    rw [epush, epush, mul_assoc]
    by_cases h : q s = 0
    · simp [h]
    · rw [mul_div_mul_left _ _ h]
  have h1 := klDiv_pushLaw_le (isLaw_pushLaw (hlaw μ hμ) g) (isLaw_pushLaw (hlaw ν hν) g)
    (absCont_pushLaw (hlaw ν hν).1 hac' g) f'
  rw [pushLaw_pushLaw, pushLaw_pushLaw, e2] at h1
  refine le_trans (le_of_eq ?_) h1
  unfold klDiv binaryKL
  rw [Fintype.sum_bool, e1, e1, e0 μ hμ, e0 ν hν]

/-! ## Conditional laws and the tower property -/

/-- Conditional law of `X_j` under `μ` given the values revealed before `j`. -/
noncomputable def Reveal.cond (R : Reveal ι A) (μ : (ι → A) → ℝ) (j : ι) (x : ι → A) (y : A) : ℝ :=
  (∑ z, if (∀ i ∈ R.pre j x, z i = x i) ∧ z j = y then μ z else 0) / cyl μ (R.pre j x) x

/-- Local score function `h_t(y) = (f(y)-1)/(t+f(y))`, `f = cond / P_j`. -/
noncomputable def Reveal.score (R : Reveal ι A) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (j : ι)
    (x : ι → A) (t : ℝ) (y : A) : ℝ :=
  densityScore (R.cond μ j x y / P j y) t

/-- A family indexed by reveals is predictable if it depends only on values revealed earlier. -/
def Reveal.Predictable (R : Reveal ι A) {β : Type*} (g : ι → (ι → A) → β) : Prop :=
  ∀ j x x', j ∈ R.S x → (∀ i ∈ R.pre j x, x' i = x i) → g j x' = g j x

/-- Truncated local divergence: the weight integral restricted to `[a,b]`. -/
noncomputable def Reveal.divTrunc (R : Reveal ι A) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (a b : ℝ) : ℝ :=
  ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b, scoreWeight t *
    ∑ y, (R.cond μ j x y - P j y) * R.score μ P j x t y

theorem Reveal.predictable_cond (R : Reveal ι A) (μ : (ι → A) → ℝ) : R.Predictable (R.cond μ) := by
  intro j x x' hj h
  have hpre := (R.consistent hj h).2
  funext y
  unfold Reveal.cond
  rw [hpre, cyl_congr μ h]
  congr 1
  exact Finset.sum_congr rfl fun z _ =>
    if_congr (and_congr (forall₂_congr fun i hi => by rw [h i hi]) Iff.rfl) rfl rfl

theorem Reveal.predictable_score (R : Reveal ι A) (μ : (ι → A) → ℝ) (P : ι → A → ℝ) :
    R.Predictable (R.score μ P) := by
  intro j x x' hj h
  funext t y
  unfold Reveal.score
  rw [R.predictable_cond μ j x x' hj h]

theorem Reveal.sum_cond_mul (R : Reveal ι A) (μ : (ι → A) → ℝ) (j : ι) (x : ι → A)
    (ψ : A → ℝ) :
    ∑ y, R.cond μ j x y * ψ y =
      (∑ z, if ∀ i ∈ R.pre j x, z i = x i then μ z * ψ (z j) else 0) / cyl μ (R.pre j x) x := by
  unfold Reveal.cond
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∀ i ∈ R.pre j x, z i = x i
  · have e : ∀ y, ((∀ i ∈ R.pre j x, z i = x i) ∧ z j = y) ↔ z j = y := fun y => and_iff_right h
    rw [ite_eq_left h]
    simp only [e]
    rw [Finset.sum_ite_eq]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => h h'.1

theorem Reveal.cond_nonneg (R : Reveal ι A) {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (j : ι)
    (x : ι → A) (y : A) : 0 ≤ R.cond μ j x y :=
  _root_.div_nonneg (Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hμ z])
    (cyl_nonneg hμ _ _)

theorem Reveal.isLaw_cond (R : Reveal ι A) {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (j : ι)
    {x : ι → A} (hx : 0 < μ x) : IsLaw (R.cond μ j x) := by
  refine ⟨R.cond_nonneg hμ j x, ?_⟩
  have h : ∑ y, R.cond μ j x y = cyl μ (R.pre j x) x / cyl μ (R.pre j x) x := by
    simpa only [mul_one, cyl] using R.sum_cond_mul μ j x fun _ => 1
  rw [h]
  exact div_self (hx.trans_le (le_cyl hμ _ _)).ne'

theorem Reveal.absCont_cond (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : ∀ x, 0 ≤ μ x) (hac : AbsCont μ (prodLaw P)) (j : ι)
    (x : ι → A) : AbsCont (R.cond μ j x) (P j) := by
  intro y hy
  by_contra hcon
  have hPy : P j y = 0 := le_antisymm (not_lt.mp hcon) ((hP j).1 y)
  have h0 : ∀ z, (if (∀ i ∈ R.pre j x, z i = x i) ∧ z j = y then μ z else 0) = 0 := by
    intro z
    split_ifs with hz
    · by_contra hne
      have hpos := hac z (lt_of_le_of_ne (hμ z) (Ne.symm hne))
      have : prodLaw P z = 0 := Finset.prod_eq_zero (mem_univ j) (by rw [hz.2, hPy])
      exact hpos.ne' this
    · rfl
  simp [Reveal.cond, h0] at hy

theorem tower_abs {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Ω → Prop)
    [DecidableRel E] (hs : ∀ x z, E x z → E z x) (ht : ∀ x z w, E x z → E z w → E x w)
    (F : Ω → ℝ) :
    ∑ x, μ x * (if E x x then F x else 0) =
      ∑ x, μ x * ((∑ z, if E x z then μ z * F z else 0) / ∑ z, if E x z then μ z else 0) := by
  have hc : ∀ x z, E x z →
      (∑ w, if E x w then μ w else 0) = ∑ w, if E z w then μ w else 0 := by
    intro x z h
    exact Finset.sum_congr rfl fun w _ =>
      if_congr ⟨fun h' => ht _ _ _ (hs _ _ h) h', fun h' => ht _ _ _ h h'⟩ rfl rfl
  have key : ∀ z, ∑ x, μ x * ((if E x z then μ z * F z else 0) /
      ∑ w, if E x w then μ w else 0) = μ z * (if E z z then F z else 0) := by
    intro z
    have e : ∀ x, μ x * ((if E x z then μ z * F z else 0) / ∑ w, if E x w then μ w else 0) =
        (if E z x then μ x else 0) * (μ z * F z / ∑ w, if E z w then μ w else 0) := by
      intro x
      by_cases h : E x z
      · rw [ite_eq_left h, ite_eq_left (hs _ _ h), hc x z h]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hs _ _ h'))]
        simp
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul]
    by_cases hz : E z z
    · rw [ite_eq_left hz]
      rcases (hμ z).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have hle : μ z ≤ ∑ w, if E z w then μ w else 0 := by
          have := Finset.single_le_sum (f := fun w => if E z w then μ w else 0)
            (fun w _ => by split_ifs <;> simp [hμ w]) (mem_univ z)
          simpa [hz] using this
        exact mul_div_cancel₀ _ (h0.trans_le hle).ne'
    · have : ∀ w, ¬ E z w := fun w h => hz (ht _ _ _ h (hs _ _ h))
      simp [this]
  rw [Finset.sum_congr rfl fun z _ => (key z).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]

omit [DecidableEq A] in
theorem sum_reveal_swap (R : Reveal ι A) (μ : (ι → A) → ℝ) (a : ι → (ι → A) → ℝ) :
    ∑ x, μ x * ∑ j ∈ R.S x, a j x =
      ∑ j, ∑ x, μ x * (if j ∈ R.S x then a j x else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Tower property: a predictable function of the next revealed value may be replaced by its
conditional expectation. -/
theorem Reveal.tower (R : Reveal ι A) {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {φ : ι → (ι → A) → A → ℝ} (hφ : R.Predictable φ) :
    ∑ x, μ x * ∑ j ∈ R.S x, φ j x (x j) =
      ∑ x, μ x * ∑ j ∈ R.S x, ∑ y, R.cond μ j x y * φ j x y := by
  rw [sum_reveal_swap, sum_reveal_swap]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := tower_abs hμ (fun x z => j ∈ R.S x ∧ ∀ i ∈ R.pre j x, z i = x i)
    (fun x z h => ⟨(R.consistent h.1 h.2).1, by
      rw [(R.consistent h.1 h.2).2]
      exact fun i hi => (h.2 i hi).symm⟩)
    (fun x z w h h' => ⟨h.1, fun i hi =>
      (h'.2 i ((R.consistent h.1 h.2).2 ▸ hi)).trans (h.2 i hi)⟩)
    (fun x => φ j x (x j))
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h)
    (Finset.sum_congr rfl fun x _ => ?_)
  · congr 1
    exact if_congr (by simp) rfl rfl
  · congr 1
    by_cases hj : j ∈ R.S x
    · rw [ite_eq_left hj, R.sum_cond_mul]
      unfold cyl
      congr 1
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : ∀ i ∈ R.pre j x, z i = x i
        · rw [ite_eq_left hz, ite_eq_left ⟨hj, hz⟩, hφ j x z hj hz]
        · rw [ite_eq_right hz, ite_eq_right fun h => hz h.2]
      · exact Finset.sum_congr rfl fun z _ => if_congr (by simp [hj]) rfl rfl
    · simp [hj]

/-! ## Chain rule -/

theorem Reveal.cond_self (R : Reveal ι A) (μ : (ι → A) → ℝ) (j : ι) (x : ι → A) :
    R.cond μ j x (x j) = cyl μ (insert j (R.pre j x)) x / cyl μ (R.pre j x) x := by
  unfold Reveal.cond cyl
  congr 1
  exact Finset.sum_congr rfl fun z _ =>
    if_congr (by rw [Finset.forall_mem_insert, and_comm]) rfl rfl

theorem Reveal.prod_cond (R : Reveal ι A) {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (x : ι → A)
    (hx : 0 < μ x) : ∀ (n : ℕ) (I : Finset ι), I.card = n → I ⊆ R.S x →
      (∀ j ∈ I, R.pre j x ⊆ I) → ∏ j ∈ I, R.cond μ j x (x j) = cyl μ I x / cyl μ ∅ x := by
  have hpos : ∀ I : Finset ι, cyl μ I x ≠ 0 := fun I => (hx.trans_le (le_cyl hμ I x)).ne'
  intro n
  induction n with
  | zero =>
    intro I hI _ _
    rw [Finset.card_eq_zero] at hI
    subst hI
    simp [div_self (hpos ∅)]
  | succ n ih =>
    intro I hI hIS hdown
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image I (fun j => (R.pre j x).card) hne
    have hpre : R.pre m x = I.erase m := by
      apply Finset.Subset.antisymm
      · intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => R.not_mem_pre m x (h ▸ hi), hdown m hm hi⟩
      · intro i hi
        obtain ⟨hne', hiI⟩ := Finset.mem_erase.mp hi
        rcases R.total (hIS hiI) (hIS hm) hne' with h | h
        · exact h
        · exfalso
          have hsub := R.trans (hIS hiI) h
          have hlt : (R.pre m x).card < (R.pre i x).card :=
            Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
              ⟨m, h, R.not_mem_pre m x⟩)
          exact absurd (hmax i hiI) (not_le.mpr hlt)
    have ih' := ih (I.erase m) (by rw [Finset.card_erase_of_mem hm, hI]; rfl)
      ((Finset.erase_subset _ _).trans hIS) (by
        intro j hj
        rw [← hpre] at hj ⊢
        exact R.trans (hIS hm) hj)
    rw [← Finset.mul_prod_erase I _ hm, ih', R.cond_self, hpre, Finset.insert_erase hm]
    exact div_mul_div_cancel₀ (hpos _)

theorem Reveal.log_cyl_ratio (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {x : ι → A}
    (hx : 0 < μ x) :
    Real.log (cyl μ (R.S x) x / cyl (prodLaw P) (R.S x) x) =
      ∑ j ∈ R.S x, Real.log (R.cond μ j x (x j) / P j (x j)) := by
  have hPpos : ∀ j, P j (x j) ≠ 0 := by
    intro j h
    exact (hac x hx).ne' (Finset.prod_eq_zero (mem_univ j) h)
  have hcpos : ∀ j, R.cond μ j x (x j) ≠ 0 := by
    intro j
    rw [R.cond_self]
    exact div_ne_zero (hx.trans_le (le_cyl hμ.1 _ x)).ne' (hx.trans_le (le_cyl hμ.1 _ x)).ne'
  have h1 := R.prod_cond hμ.1 x hx _ (R.S x) rfl subset_rfl fun j hj => R.pre_subset hj
  have h0 : cyl μ ∅ x = 1 := by simp [cyl, hμ.2]
  rw [h0, div_one] at h1
  rw [← Real.log_prod (fun j _ => div_ne_zero (hcpos j) (hPpos j)), Finset.prod_div_distrib, h1,
    cyl_prodLaw hP]

/-- Chain rule: the transcript divergence is the expected sum of the local divergences. -/
theorem Reveal.div_eq_sum_kl (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) :
    R.div μ (prodLaw P) = ∑ x, μ x * ∑ j ∈ R.S x, klDiv (R.cond μ j x) (P j) := by
  have h := R.tower hμ.1 (φ := fun j x y => Real.log (R.cond μ j x y / P j y)) (by
    intro j x x' hj h
    funext y
    change Real.log (R.cond μ j x' y / P j y) = _
    rw [R.predictable_cond μ j x x' hj h])
  unfold klDiv
  rw [← h]
  unfold Reveal.div
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [R.log_cyl_ratio hP hμ hac h0]

/-! ## Local analysis of the score integral -/

theorem scoreWeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ scoreWeight t := by
  unfold scoreWeight
  positivity

theorem continuousOn_scoreWeight {a b : ℝ} (ha : 0 < a) :
    ContinuousOn scoreWeight (Set.Icc a b) := by
  unfold scoreWeight
  refine continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2) fun t ht => ?_
  have : 0 < 1 + t := by linarith only [ht.1, ha]
  positivity

theorem continuousOn_densityScore {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    ContinuousOn (densityScore u) (Set.Icc a b) := by
  unfold densityScore
  refine continuousOn_const.div (continuousOn_id.add continuousOn_const) fun t ht => ?_
  have : 0 < t + u := by linarith only [ht.1, ha, hu]
  exact this.ne'

theorem score_factor {q p t : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : 0 < q → 0 < p) (ht : 0 < t) :
    q - p = (q + t * p) * densityScore (q / p) t := by
  unfold densityScore
  rcases hp.eq_or_lt with h | h
  · have hq0 : q = 0 := by
      by_contra hne
      exact (hqp (lt_of_le_of_ne hq (Ne.symm hne))).ne' h.symm
    subst hq0
    rw [← h]
    simp
  · have : 0 < t + q / p := by positivity
    field_simp
    ring

theorem score_term {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : 0 < q → 0 < p) (t : ℝ) :
    (q - p) * densityScore (q / p) t = p * ((q / p - 1) ^ 2 / (t + q / p)) := by
  unfold densityScore
  rcases hp.eq_or_lt with h | h
  · have hq0 : q = 0 := by
      by_contra hne
      exact (hqp (lt_of_le_of_ne hq (Ne.symm hne))).ne' h.symm
    subst hq0
    rw [← h]
    simp
  · have e : q - p = p * (q / p - 1) := by
      field_simp
    rw [e]
    ring

theorem integral_cs {a b : ℝ} (hab : a ≤ b) {U V C : ℝ → ℝ} (hU : ContinuousOn U (Set.Icc a b))
    (hV : ContinuousOn V (Set.Icc a b)) (hC : ContinuousOn C (Set.Icc a b))
    (h : ∀ t ∈ Set.Icc a b, ∀ s : ℝ, 0 ≤ U t * (s * s) + (-2 * C t) * s + V t) :
    (∫ t in a..b, C t) ^ 2 ≤ (∫ t in a..b, U t) * ∫ t in a..b, V t := by
  have iU : IntervalIntegrable U MeasureTheory.volume a b := hU.intervalIntegrable_of_Icc hab
  have iV : IntervalIntegrable V MeasureTheory.volume a b := hV.intervalIntegrable_of_Icc hab
  have iC : IntervalIntegrable C MeasureTheory.volume a b := hC.intervalIntegrable_of_Icc hab
  have key : ∀ s : ℝ, 0 ≤ (∫ t in a..b, U t) * (s * s) + (-2 * ∫ t in a..b, C t) * s +
      ∫ t in a..b, V t := by
    intro s
    have e : ∫ t in a..b, (U t * (s * s) + (-2 * C t) * s + V t) =
        (∫ t in a..b, U t) * (s * s) + (-2 * ∫ t in a..b, C t) * s + ∫ t in a..b, V t := by
      rw [intervalIntegral.integral_add ((iU.mul_const _).add ((iC.const_mul _).mul_const _)) iV,
        intervalIntegral.integral_add (iU.mul_const _) ((iC.const_mul _).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
    rw [← e]
    exact intervalIntegral.integral_nonneg hab fun t ht => h t ht s
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith only [hd]

section Local

variable {Y : Type*} [Fintype Y] {Q M : Y → ℝ}

theorem localScore_eq (hQ : ∀ y, 0 ≤ Q y) (hM : ∀ y, 0 ≤ M y) (hac : AbsCont Q M) (t : ℝ) :
    scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t =
      ∑ y, M y * (scoreWeight t * ((Q y / M y - 1) ^ 2 / (t + Q y / M y))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [score_term (hQ y) (hM y) (hac y)]
  ring

theorem localScore_nonneg (hQ : ∀ y, 0 ≤ Q y) (hM : ∀ y, 0 ≤ M y) (hac : AbsCont Q M) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t := by
  rw [localScore_eq hQ hM hac]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hM y) (mul_nonneg (scoreWeight_nonneg ht)
    (div_nonneg (sq_nonneg _) (add_nonneg ht (div_nonneg (hQ y) (hM y)))))

theorem localScore_integral (hQ : IsLaw Q) (hM : IsLaw M) (hac : AbsCont Q M) :
    MeasureTheory.IntegrableOn
        (fun t => scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t =
        klDiv Q M := by
  have e : (fun t => scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t) =
      fun t => ∑ y, M y * (scoreWeight t * ((Q y / M y - 1) ^ 2 / (t + Q y / M y))) :=
    funext fun t => localScore_eq hQ.1 hM.1 hac t
  have hf : ∀ y, 0 ≤ Q y / M y := fun y => div_nonneg (hQ.1 y) (hM.1 y)
  have hm : ∀ y, M y * (Q y / M y) = Q y := by
    intro y
    rcases (hM.1 y).eq_or_lt with h | h
    · have hq0 : Q y = 0 := by
        by_contra hne
        exact (hac y (lt_of_le_of_ne (hQ.1 y) (Ne.symm hne))).ne' h.symm
      rw [hq0, ← h]
      simp
    · exact mul_div_cancel₀ _ h.ne'
  have hi : ∀ y ∈ Finset.univ, MeasureTheory.Integrable
      (fun t => M y * (scoreWeight t * ((Q y / M y - 1) ^ 2 / (t + Q y / M y))))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    fun y _ => (scoreIntegral (hf y)).1.const_mul (M y)
  rw [e]
  refine ⟨MeasureTheory.integrable_finsetSum _ hi, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hi]
  calc
    _ = ∑ y, (Q y * Real.log (Q y / M y) - Q y + M y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [MeasureTheory.integral_const_mul, (scoreIntegral (hf y)).2, mul_add, mul_sub,
        ← mul_assoc, hm, mul_one]
    _ = klDiv Q M := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hQ.2, hM.2, sub_add_cancel]
      rfl

theorem localScore_trunc (hQ : IsLaw Q) (hM : IsLaw M) (hac : AbsCont Q M) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t ∧
      ∫ t in a..b, scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t ≤
        klDiv Q M := by
  constructor
  · exact intervalIntegral.integral_nonneg hab fun t ht =>
      localScore_nonneg hQ.1 hM.1 hac (ha.le.trans ht.1)
  · rw [intervalIntegral.integral_of_le hab, ← (localScore_integral hQ hM hac).2]
    refine MeasureTheory.setIntegral_mono_set (localScore_integral hQ hM hac).1 ?_ ?_
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => localScore_nonneg hQ.1 hM.1 hac (le_of_lt ht))
    · exact Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc a b) =>
        (ha.trans ht.1 : t ∈ Set.Ioi 0)

theorem localScore_tendsto (hQ : IsLaw Q) (hM : IsLaw M) (hac : AbsCont Q M) :
    Filter.Tendsto (fun N : ℕ => ∫ t in (1 / ((N : ℝ) + 1))..((N : ℝ) + 1),
      scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t) Filter.atTop
      (nhds (klDiv Q M)) := by
  have hle : ∀ N : ℕ, 1 / ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    intro N
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    exact (div_le_one (by linarith only [h1])).mpr h1 |>.trans h1
  have hU : (⋃ N : ℕ, Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)) = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨N, h1, -⟩
      exact lt_trans (by positivity) h1
    · intro ht
      obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt ht
      obtain ⟨N2, hN2⟩ := exists_nat_ge t
      refine ⟨max N1 N2, lt_of_le_of_lt ?_ hN1, hN2.trans ?_⟩
      · have : (N1 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [this])
      · have : (N2 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith only [this]
  have hmono : Monotone fun N : ℕ => Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1) := by
    intro N N' hNN
    have : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr hNN
    exact Set.Ioc_subset_Ioc (one_div_le_one_div_of_le (by positivity) (by linarith only [this]))
      (by linarith only [this])
  have h := MeasureTheory.tendsto_setIntegral_of_monotone (μ := MeasureTheory.volume)
    (f := fun t => scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t)
    (fun N : ℕ => measurableSet_Ioc) hmono (by rw [hU]; exact (localScore_integral hQ hM hac).1)
  rw [hU, (localScore_integral hQ hM hac).2] at h
  refine h.congr fun N => ?_
  rw [intervalIntegral.integral_of_le (hle N)]

theorem localScore_cs (hQ : IsLaw Q) (hM : IsLaw M) (hac : AbsCont Q M) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (G : ℝ → Y → ℝ)
    (hG : ∀ y, ContinuousOn (fun t => G t y) (Set.Icc a b)) :
    (∫ t in a..b, scoreWeight t * ∑ y, (Q y - M y) * G t y) ^ 2 ≤
      klDiv Q M * ∫ t in a..b, scoreWeight t * ∑ y, (Q y + t * M y) * G t y ^ 2 := by
  have hw := continuousOn_scoreWeight (b := b) ha
  have hh : ∀ y, ContinuousOn (fun t => densityScore (Q y / M y) t) (Set.Icc a b) :=
    fun y => continuousOn_densityScore (div_nonneg (hQ.1 y) (hM.1 y)) ha
  have hlin : ∀ y, ContinuousOn (fun t : ℝ => Q y + t * M y) (Set.Icc a b) :=
    fun y => continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have cU : ContinuousOn
      (fun t => scoreWeight t * ∑ y, (Q y - M y) * densityScore (Q y / M y) t) (Set.Icc a b) :=
    hw.mul (continuousOn_finsetSum _ fun y _ => continuousOn_const.mul (hh y))
  have cV : ContinuousOn
      (fun t => scoreWeight t * ∑ y, (Q y + t * M y) * G t y ^ 2) (Set.Icc a b) :=
    hw.mul (continuousOn_finsetSum _ fun y _ => (hlin y).mul ((hG y).pow 2))
  have cC : ContinuousOn
      (fun t => scoreWeight t * ∑ y, (Q y - M y) * G t y) (Set.Icc a b) :=
    hw.mul (continuousOn_finsetSum _ fun y _ => continuousOn_const.mul (hG y))
  have hcs := integral_cs hab cU cV cC (by
    intro t ht s
    have ht0 : 0 < t := ha.trans_le ht.1
    have hf : ∀ y, Q y - M y = (Q y + t * M y) * densityScore (Q y / M y) t :=
      fun y => score_factor (hQ.1 y) (hM.1 y) (hac y) ht0
    have e : scoreWeight t * (∑ y, (Q y - M y) * densityScore (Q y / M y) t) * (s * s) +
        (-2 * (scoreWeight t * ∑ y, (Q y - M y) * G t y)) * s +
        scoreWeight t * ∑ y, (Q y + t * M y) * G t y ^ 2 =
        scoreWeight t * ∑ y, (Q y + t * M y) * (densityScore (Q y / M y) t * s - G t y) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hf y]
      ring
    rw [e]
    exact mul_nonneg (scoreWeight_nonneg ht0.le) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (add_nonneg (hQ.1 y) (mul_nonneg ht0.le (hM.1 y))) (sq_nonneg _)))
  refine hcs.trans (mul_le_mul_of_nonneg_right (localScore_trunc hQ hM hac ha hab).2 ?_)
  exact intervalIntegral.integral_nonneg hab fun t ht =>
    mul_nonneg (scoreWeight_nonneg (ha.le.trans ht.1)) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (add_nonneg (hQ.1 y) (mul_nonneg (ha.le.trans ht.1) (hM.1 y))) (sq_nonneg _))

end Local

/-! ## Truncated identities and the global score inequality -/

theorem sum_lin_aux {Y : Type*} [Fintype Y] (q p g : Y → ℝ) (w : ℝ) (hq : ∑ y, q y = 1) :
    ∑ y, q y * (w * (g y - ∑ y', p y' * g y')) = w * ∑ y, (q y - p y) * g y := by
  have e2 : ∑ y, (q y - p y) * g y = ∑ y, q y * g y - ∑ y, p y * g y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e2]
  calc
    _ = ∑ y, (w * (q y * g y) - w * (∑ y', p y' * g y') * q y) :=
      Finset.sum_congr rfl fun y _ => by ring
    _ = w * ∑ y, q y * g y - w * (∑ y', p y' * g y') * ∑ y, q y := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      rw [hq]
      ring

theorem sum_quad_aux {Y : Type*} [Fintype Y] (q p g : Y → ℝ) (w t : ℝ) (hq : ∑ y, q y = 1) :
    ∑ y, q y * (w * (g y ^ 2 + t * ∑ y', p y' * g y' ^ 2)) =
      w * ∑ y, (q y + t * p y) * g y ^ 2 := by
  have e2 : ∑ y, (q y + t * p y) * g y ^ 2 = ∑ y, q y * g y ^ 2 + t * ∑ y, p y * g y ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e2]
  calc
    _ = ∑ y, (w * (q y * g y ^ 2) + w * (t * ∑ y', p y' * g y' ^ 2) * q y) :=
      Finset.sum_congr rfl fun y _ => by ring
    _ = w * ∑ y, q y * g y ^ 2 + w * (t * ∑ y', p y' * g y' ^ 2) * ∑ y, q y := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      rw [hq]
      ring

theorem Reveal.continuousOn_score (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) {a b : ℝ} (ha : 0 < a) (j : ι) (x : ι → A) (y : A) :
    ContinuousOn (fun t => R.score μ P j x t y) (Set.Icc a b) :=
  continuousOn_densityScore (_root_.div_nonneg (R.cond_nonneg hμ.1 j x y) ((hP j).1 y)) ha

/-- Tower property under the integral sign. -/
theorem Reveal.tower_integral (R : Reveal ι A) {μ : (ι → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {a b : ℝ}
    (hab : a ≤ b) {G : ι → (ι → A) → ℝ → A → ℝ} (hG : R.Predictable G)
    (hcont : ∀ j x y, ContinuousOn (fun t => G j x t y) (Set.Icc a b)) :
    ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b, G j x t (x j) =
      ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b, ∑ y, R.cond μ j x y * G j x t y := by
  have h := R.tower hμ (φ := fun j x y => ∫ t in a..b, G j x t y) (by
    intro j x x' hj h
    funext y
    change ∫ t in a..b, G j x' t y = _
    rw [hG j x x' hj h])
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun y _ =>
    ((hcont j x y).intervalIntegrable_of_Icc hab).const_mul _]
  exact Finset.sum_congr rfl fun y _ => (intervalIntegral.integral_const_mul _ _).symm

theorem Reveal.linear_eq (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ι → (ι → A) → ℝ → A → ℝ} (hg : R.Predictable g)
    (hcont : ∀ j x y, ContinuousOn (fun t => g j x t y) (Set.Icc a b)) :
    ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * (g j x t (x j) - ∑ y, P j y * g j x t y) =
      ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * ∑ y, (R.cond μ j x y - P j y) * g j x t y := by
  have hw := continuousOn_scoreWeight (b := b) ha
  have h := R.tower_integral hμ hab
    (G := fun j x t y => scoreWeight t * (g j x t y - ∑ y', P j y' * g j x t y')) (by
      intro j x x' hj h
      funext t y
      change scoreWeight t * (g j x' t y - ∑ y', P j y' * g j x' t y') = _
      rw [hg j x x' hj h])
    (fun j x y => hw.mul ((hcont j x y).sub
      (continuousOn_finsetSum _ fun y' _ => continuousOn_const.mul (hcont j x y'))))
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hμ x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext t
    exact sum_lin_aux _ _ _ _ (R.isLaw_cond hμ j h0).2

theorem Reveal.quad_eq (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ι → (ι → A) → ℝ → A → ℝ} (hg : R.Predictable g)
    (hcont : ∀ j x y, ContinuousOn (fun t => g j x t y) (Set.Icc a b)) :
    ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * (g j x t (x j) ^ 2 + t * ∑ y, P j y * g j x t y ^ 2) =
      ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * ∑ y, (R.cond μ j x y + t * P j y) * g j x t y ^ 2 := by
  have hw := continuousOn_scoreWeight (b := b) ha
  have h := R.tower_integral hμ hab
    (G := fun j x t y => scoreWeight t * (g j x t y ^ 2 + t * ∑ y', P j y' * g j x t y' ^ 2)) (by
      intro j x x' hj h
      funext t y
      change scoreWeight t * (g j x' t y ^ 2 + t * ∑ y', P j y' * g j x' t y' ^ 2) = _
      rw [hg j x x' hj h])
    (fun j x y => hw.mul (((hcont j x y).pow 2).add (continuousOn_id.mul
      (continuousOn_finsetSum _ fun y' _ => continuousOn_const.mul ((hcont j x y').pow 2)))))
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hμ x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext t
    exact sum_quad_aux _ _ _ _ _ (R.isLaw_cond hμ j h0).2

theorem Reveal.divTrunc_eq_linear (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    R.divTrunc μ P a b = ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b, scoreWeight t *
      (R.score μ P j x t (x j) - ∑ y, P j y * R.score μ P j x t y) :=
  (R.linear_eq hμ.1 ha hab (R.predictable_score μ P)
    (fun j x y => R.continuousOn_score hP hμ ha j x y)).symm

theorem Reveal.divTrunc_eq_quadratic (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    R.divTrunc μ P a b = ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b, scoreWeight t *
      (R.score μ P j x t (x j) ^ 2 + t * ∑ y, P j y * R.score μ P j x t y ^ 2) := by
  rw [R.quad_eq hμ.1 ha hab (R.predictable_score μ P)
    (fun j x y => R.continuousOn_score hP hμ ha j x y)]
  unfold Reveal.divTrunc
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : 0 < t := ha.trans_le ht.1
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  change (R.cond μ j x y - P j y) * densityScore (R.cond μ j x y / P j y) t =
    (R.cond μ j x y + t * P j y) * densityScore (R.cond μ j x y / P j y) t ^ 2
  rw [sq, ← mul_assoc, ← score_factor (R.cond_nonneg hμ.1 j x y) ((hP j).1 y)
    (R.absCont_cond hP hμ.1 hac j x y) ht0]

theorem Reveal.divTrunc_nonneg (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : 0 ≤ R.divTrunc μ P a b := by
  unfold Reveal.divTrunc
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonneg h0.le (Finset.sum_nonneg fun j _ =>
      (localScore_trunc (R.isLaw_cond hμ.1 j h0) (hP j) (R.absCont_cond hP hμ.1 hac j x)
        ha hab).1)

theorem Reveal.divTrunc_le_div (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : R.divTrunc μ P a b ≤ R.div μ (prodLaw P) := by
  rw [R.div_eq_sum_kl hP hμ hac]
  unfold Reveal.divTrunc
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      (localScore_trunc (R.isLaw_cond hμ.1 j h0) (hP j) (R.absCont_cond hP hμ.1 hac j x)
        ha hab).2) h0.le

theorem Reveal.tendsto_divTrunc (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) :
    Filter.Tendsto (fun N : ℕ => R.divTrunc μ P (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1))
      Filter.atTop (nhds (R.div μ (prodLaw P))) := by
  rw [R.div_eq_sum_kl hP hμ hac]
  unfold Reveal.divTrunc
  refine tendsto_finsetSum _ fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · simp only [← h0, zero_mul]
    exact tendsto_const_nhds
  · exact (tendsto_finsetSum _ fun j _ =>
      localScore_tendsto (R.isLaw_cond hμ.1 j h0) (hP j)
        (R.absCont_cond hP hμ.1 hac j x)).const_mul (μ x)

/-- Global score inequality `|A|² ≤ D(μ_B ∥ P_B) J` for predictable scores. -/
theorem Reveal.score_inequality (R : Reveal ι A) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {g : ι → (ι → A) → ℝ → A → ℝ} (hg : R.Predictable g)
    (hcont : ∀ j x y, ContinuousOn (fun t => g j x t y) (Set.Icc a b)) :
    (∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * (g j x t (x j) - ∑ y, P j y * g j x t y)) ^ 2 ≤
      R.div μ (prodLaw P) * ∑ x, μ x * ∑ j ∈ R.S x, ∫ t in a..b,
        scoreWeight t * (g j x t (x j) ^ 2 + t * ∑ y, P j y * g j x t y ^ 2) := by
  rw [R.linear_eq hμ.1 ha hab hg hcont, R.quad_eq hμ.1 ha hab hg hcont,
    R.div_eq_sum_kl hP hμ hac]
  have hK : ∀ x, 0 < μ x → ∀ j, 0 ≤ klDiv (R.cond μ j x) (P j) := fun x h0 j =>
    klDiv_nonneg (R.isLaw_cond hμ.1 j h0) (hP j) (R.absCont_cond hP hμ.1 hac j x)
  have hJ : ∀ x j, 0 ≤ ∫ t in a..b,
      scoreWeight t * ∑ y, (R.cond μ j x y + t * P j y) * g j x t y ^ 2 := fun x j =>
    intervalIntegral.integral_nonneg hab fun t ht =>
      mul_nonneg (scoreWeight_nonneg (ha.le.trans ht.1)) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (add_nonneg (R.cond_nonneg hμ.1 j x y)
          (mul_nonneg (ha.le.trans ht.1) ((hP j).1 y))) (sq_nonneg _))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
    (fun x _ => ?_)
  · rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (Finset.sum_nonneg fun j _ => hK x h0 j)
  · exact mul_nonneg (hμ.1 x) (Finset.sum_nonneg fun j _ => hJ x j)
  · rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul, zero_mul]
      norm_num
    · have hin := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R.S x)
        (fun j _ => hK x h0 j) (fun j _ => hJ x j) (fun j _ =>
          localScore_cs (R.isLaw_cond hμ.1 j h0) (hP j) (R.absCont_cond hP hμ.1 hac j x)
            ha hab (g j x) (hcont j x))
      calc
        _ = μ x ^ 2 * (∑ j ∈ R.S x, ∫ t in a..b,
            scoreWeight t * ∑ y, (R.cond μ j x y - P j y) * g j x t y) ^ 2 := mul_pow _ _ _
        _ ≤ μ x ^ 2 * ((∑ j ∈ R.S x, klDiv (R.cond μ j x) (P j)) * ∑ j ∈ R.S x, ∫ t in a..b,
            scoreWeight t * ∑ y, (R.cond μ j x y + t * P j y) * g j x t y ^ 2) :=
          mul_le_mul_of_nonneg_left hin (sq_nonneg _)
        _ = _ := by ring

end AdaptiveSearch
