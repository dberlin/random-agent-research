module

public import Basic
public import RevealTheory
public import Serial
public import SliceCross
public import VariancePotential
public import RefinedDefs

@[expose] public section

/-! # The nonadaptive first stage of Theorem 4

(paper, "A refined recurrence on the slice", "The price of conditioning" and "The first stage")

A fixed set `U` of coordinates revealed in increasing order (`constReveal U`) has transcript
divergence `D(μ_U ∥ ν_U)`.  This divergence is monotone in `U` (data processing), the local
divergence of a coordinate is supermodular in the conditioning set, and the chain rule over a
fixed set gives the gain of `m` independent copies of a nonadaptive first batch
(`nonadaptive_union`).  Combined with the price of conditioning this gives one crossing on the
slice for the nonadaptive first stage (`nonadaptive_slice_crossing`). -/

namespace AdaptiveSearch

open Finset

/-- Reveal a fixed set `U` of coordinates in increasing order. -/
def constReveal {ι A : Type*} [LinearOrder ι] (U : Finset ι) : Reveal ι A where
  S _ := U
  pre j _ := U.filter (· < j)
  pre_subset _ := filter_subset _ _
  not_mem_pre j _ := by simp
  total {j j'} _ hj hj' hne := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (mem_filter.2 ⟨hj, h⟩)
    · exact Or.inr (mem_filter.2 ⟨hj', h⟩)
  trans {j j'} _ _ hj' := by
    intro i hi
    simp only [mem_filter] at hi hj' ⊢
    exact ⟨hi.1, hi.2.trans hj'.2⟩
  consistent hj _ := ⟨hj, rfl⟩
  S_consistent _ := rfl

section SetDiv

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- `D(μ_U ∥ ν_U)` written with cylinders. -/
noncomputable def setDiv (μ ν : (ι → A) → ℝ) (U : Finset ι) : ℝ :=
  ∑ x, μ x * Real.log (cyl μ U x / cyl ν U x)

theorem constReveal_div [LinearOrder ι] (U : Finset ι) (μ ν : (ι → A) → ℝ) :
    (constReveal (A := A) U).div μ ν = setDiv μ ν U := rfl

omit [Fintype ι] [Fintype A] in
/-- The restriction of an input to `U`. -/
def restr (U : Finset ι) (x : ι → A) : ι → Option A := fun j => if j ∈ U then some (x j) else none

omit [Fintype ι] [Fintype A] [DecidableEq A] in
theorem restr_eq_iff (U : Finset ι) (x y : ι → A) :
    restr U y = restr U x ↔ ∀ j ∈ U, y j = x j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ U <;> simp [restr, hj]

theorem pushLaw_restr (U : Finset ι) (μ : (ι → A) → ℝ) (x : ι → A) :
    pushLaw μ (restr U) (restr U x) = cyl μ U x := by
  unfold pushLaw cyl
  exact sum_congr rfl fun y _ => if_congr (restr_eq_iff U x y) rfl rfl

theorem setDiv_eq_klDiv (μ ν : (ι → A) → ℝ) (U : Finset ι) :
    setDiv μ ν U = klDiv (pushLaw μ (restr U)) (pushLaw ν (restr U)) := by
  unfold klDiv setDiv
  rw [sum_pushLaw_mul μ (restr U) fun t => Real.log (pushLaw μ (restr U) t / pushLaw ν (restr U) t)]
  exact sum_congr rfl fun x _ => by rw [pushLaw_restr, pushLaw_restr]

omit [Fintype ι] [Fintype A] [DecidableEq A] in
theorem restr_comp {X Y : Finset ι} (hXY : X ⊆ Y) :
    (restr X : (ι → A) → ι → Option A) =
      (fun f : ι → Option A => fun j => if j ∈ X then f j else none) ∘ restr Y := by
  funext x j
  by_cases hj : j ∈ X
  · simp [restr, hj, hXY hj]
  · simp [restr, hj]

/-- (1) Monotonicity of the fixed-set divergence (data processing). -/
theorem setDiv_mono {μ ν : (ι → A) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hac : AbsCont μ ν)
    {X Y : Finset ι} (hXY : X ⊆ Y) : setDiv μ ν X ≤ setDiv μ ν Y := by
  rw [setDiv_eq_klDiv, setDiv_eq_klDiv μ ν Y, restr_comp hXY, ← pushLaw_pushLaw,
    ← pushLaw_pushLaw]
  exact klDiv_pushLaw_le (isLaw_pushLaw hμ _) (isLaw_pushLaw hν _) (absCont_pushLaw hν.1 hac _) _

theorem setDiv_nonneg {μ ν : (ι → A) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hac : AbsCont μ ν)
    (U : Finset ι) : 0 ≤ setDiv μ ν U := by
  rw [setDiv_eq_klDiv]
  exact klDiv_nonneg (isLaw_pushLaw hμ _) (isLaw_pushLaw hν _) (absCont_pushLaw hν.1 hac _)

/-! ## The local divergence and its supermodularity -/

/-- Expected divergence of the law of `X_j` given `X_X` from `P_j`. -/
noncomputable def locDiv (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (X : Finset ι) (j : ι) : ℝ :=
  ∑ x, μ x * Real.log (cyl μ (insert j X) x / (cyl μ X x * P j (x j)))

/-- Replace coordinate `j` by an independent `P_j` letter. -/
noncomputable def resample (μ : (ι → A) → ℝ) (P : ι → A → ℝ) (j : ι) (y : ι → A) : ℝ :=
  P j (y j) * ∑ b, μ (Function.update y j b)

theorem sum_mul_sum_update (j : ι) (G μ : (ι → A) → ℝ) :
    ∑ y, G y * ∑ b, μ (Function.update y j b) =
      ∑ z, μ z * ∑ c, G (Function.update z j c) := by
  calc ∑ y, G y * ∑ b, μ (Function.update y j b)
      = ∑ y, G y * ∑ z, (if ∀ i, i ≠ j → z i = y i then μ z else 0) :=
        sum_congr rfl fun y _ => by rw [sum_fiber]
    _ = ∑ z, μ z * ∑ y, (if ∀ i, i ≠ j → y i = z i then G y else 0) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
        have e : (∀ i, i ≠ j → z i = y i) ↔ (∀ i, i ≠ j → y i = z i) :=
          ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
        rw [if_congr e rfl rfl]
        split_ifs <;> ring
    _ = _ := sum_congr rfl fun z _ => by rw [sum_fiber]

theorem isLaw_resample {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (j : ι) : IsLaw (resample μ P j) := by
  refine ⟨fun y => mul_nonneg ((hP j).1 _) (sum_nonneg fun b _ => hμ.1 _), ?_⟩
  unfold resample
  rw [sum_mul_sum_update j (fun y => P j (y j)) μ]
  simp [(hP j).2, hμ.2]

omit [DecidableEq ι] [DecidableEq A] in
theorem pos_of_prodLaw_pos {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) {x : ι → A}
    (hx : 0 < prodLaw P x) (j : ι) : 0 < P j (x j) := by
  rcases ((hP j).1 (x j)).eq_or_lt with h | h
  · exfalso
    have : prodLaw P x = 0 := prod_eq_zero (mem_univ j) h.symm
    linarith
  · exact h

omit [DecidableEq A] in
theorem absCont_resample {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j))
    (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) (j : ι) : AbsCont μ (resample μ P j) := by
  intro x hx
  refine mul_pos (pos_of_prodLaw_pos hP (hac x hx) j) (lt_of_lt_of_le hx ?_)
  have h := single_le_sum (f := fun b => μ (Function.update x j b)) (fun b _ => hμ.1 _)
    (mem_univ (x j))
  simpa using h

theorem cyl_resample (μ : (ι → A) → ℝ) (P : ι → A → ℝ) {j : ι} {X : Finset ι} (hj : j ∉ X)
    (x : ι → A) : cyl (resample μ P j) (insert j X) x = P j (x j) * cyl μ X x := by
  unfold cyl resample
  have e : ∀ y : ι → A, (if ∀ k ∈ insert j X, y k = x k then
      P j (y j) * ∑ b, μ (Function.update y j b) else 0) =
      (if ∀ k ∈ insert j X, y k = x k then P j (y j) else 0) *
        ∑ b, μ (Function.update y j b) := fun y => by split_ifs <;> simp
  rw [sum_congr rfl fun y _ => e y,
    sum_mul_sum_update j (fun y => if ∀ k ∈ insert j X, y k = x k then P j (y j) else 0) μ,
    mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e2 : ∀ c : A, (if ∀ k ∈ insert j X, Function.update z j c k = x k then
      P j (Function.update z j c j) else 0) =
      if c = x j then (if ∀ k ∈ X, z k = x k then P j (x j) else 0) else 0 := by
    intro c
    have hiff : (∀ k ∈ insert j X, Function.update z j c k = x k) ↔
        c = x j ∧ ∀ k ∈ X, z k = x k := by
      constructor
      · intro h
        refine ⟨by simpa using h j (mem_insert_self j X), fun k hk => ?_⟩
        have hkj : k ≠ j := fun h' => hj (h' ▸ hk)
        simpa [Function.update_of_ne hkj] using h k (mem_insert_of_mem hk)
      · rintro ⟨hc, h⟩ k hk
        rcases mem_insert.1 hk with rfl | hk
        · simpa using hc
        · have hkj : k ≠ j := fun h' => hj (h' ▸ hk)
          rw [Function.update_of_ne hkj]
          exact h k hk
    by_cases hc : c = x j
    · subst hc
      by_cases hX : ∀ k ∈ X, z k = x k
      · rw [ite_eq_left (hiff.2 ⟨rfl, hX⟩), ite_eq_left rfl, ite_eq_left hX]
        simp
      · rw [ite_eq_right (fun h => hX (hiff.1 h).2), ite_eq_left rfl, ite_eq_right hX]
    · rw [ite_eq_right (fun h => hc (hiff.1 h).1), ite_eq_right hc]
  rw [sum_congr rfl fun c _ => e2 c, sum_ite_eq' univ (x j), ite_eq_left (mem_univ _)]
  split_ifs <;> ring

theorem locDiv_eq (μ : (ι → A) → ℝ) (P : ι → A → ℝ) {j : ι} {X : Finset ι} (hj : j ∉ X) :
    locDiv μ P X j = setDiv μ (resample μ P j) (insert j X) := by
  unfold locDiv setDiv
  refine sum_congr rfl fun x _ => ?_
  rw [cyl_resample μ P hj, mul_comm (P j (x j))]

/-- (2) Supermodularity of the local divergence. -/
theorem locDiv_mono {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {X X' : Finset ι} {j : ι} (hXX : X ⊆ X') (hj : j ∉ X') :
    locDiv μ P X j ≤ locDiv μ P X' j := by
  rw [locDiv_eq μ P (fun h => hj (hXX h)), locDiv_eq μ P hj]
  exact setDiv_mono hμ (isLaw_resample hP hμ j) (absCont_resample hP hμ hac j)
    (insert_subset_insert j hXX)

theorem locDiv_nonneg {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {X : Finset ι} {j : ι} (hj : j ∉ X) : 0 ≤ locDiv μ P X j := by
  rw [locDiv_eq μ P hj]
  exact setDiv_nonneg hμ (isLaw_resample hP hμ j) (absCont_resample hP hμ hac j) _

/-- A deterministic coordinate has zero local divergence. -/
theorem locDiv_eq_zero {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {j : ι} (hj : ¬ Stochastic P j) (X : Finset ι) :
    locDiv μ P X j = 0 := by
  unfold Stochastic at hj
  push Not at hj
  obtain ⟨y0, hy0⟩ := hj
  have hpt : ∀ y, 0 < P j y → y = y0 := by
    intro y hy
    by_contra hne
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ {y0, y}) (fun b _ _ => (hP j).1 b)
      (f := P j)
    rw [sum_pair (Ne.symm hne), (hP j).2] at h
    linarith
  have hsupp : ∀ z, 0 < μ z → z j = y0 := fun z hz =>
    hpt _ (pos_of_prodLaw_pos hP (hac z hz) j)
  unfold locDiv
  refine sum_eq_zero fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · have hxj := hsupp x h0
    have hP1 : P j (x j) = 1 := by
      have h := single_le_sum (f := P j) (fun b _ => (hP j).1 b) (mem_univ (x j))
      rw [(hP j).2] at h
      rw [hxj] at h ⊢
      linarith
    have hc : cyl μ (insert j X) x = cyl μ X x := by
      unfold cyl
      refine sum_congr rfl fun z _ => ?_
      by_cases hX : ∀ k ∈ X, z k = x k
      · by_cases hzj : z j = x j
        · have : ∀ k ∈ insert j X, z k = x k := by
            intro k hk
            rcases mem_insert.1 hk with rfl | hk
            · exact hzj
            · exact hX k hk
          rw [ite_eq_left this, ite_eq_left hX]
        · have hz0 : μ z = 0 := by
            rcases (hμ.1 z).eq_or_lt with h | h
            · exact h.symm
            · exact absurd ((hsupp z h).trans hxj.symm) hzj
          have : ¬ ∀ k ∈ insert j X, z k = x k := fun h => hzj (h j (mem_insert_self j X))
          rw [ite_eq_right this, ite_eq_left hX, hz0]
      · have : ¬ ∀ k ∈ insert j X, z k = x k := fun h =>
          hX fun k hk => h k (mem_insert_of_mem hk)
        rw [ite_eq_right this, ite_eq_right hX]
    have hpos : 0 < cyl μ X x := lt_of_lt_of_le h0 (le_cyl hμ.1 X x)
    rw [hc, hP1, mul_one, div_self hpos.ne', Real.log_one, mul_zero]

/-! ## The chain rule for a fixed set -/

omit [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] in
theorem telescope_filter [LinearOrder ι] (c : Finset ι → ℝ) (U : Finset ι) :
    ∑ j ∈ U, (c (U.filter (· ≤ j)) - c (U.filter (· < j))) = c U - c ∅ := by
  classical
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert M s hlt ih =>
    have hM : M ∉ s := fun h => lt_irrefl M (hlt M h)
    rw [sum_insert hM]
    have e1 : (insert M s).filter (· ≤ M) = insert M s := by
      ext i
      simp only [mem_filter, mem_insert, and_iff_left_iff_imp]
      rintro (rfl | hi)
      · exact le_rfl
      · exact (hlt i hi).le
    have e2 : (insert M s).filter (· < M) = s := by
      ext i
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hi, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hi
      · intro hi
        exact ⟨Or.inr hi, hlt i hi⟩
    have e3 : ∀ j ∈ s, (c ((insert M s).filter (· ≤ j)) - c ((insert M s).filter (· < j))) =
        (c (s.filter (· ≤ j)) - c (s.filter (· < j))) := by
      intro j hj
      have hjM := hlt j hj
      rw [filter_insert, filter_insert, ite_eq_right (not_le.2 hjM), ite_eq_right (not_lt.2 hjM.le)]
    rw [e1, e2, sum_congr rfl e3, ih]
    ring

theorem cyl_empty {μ : (ι → A) → ℝ} (hμ : IsLaw μ) (x : ι → A) : cyl μ ∅ x = 1 := by
  unfold cyl
  simpa using hμ.2

/-- (3) The chain rule for a fixed set. -/
theorem setDiv_chain [LinearOrder ι] {μ : (ι → A) → ℝ} {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j))
    (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) (U : Finset ι) :
    setDiv μ (prodLaw P) U = ∑ j ∈ U, locDiv μ P (U.filter (· < j)) j := by
  unfold setDiv locDiv
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  congr 1
  have hcyl : ∀ S, 0 < cyl μ S x := fun S => lt_of_lt_of_le h0 (le_cyl hμ.1 S x)
  have hPx : ∀ j, 0 < P j (x j) := pos_of_prodLaw_pos hP (hac x h0)
  have eins : ∀ j ∈ U, insert j (U.filter (· < j)) = U.filter (· ≤ j) := by
    intro j hj
    ext i
    simp only [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hi, h⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hi, h.le⟩
    · rintro ⟨hi, h⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl h
  rw [cyl_prodLaw hP, Real.log_div (hcyl U).ne' (prod_pos fun j _ => hPx j).ne',
    Real.log_prod (fun j _ => (hPx j).ne')]
  have e : ∀ j ∈ U, Real.log (cyl μ (insert j (U.filter (· < j))) x /
      (cyl μ (U.filter (· < j)) x * P j (x j))) =
      (Real.log (cyl μ (U.filter (· ≤ j)) x) - Real.log (cyl μ (U.filter (· < j)) x)) -
        Real.log (P j (x j)) := by
    intro j hj
    rw [eins j hj, Real.log_div (hcyl _).ne' (mul_pos (hcyl _) (hPx j)).ne',
      Real.log_mul (hcyl _).ne' (hPx j).ne']
    ring
  rw [sum_congr rfl e, sum_sub_distrib, telescope_filter (fun S => Real.log (cyl μ S x)) U,
    cyl_empty hμ, Real.log_one, sub_zero]

omit [Fintype A] [DecidableEq A] in
theorem sum_eq_sum_ite (U : Finset ι) (f : ι → ℝ) :
    ∑ j ∈ U, f j = ∑ j, if j ∈ U then f j else 0 := by
  rw [sum_ite_mem, univ_inter]

end SetDiv

/-! ## Independent copies of a nonadaptive first batch -/

theorem geom_first {a : ℝ} (ha0 : 0 < a) (m : ℕ) :
    (1 - (1 - a) ^ m) / a = ∑ i ∈ range m, (1 - a) ^ i := by
  have h := geom_sum_mul (1 - a) m
  rw [div_eq_iff ha0.ne']
  linear_combination h

/-- (4) `m` independent copies of a nonadaptive batch gain the factor `(1 - (1-a)^m)/a`. -/
theorem nonadaptive_union {σ ι A : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype A] [DecidableEq A]
    {q : σ → ℝ} (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (Q : σ → Finset ι)
    {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j)) {μ : (ι → A) → ℝ} (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hload : ∀ j, Stochastic P j → (∑ s, if j ∈ Q s then q s else 0) ≤ a) (m : ℕ) :
    (1 - (1 - a) ^ m) / a * ∑ s, q s * (constReveal (A := A) (Q s)).div μ (prodLaw P) ≤
      ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
        (constReveal (A := A) (univ.biUnion fun i => Q (ω i))).div μ (prodLaw P) := by
  let hf : ι → σ → ℝ := fun j s => locDiv μ P ((Q s).filter (· < j)) j
  have hnot : ∀ (j : ι) (X : Finset ι), j ∉ X.filter (· < j) := fun j X => by simp
  -- the first copy requesting `j` sees less than the union
  have hA : ∀ ω : Fin m → σ, ∑ j, serialG (fun _ => (1 : ℝ)) (fun s => j ∈ Q s) (hf j) ω ≤
      (constReveal (A := A) (univ.biUnion fun i => Q (ω i))).div μ (prodLaw P) := by
    intro ω
    rw [constReveal_div, setDiv_chain hP hμ hac, sum_eq_sum_ite (univ.biUnion fun i => Q (ω i))]
    refine sum_le_sum fun j _ => ?_
    by_cases hex : ∃ i, j ∈ Q (ω i)
    · obtain ⟨i0, h1, h2⟩ := exists_first (fun i => j ∈ Q (ω i)) hex
      rw [serialG_eq_single _ _ _ ω i0 h1 h2, one_mul]
      have hjU : j ∈ univ.biUnion fun i => Q (ω i) := mem_biUnion.2 ⟨i0, mem_univ _, h1⟩
      rw [ite_eq_left hjU]
      exact locDiv_mono hP hμ hac
        (filter_subset_filter _ (subset_biUnion_of_mem (fun i => Q (ω i)) (mem_univ i0)))
        (hnot j _)
    · push Not at hex
      rw [serialG_eq_zero _ _ _ ω hex]
      split_ifs
      · exact locDiv_nonneg hP hμ hac (hnot j _)
      · exact le_rfl
  -- averaging over the copies
  have hB : ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
      ∑ j, serialG (fun _ => (1 : ℝ)) (fun s => j ∈ Q s) (hf j) ω =
      ∑ j, (∑ i ∈ range m, 1 * (1 - ∑ s, if j ∈ Q s then q s else 0) ^ i) *
        ∑ s, (if j ∈ Q s then q s else 0) * hf j s := by
    calc _ = ∑ j, ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
          serialG (fun _ => (1 : ℝ)) (fun s => j ∈ Q s) (hf j) ω := by
          simp only [mul_sum]
          rw [sum_comm]
      _ = _ := sum_congr rfl fun j _ =>
          serialG_moment hq1 (fun _ => (1 : ℝ)) (fun s => j ∈ Q s) (hf j)
  -- one batch, by the chain rule
  have hC : ∑ s, q s * (constReveal (A := A) (Q s)).div μ (prodLaw P) =
      ∑ j, ∑ s, (if j ∈ Q s then q s else 0) * hf j s := by
    simp only [constReveal_div, setDiv_chain hP hμ hac, sum_eq_sum_ite (Q _), mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [hf]
  -- the geometric factor
  have hD : ∀ j, (1 - (1 - a) ^ m) / a * ∑ s, (if j ∈ Q s then q s else 0) * hf j s ≤
      (∑ i ∈ range m, 1 * (1 - ∑ s, if j ∈ Q s then q s else 0) ^ i) *
        ∑ s, (if j ∈ Q s then q s else 0) * hf j s := by
    intro j
    have hG : 0 ≤ ∑ s, (if j ∈ Q s then q s else 0) * hf j s := by
      refine sum_nonneg fun s _ => ?_
      split_ifs
      · exact mul_nonneg (hq s) (locDiv_nonneg hP hμ hac (hnot j _))
      · simp
    by_cases hst : Stochastic P j
    · refine mul_le_mul_of_nonneg_right ?_ hG
      have hπ0 : 0 ≤ ∑ s, if j ∈ Q s then q s else 0 :=
        sum_nonneg fun s _ => by split_ifs <;> simp [hq s]
      have hπ := hload j hst
      rw [geom_first ha0]
      exact sum_le_sum fun i _ => by
        rw [one_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith) i
    · have h0 : ∑ s, (if j ∈ Q s then q s else 0) * hf j s = 0 :=
        sum_eq_zero fun s _ => by simp [hf, locDiv_eq_zero hP hμ hac hst]
      rw [h0, mul_zero, mul_zero]
  calc (1 - (1 - a) ^ m) / a * ∑ s, q s * (constReveal (A := A) (Q s)).div μ (prodLaw P)
      = ∑ j, (1 - (1 - a) ^ m) / a * ∑ s, (if j ∈ Q s then q s else 0) * hf j s := by
        rw [hC, mul_sum]
    _ ≤ _ := sum_le_sum fun j _ => hD j
    _ = _ := hB.symm
    _ ≤ _ := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hA ω) (prod_nonneg fun i _ => hq _)

/-- `iidUncovered` as an expectation over `m` independent seeds. -/
theorem iidUncovered_eq {σ ι : Type*} [Fintype σ] [DecidableEq ι] (q : σ → ℝ)
    (Q : σ → Finset ι) (f : Finset ι → ℝ) (m : ℕ) (U : Finset ι) :
    iidUncovered q Q f m U =
      ∑ ω : Fin m → σ, (∏ i, q (ω i)) * f (U \ univ.biUnion fun i => Q (ω i)) := by
  induction m generalizing U with
  | zero => simp [iidUncovered]
  | succ m ih =>
    rw [iidUncovered]
    symm
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => σ) _
      (fun ω : Fin (m + 1) → σ => (∏ i, q (ω i)) * f (U \ univ.biUnion fun i => Q (ω i)))
      (fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have e : U \ univ.biUnion (fun i => Q (Fin.cons (α := fun _ => σ) s ω i)) =
        (U \ Q s) \ univ.biUnion (fun i => Q (ω i)) := by
      ext j
      simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ, not_or, not_exists]
      tauto
    rw [e]
    ring

/-! ## One crossing on the slice for the first stage -/

theorem log_Zratio_le_first {W K : ℕ} {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hK : ∑ j, p j = K) (hKW : K ≤ W) (hV : 0 < ∑ j, p j * (1 - p j)) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1) (S : Finset (Fin W)) (x : Fin W → Bool) :
    Real.log (Zratio p K S x) ≤ Real.log (4.4 / Real.sqrt h) +
      if ∑ j ∈ univ \ S, p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h
        then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0 := by
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have hR1 : (1 : ℝ) ≤ (W : ℝ) - K + 1 := by linarith
  have hL : 0 ≤ Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 :=
    add_nonneg (Real.log_nonneg (by norm_num)) (div_nonneg (Real.log_nonneg hR1) (by norm_num))
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh0
  have hsq1 : Real.sqrt h ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt hh1
    rwa [Real.sqrt_one] at h1
  have h44 : 0 ≤ Real.log (4.4 / Real.sqrt h) :=
    Real.log_nonneg (by rw [le_div_iff₀ hsq]; linarith)
  rcases (Zratio_nonneg (K := K) hp S x).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    split_ifs <;> linarith
  · split_ifs with hc
    · have hg := Zratio_le_global hp hK hKW S x
      have hs : 0 < Real.sqrt ((W : ℝ) - K + 1) := Real.sqrt_pos.2 (by linarith)
      have h1 := Real.log_le_log h0 hg
      rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by linarith)] at h1
      linarith
    · push Not at hc
      rw [← sum_div, lt_div_iff₀ hV] at hc
      have hres : h * ∑ j, p j * (1 - p j) ≤ ∑ j ∈ Sᶜ, p j * (1 - p j) := by
        rw [compl_eq_univ_sdiff]
        linarith
      have h1 := Real.log_le_log h0 (Zratio_le_resid hp hK hKW hV hh0 hh1 S x hres)
      linarith

/-- One crossing on the slice for `m` independent copies of a nonadaptive first batch. -/
theorem nonadaptive_slice_crossing {W K : ℕ} {σ : Type*} [Fintype σ]
    {q : σ → ℝ} (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (Q : σ → Finset (Fin W))
    (b : σ → (Fin W → Bool) → Prop) [∀ s x, Decidable (b s x)]
    (hb : ∀ s x y, (∀ i ∈ Q s, y i = x i) → (b s y ↔ b s x))
    {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j))
    (E : Finset (Fin W → Bool)) (hEs : ∀ x ∈ E, wt x = K ∧ 0 < bernLaw p x)
    (hE : 0 < ∑ x ∈ E, sliceLaw p K x)
    {a h : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hload : ∀ j, 0 < p j → p j < 1 → (∑ s, if j ∈ Q s then q s else 0) ≤ a)
    (hcap : ∀ s, 0 < q s → ∑ j ∈ Q s, p j * (1 - p j) ≤ h * ∑ j, p j * (1 - p j))
    (m : ℕ) (hm : 1 ≤ m) :
    binaryKL (eventAcceptance (sliceLaw p K) (fun x => ∑ s, if b s x then q s else 0) E)
        (testMean (bernLaw p) fun x => ∑ s, if b s x then q s else 0) ≤
      Cfirst a m * (Real.log (1 / ∑ x ∈ E, sliceLaw p K x) +
        Bfirst a h (Real.log ((W : ℝ) - K + 1)) m) := by
  have hpos := pbin_univ_pos hKW hp hK
  have hS := isLaw_sliceLaw (K := K) hp hpos
  have hμ := isLaw_condLaw hS.1 hE
  have hP : ∀ j, IsLaw (bern (p j)) := fun j => isLaw_bern (hp j).1 (hp j).2
  have hν : IsLaw (bernLaw p) := isLaw_bernLaw p hp
  have hac : AbsCont (condLaw (sliceLaw p K) E) (bernLaw p) := fun x hx =>
    (hEs x (mem_of_condLaw_pos hx)).2
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have hL : 0 ≤ Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 :=
    add_nonneg (Real.log_nonneg (by norm_num))
      (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
  -- data processing to the test bit
  have h2 := Reveal.binaryKL_le_div_mix hq hq1 (fun s => constReveal (A := Bool) (Q s)) b hb
    hμ hν hac
  rw [sum_seed_swap q (condLaw (sliceLaw p K) E) b, sum_seed_swap q (bernLaw p) b,
    sum_condLaw_mul] at h2
  refine h2.trans ?_
  -- independent copies
  have hm1 : 0 < 1 - (1 - a) ^ m :=
    sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) (by omega))
  have hU : (1 - (1 - a) ^ m) / a *
      ∑ s, q s * (constReveal (A := Bool) (Q s)).div (condLaw (sliceLaw p K) E) (bernLaw p) ≤
      ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
        (constReveal (A := Bool) (univ.biUnion fun i => Q (ω i))).div
          (condLaw (sliceLaw p K) E) (bernLaw p) :=
    nonadaptive_union hq hq1 Q hP hμ hac ha0 ha1.le
      (fun j hj => hload j (stochastic_live hj) (by simpa [bern] using hj true)) m
  have hCf : 0 ≤ Cfirst a m := div_nonneg ha0.le hm1.le
  have hL1 : ∑ s, q s * (constReveal (A := Bool) (Q s)).div (condLaw (sliceLaw p K) E)
        (bernLaw p) ≤
      Cfirst a m * ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
        (constReveal (A := Bool) (univ.biUnion fun i => Q (ω i))).div
          (condLaw (sliceLaw p K) E) (bernLaw p) := by
    unfold Cfirst
    rw [div_mul_eq_mul_div, le_div_iff₀ hm1]
    have e : (∑ s, q s * (constReveal (A := Bool) (Q s)).div (condLaw (sliceLaw p K) E)
        (bernLaw p)) * (1 - (1 - a) ^ m) = a * ((1 - (1 - a) ^ m) / a *
          ∑ s, q s * (constReveal (A := Bool) (Q s)).div (condLaw (sliceLaw p K) E)
            (bernLaw p)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hU ha0.le
  refine hL1.trans (mul_le_mul_of_nonneg_left ?_ hCf)
  -- the price of conditioning for each copy profile
  have h3 : ∀ ω : Fin m → σ,
      (constReveal (A := Bool) (univ.biUnion fun i => Q (ω i))).div
          (condLaw (sliceLaw p K) E) (bernLaw p) ≤
        Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log (4.4 / Real.sqrt h) +
          (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
              p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h
            then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) := by
    intro ω
    have hx3 : (constReveal (A := Bool) (univ.biUnion fun i => Q (ω i))).div
          (condLaw (sliceLaw p K) E) (bernLaw p) ≤
        Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + ∑ x, condLaw (sliceLaw p K) E x *
          Real.log (Zratio p K (univ.biUnion fun i => Q (ω i)) x) :=
      price_of_conditioning hp hK hKW (constReveal (univ.biUnion fun i => Q (ω i))) E hEs hE
    have hle : ∑ x, condLaw (sliceLaw p K) E x *
          Real.log (Zratio p K (univ.biUnion fun i => Q (ω i)) x) ≤
        ∑ x, condLaw (sliceLaw p K) E x * (Real.log (4.4 / Real.sqrt h) +
          (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
              p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h
            then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (log_Zratio_le_first hp hK hKW hV hh0 hh1 _ x) (hμ.1 x)
    rw [← sum_mul, hμ.2, one_mul] at hle
    linarith
  -- the exposed-variance tail
  have hw0 : ∀ j, 0 ≤ p j * (1 - p j) / ∑ j, p j * (1 - p j) := fun j =>
    div_nonneg (mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)) hV.le
  have htail : ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
      (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
          p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h then (1 : ℝ) else 0) ≤
      2 * h * Real.exp (m * a) := by
    have ht := uncovered_weight_tail (p := q) (Q := Q)
      (w := fun j => p j * (1 - p j) / ∑ j, p j * (1 - p j)) hq hq1 hw0
      (by rw [← sum_div, div_self hV.ne']) ha0.le hh0.le
      (fun s hs => by
        rw [← sum_div, div_le_iff₀ hV]
        exact hcap s hs)
      (fun j hj => by
        have hv : 0 < p j * (1 - p j) := by
          have := mul_pos hj hV
          rwa [div_mul_cancel₀ _ hV.ne'] at this
        refine hload j (lt_of_le_of_ne (hp j).1 fun h0 => ?_)
          (lt_of_le_of_ne (hp j).2 fun h1 => ?_)
        · rw [← h0] at hv
          simp at hv
        · rw [h1] at hv
          simp at hv) m
    rw [iidUncovered_eq] at ht
    exact ht
  have hw1 : ∑ ω : Fin m → σ, ∏ i, q (ω i) = 1 := serialWeight_sum hq1
  have hpt : ∀ ω : Fin m → σ, (∏ i, q (ω i)) *
      (Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log (4.4 / Real.sqrt h) +
        (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
            p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h
          then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0)) =
      (∏ i, q (ω i)) * Real.log (1 / ∑ x ∈ E, sliceLaw p K x) +
        (∏ i, q (ω i)) * Real.log (4.4 / Real.sqrt h) +
        (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2) * ((∏ i, q (ω i)) *
          (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
              p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h then (1 : ℝ) else 0)) := by
    intro ω
    split_ifs <;> ring
  calc _ ≤ ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
        (Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log (4.4 / Real.sqrt h) +
          (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
              p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h
            then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (prod_nonneg fun i _ => hq _)
    _ = Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log (4.4 / Real.sqrt h) +
        (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2) *
          ∑ ω : Fin m → σ, (∏ i, q (ω i)) *
            (if ∑ j ∈ univ \ univ.biUnion (fun i => Q (ω i)),
                p j * (1 - p j) / ∑ j, p j * (1 - p j) ≤ h then (1 : ℝ) else 0) := by
        rw [sum_congr rfl fun ω _ => hpt ω, sum_add_distrib, sum_add_distrib, ← sum_mul,
          ← sum_mul, ← mul_sum, hw1]
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left htail hL
        unfold Bfirst
        linarith

end AdaptiveSearch
