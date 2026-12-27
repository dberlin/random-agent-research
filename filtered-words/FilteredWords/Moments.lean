module

public import FilteredWords.MomentsProb

@[expose] public section

/-! # Note §5, first paragraph: relative counting from the moment bound (1)

We work abstractly with a nonnegative list estimator satisfying display (1) of the note:
`Ex X_x = w x` and `Ex (X_x * Zhat) ≤ C * w x * Z` for each accepted `x`, where
`Zhat = ∑_{x accepted} X_x` and `Z = ∑_{x accepted} w x`. We derive the second moment bound,
Chebyshev's inequality in relative form, the choice of `K`, and the median trick (FPRAS). -/

namespace FilteredWords

open Finset

/-- Abstract nonnegative list estimator satisfying display (1) of the note: for each accepted word
`x ∈ acc`, `X x` is the returned accepted mass of `x`, with `Ex (X x) = w x` and
`Ex (X x * Zhat) ≤ C * w x * Z` where `Zhat = ∑_{y ∈ acc} X y`, `Z = ∑_{y ∈ acc} w y`. -/
structure MomentEstimator (Ω : Type*) [Fintype Ω] (α : Type*) where
  /-- accepted (distinct) words -/
  acc : Finset α
  /-- returned accepted mass of each word -/
  X : α → Ω → ℝ
  /-- ordinary weight of each word -/
  w : α → ℝ
  /-- the moment constant, `(1 + 1/K)^s` in the note -/
  C : ℝ
  X_nonneg : ∀ x ∈ acc, ∀ ω, 0 ≤ X x ω
  w_nonneg : ∀ x ∈ acc, 0 ≤ w x
  mean : ∀ x ∈ acc, Ex (X x) = w x
  mix : ∀ x ∈ acc, Ex (fun ω => X x ω * ∑ y ∈ acc, X y ω) ≤ C * w x * ∑ y ∈ acc, w y

namespace MomentEstimator

variable {Ω α : Type*} [Fintype Ω] (E : MomentEstimator Ω α)

/-- The estimate `Zhat = ∑_{x accepted} X_x`. -/
def Zhat (ω : Ω) : ℝ := ∑ x ∈ E.acc, E.X x ω

/-- The target `Z = ∑_{x accepted} w x`. -/
def Z : ℝ := ∑ x ∈ E.acc, E.w x

lemma Zhat_nonneg (ω : Ω) : 0 ≤ E.Zhat ω :=
  sum_nonneg fun x hx => E.X_nonneg x hx ω

lemma Z_nonneg : 0 ≤ E.Z := sum_nonneg fun x hx => E.w_nonneg x hx

lemma X_le_Zhat {x : α} (hx : x ∈ E.acc) (ω : Ω) : E.X x ω ≤ E.Zhat ω :=
  single_le_sum (f := fun y => E.X y ω) (fun y hy => E.X_nonneg y hy ω) hx

lemma w_le_Z {x : α} (hx : x ∈ E.acc) : E.w x ≤ E.Z :=
  single_le_sum (f := E.w) (fun y hy => E.w_nonneg y hy) hx

lemma mix' {x : α} (hx : x ∈ E.acc) : Ex (fun ω => E.X x ω * E.Zhat ω) ≤ E.C * E.w x * E.Z :=
  E.mix x hx

lemma Ex_Zhat : Ex E.Zhat = E.Z := by
  unfold Zhat Z
  rw [Ex_sum]
  exact sum_congr rfl fun x hx => E.mean x hx

/-- **Item 1.** Summing (1): `Ex Zhat^2 ≤ C Z^2`. -/
theorem second_moment : Ex (fun ω => E.Zhat ω ^ 2) ≤ E.C * E.Z ^ 2 := by
  have h : ∀ ω, E.Zhat ω ^ 2 = ∑ x ∈ E.acc, E.X x ω * E.Zhat ω := fun ω => by
    rw [sq, ← sum_mul]; rfl
  rw [Ex_congr h, Ex_sum]
  calc ∑ x ∈ E.acc, Ex (fun ω => E.X x ω * E.Zhat ω) ≤ ∑ x ∈ E.acc, E.C * E.w x * E.Z :=
        sum_le_sum fun x hx => E.mix' hx
    _ = E.C * E.Z ^ 2 := by rw [← sum_mul, ← mul_sum]; unfold Z; ring

/-- At positive `Z` the moment constant is at least one. -/
lemma one_le_C [Nonempty Ω] (hZ : 0 < E.Z) : 1 ≤ E.C := by
  have h1 := Ex_sq_le E.Zhat
  rw [E.Ex_Zhat] at h1
  have h2 := E.second_moment
  have hZ2 : 0 < E.Z ^ 2 := by positivity
  nlinarith

end MomentEstimator

/-! ## Item 2: Chebyshev in relative form -/

lemma Ex_eq_zero_of_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (h : Ex f ≤ 0) (ω : Ω) : f ω = 0 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hs : ∑ ω, f ω ≤ 0 := by
    unfold Ex at h
    rwa [div_le_iff₀ hc, zero_mul] at h
  have hs0 : ∑ ω, f ω = 0 := le_antisymm hs (sum_nonneg fun ω _ => hf ω)
  exact (sum_eq_zero_iff_of_nonneg (fun ω _ => hf ω)).1 hs0 ω (mem_univ ω)

/-- Variance bound: `Ex (Zh - Z)^2 ≤ (C - 1) Z^2`. -/
lemma variance_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) :
    Ex (fun ω => (Zh ω - Z) ^ 2) ≤ (C - 1) * Z ^ 2 := by
  have h : ∀ ω, (Zh ω - Z) ^ 2 = (Zh ω ^ 2 - (2 * Z) * Zh ω) + Z ^ 2 := fun ω => by ring
  rw [Ex_congr h, Ex_add, Ex_sub, Ex_const_mul, Ex_const, hmean]
  nlinarith

/-- **Item 2.** Chebyshev, relative form (`Z > 0`). With the non-strict event the statement is false at
`Z = 0` (the event is then certain), see `chebyshev_rel_strict` for a version valid at every `Z ≥ 0`. -/
theorem chebyshev_rel {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C ε : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) (hε : 0 < ε) (hZ : 0 < Z) :
    Pr (fun ω => ε * Z ≤ |Zh ω - Z|) ≤ (C - 1) / ε ^ 2 := by
  have hpos : 0 < (ε * Z) ^ 2 := by positivity
  calc Pr (fun ω => ε * Z ≤ |Zh ω - Z|) ≤ Pr (fun ω => (ε * Z) ^ 2 ≤ (Zh ω - Z) ^ 2) := by
        refine Pr_mono fun ω h => ?_
        rw [← sq_abs (Zh ω - Z)]
        exact pow_le_pow_left₀ (by positivity) h 2
    _ ≤ Ex (fun ω => (Zh ω - Z) ^ 2) / (ε * Z) ^ 2 := markov _ (fun ω => sq_nonneg _) hpos
    _ ≤ (C - 1) * Z ^ 2 / (ε * Z) ^ 2 :=
        div_le_div_of_nonneg_right (variance_le Zh Z C hmean hsec) hpos.le
    _ = (C - 1) / ε ^ 2 := by
        have : Z ≠ 0 := hZ.ne'
        field_simp

/-- **Item 2 (strict event).** Valid at every `Z ≥ 0`, including `Z = 0`. -/
theorem chebyshev_rel_strict {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C ε : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) (hε : 0 < ε) (hZ : 0 ≤ Z)
    (hC : 1 ≤ C) :
    Pr (fun ω => ε * Z < |Zh ω - Z|) ≤ (C - 1) / ε ^ 2 := by
  rcases hZ.lt_or_eq with hZ | hZ
  · exact (Pr_mono fun ω h => le_of_lt h).trans (chebyshev_rel Zh Z C ε hmean hsec hε hZ)
  · subst hZ
    have h0 : ∀ ω, Zh ω = 0 := fun ω => by
      have := Ex_eq_zero_of_nonneg (f := fun ω => Zh ω ^ 2) (fun ω => sq_nonneg _)
        (by simpa using hsec) ω
      simpa using this
    calc Pr (fun ω => ε * 0 < |Zh ω - 0|) ≤ Pr (fun _ : Ω => False) :=
          Pr_mono fun ω h => by simp [h0 ω] at h
      _ = 0 := Pr_false
      _ ≤ (C - 1) / ε ^ 2 := div_nonneg (by linarith) (sq_nonneg _)

/-! ## Item 3: choice of `K` -/

lemma one_add_inv_pow_le_exp (s : ℕ) {K : ℝ} (hK : 0 < K) :
    (1 + 1 / K) ^ s ≤ Real.exp (s / K) := by
  rw [div_eq_mul_one_div (s : ℝ) K, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / K)]) s

/-- **Item 3.** `K ≥ 32 s / ε^2` gives `C - 1 ≤ ε^2/16` for `C = (1 + 1/K)^s`. -/
theorem K_choice (s : ℕ) {ε K : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hK : 0 < K)
    (hKs : 32 * s / ε ^ 2 ≤ K) : (1 + 1 / K) ^ s - 1 ≤ ε ^ 2 / 16 := by
  have hy : (s : ℝ) / K ≤ ε ^ 2 / 32 := by
    rw [div_le_iff₀ (by positivity)] at hKs
    rw [div_le_iff₀ hK]; nlinarith
  have hy0 : 0 ≤ (s : ℝ) / K := by positivity
  have hε' : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have habs : |(s : ℝ) / K| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have h2 := Real.abs_exp_sub_one_le habs
  rw [abs_of_nonneg hy0] at h2
  have h3 := (le_abs_self _).trans h2
  linarith [one_add_inv_pow_le_exp s hK]

/-- With `K ≥ s` the moment constant `(1 + 1/K)^s` is at most `3` (used in the pooled sampler). -/
theorem C_le_three (s : ℕ) {K : ℝ} (hK : 0 < K) (hKs : (s : ℝ) ≤ K) : (1 + 1 / K) ^ s ≤ 3 := by
  have h1 : (s : ℝ) / K ≤ 1 := by rw [div_le_iff₀ hK]; linarith
  calc (1 + 1 / K) ^ s ≤ Real.exp (s / K) := one_add_inv_pow_le_exp s hK
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h1
    _ ≤ 3 := Real.exp_one_lt_three.le

/-! ## Item 4: the median trick -/

/-- The set of indices `j` such that strictly more than `n/2` of the values are `≤ f j`. -/
noncomputable def medianCand {n : ℕ} (f : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun j => n / 2 < #(univ.filter fun i => f i ≤ f j)

/-- The (lower) median of `n` values: the least value `v` among them such that strictly more than
`n/2` of the values are `≤ v`. This is exactly the element of index `n/2` (counting from `0`) of the
sorted list of values. (For `n = 0` it is `0`.) -/
noncomputable def median {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  if h : (medianCand f).Nonempty then (medianCand f).inf' h f else 0

/-- **Item 4(a).** If strictly more than `n/2` of the values lie in `[lo, hi]`, so does the median. -/
theorem median_mem {n : ℕ} (f : Fin n → ℝ) (lo hi : ℝ)
    (h : n / 2 < #(univ.filter fun i => lo ≤ f i ∧ f i ≤ hi)) :
    lo ≤ median f ∧ median f ≤ hi := by
  set In := univ.filter fun i => lo ≤ f i ∧ f i ≤ hi with hIn
  have hne : In.Nonempty := card_pos.1 (by omega)
  obtain ⟨j0, hj0, hmax⟩ := exists_max_image In f hne
  have hj0c : j0 ∈ medianCand f := by
    simp only [medianCand, mem_filter, mem_univ, true_and]
    refine lt_of_lt_of_le h (card_le_card fun i hi => ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact hmax i hi
  have hcne : (medianCand f).Nonempty := ⟨j0, hj0c⟩
  have hmed : median f = (medianCand f).inf' hcne f := by
    simp only [median, hcne, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' hcne f
    rw [hmed, hjeq]
    by_contra hlt
    push Not at hlt
    have hjc : n / 2 < #(univ.filter fun i => f i ≤ f j) := by
      simpa [medianCand] using hj
    have hdisj : Disjoint (univ.filter fun i => f i ≤ f j) In := by
      rw [disjoint_left]
      intro i hi1 hi2
      simp only [hIn, mem_filter, mem_univ, true_and] at hi1 hi2
      linarith [hi2.1]
    have hcard := card_union_of_disjoint hdisj
    have hle : #((univ.filter fun i => f i ≤ f j) ∪ In) ≤ n := by
      simpa using card_le_univ ((univ.filter fun i => f i ≤ f j) ∪ In)
    omega
  · rw [hmed]
    exact (inf'_le f hj0c).trans (mem_filter.1 hj0).2.2

/-- **Item 4(b).** If one run fails with probability `≤ 1/16`, then among `n` independent runs at least
half fail with probability `≤ 2^(-n)`. -/
theorem many_failures {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F : Ω → Prop) [DecidablePred F]
    (hF : Pr F ≤ 1 / 16) (n : ℕ) :
    Pr (fun ω : Fin n → Ω => n ≤ 2 * #(univ.filter fun i => F (ω i))) ≤ (1 / 2) ^ n := by
  classical
  set 𝒯 := (univ : Finset (Fin n)).powerset.filter fun T => n ≤ 2 * #T with h𝒯
  set ind : Ω → ℝ := fun a => if F a then 1 else 0 with hind
  have hind0 : ∀ a, 0 ≤ ind a := fun a => by simp only [hind]; split_ifs <;> norm_num
  have hpt : ∀ ω : Fin n → Ω, (if n ≤ 2 * #(univ.filter fun i => F (ω i)) then (1 : ℝ) else 0)
      ≤ ∑ T ∈ 𝒯, ∏ i ∈ T, ind (ω i) := by
    intro ω
    split_ifs with hω
    · have hmem : (univ.filter fun i => F (ω i)) ∈ 𝒯 := by
        simp only [h𝒯, mem_filter, mem_powerset]; exact ⟨subset_univ _, hω⟩
      have hone : ∏ i ∈ univ.filter (fun i => F (ω i)), ind (ω i) = 1 := by
        refine prod_eq_one fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        simp [hind, hi]
      rw [← hone]
      exact single_le_sum (f := fun T => ∏ i ∈ T, ind (ω i))
        (fun T _ => prod_nonneg fun i _ => hind0 _) hmem
    · exact sum_nonneg fun T _ => prod_nonneg fun i _ => hind0 _
  have hEind : Ex ind = Pr F := (Pr_eq_Ex F).symm
  have hPr0 : 0 ≤ Pr F := Pr_nonneg F
  calc Pr (fun ω : Fin n → Ω => n ≤ 2 * #(univ.filter fun i => F (ω i)))
        ≤ Ex (fun ω : Fin n → Ω => ∑ T ∈ 𝒯, ∏ i ∈ T, ind (ω i)) := by
          rw [Pr_eq_Ex]; exact Ex_mono hpt
    _ = ∑ T ∈ 𝒯, Pr F ^ #T := by
          rw [Ex_sum]
          refine sum_congr rfl fun T _ => ?_
          rw [Ex_pi_prod_subset T (fun _ => ind), prod_const, hEind]
    _ ≤ ∑ _T ∈ 𝒯, (1 / 4 : ℝ) ^ n := by
          refine sum_le_sum fun T hT => ?_
          have hT' : n ≤ 2 * #T := (mem_filter.1 hT).2
          calc Pr F ^ #T ≤ (1 / 16) ^ #T := pow_le_pow_left₀ hPr0 hF _
            _ = (1 / 4) ^ (2 * #T) := by rw [pow_mul]; norm_num
            _ ≤ (1 / 4) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT'
    _ ≤ ∑ _T ∈ (univ : Finset (Fin n)).powerset, (1 / 4 : ℝ) ^ n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / 2) ^ n := by
          rw [sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_pow]; norm_num

/-- One run of the estimator fails (misses `[(1-ε)Z, (1+ε)Z]`) with probability at most `1/16` once
`C - 1 ≤ ε^2/16`. -/
theorem single_run_failure {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C ε : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) (hZ : 0 ≤ Z) (hε : 0 < ε)
    (hC : C - 1 ≤ ε ^ 2 / 16) :
    Pr (fun a => ¬ ((1 - ε) * Z ≤ Zh a ∧ Zh a ≤ (1 + ε) * Z)) ≤ 1 / 16 := by
  rcases hZ.lt_or_eq with hZ | hZ
  · calc Pr (fun a => ¬ ((1 - ε) * Z ≤ Zh a ∧ Zh a ≤ (1 + ε) * Z))
          ≤ Pr (fun a => ε * Z ≤ |Zh a - Z|) := by
            refine Pr_mono fun a h => ?_
            rw [not_and_or] at h
            rcases h with h | h
            · rw [abs_sub_comm]; push Not at h
              exact le_trans (by linarith) (le_abs_self _)
            · push Not at h
              exact le_trans (by linarith) (le_abs_self _)
      _ ≤ (C - 1) / ε ^ 2 := chebyshev_rel Zh Z C ε hmean hsec hε hZ
      _ ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  · subst hZ
    have h0 : ∀ ω, Zh ω = 0 := fun ω => by
      have := Ex_eq_zero_of_nonneg (f := fun ω => Zh ω ^ 2) (fun ω => sq_nonneg _)
        (by simpa using hsec) ω
      simpa using this
    calc Pr (fun a => ¬ ((1 - ε) * 0 ≤ Zh a ∧ Zh a ≤ (1 + ε) * 0)) ≤ Pr (fun _ : Ω => False) :=
          Pr_mono fun ω h => by simp [h0 ω] at h
      _ = 0 := Pr_false
      _ ≤ 1 / 16 := by norm_num

/-- **Item 4(c), FPRAS.** With `Ex Zhat = Z ≥ 0`, `Ex Zhat^2 ≤ C Z^2`, `C - 1 ≤ ε^2/16`, the median of
`n` independent runs misses `[(1-ε)Z, (1+ε)Z]` with probability at most `2^(-n)`. -/
theorem fpras {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C ε : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) (hZ : 0 ≤ Z) (hε : 0 < ε)
    (hC : C - 1 ≤ ε ^ 2 / 16) (n : ℕ) :
    Pr (fun ω : Fin n → Ω => ¬ ((1 - ε) * Z ≤ median (fun i => Zh (ω i)) ∧
      median (fun i => Zh (ω i)) ≤ (1 + ε) * Z)) ≤ (1 / 2) ^ n := by
  classical
  set F : Ω → Prop := fun a => ¬ ((1 - ε) * Z ≤ Zh a ∧ Zh a ≤ (1 + ε) * Z) with hFdef
  have hF : Pr F ≤ 1 / 16 := single_run_failure Zh Z C ε hmean hsec hZ hε hC
  refine le_trans (Pr_mono fun ω hω => ?_) (many_failures F hF n)
  by_contra hlt
  have hlt' := Nat.lt_of_not_le hlt
  apply hω
  apply median_mem
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => F (ω i))
  rw [card_univ, Fintype.card_fin] at hsum
  have hgood : #(univ.filter fun i => ¬ F (ω i)) =
      #(univ.filter fun i => (1 - ε) * Z ≤ Zh (ω i) ∧ Zh (ω i) ≤ (1 + ε) * Z) := by
    congr 1; ext i; simp [hFdef]
  omega

/-- `2^(-n) ≤ δ` as soon as `n ≥ log₂ (1/δ)`. -/
lemma half_pow_le_of_logb {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : Real.logb 2 (1 / δ) ≤ n) :
    (1 / 2 : ℝ) ^ n ≤ δ := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at hn
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ] at hn
  linarith

/-- **Item 4(c), failure probability `δ`.** The median of `n ≥ log₂(1/δ)` runs is within relative error
`ε` except with probability at most `δ`. -/
theorem fpras_delta {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Zh : Ω → ℝ) (Z C ε δ : ℝ)
    (hmean : Ex Zh = Z) (hsec : Ex (fun ω => Zh ω ^ 2) ≤ C * Z ^ 2) (hZ : 0 ≤ Z) (hε : 0 < ε)
    (hC : C - 1 ≤ ε ^ 2 / 16) (hδ : 0 < δ) (n : ℕ) (hn : Real.logb 2 (1 / δ) ≤ n) :
    Pr (fun ω : Fin n → Ω => ¬ ((1 - ε) * Z ≤ median (fun i => Zh (ω i)) ∧
      median (fun i => Zh (ω i)) ≤ (1 + ε) * Z)) ≤ δ :=
  (fpras Zh Z C ε hmean hsec hZ hε hC n).trans (half_pow_le_of_logb hδ hn)

/-- The FPRAS for a `MomentEstimator` with `C - 1 ≤ ε^2/16` (e.g. `C = (1+1/K)^s`, `K ≥ 32 s/ε^2`,
see `K_choice`). -/
theorem MomentEstimator.fpras_delta {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (E : MomentEstimator Ω α) {ε δ : ℝ} (hε : 0 < ε) (hC : E.C - 1 ≤ ε ^ 2 / 16) (hδ : 0 < δ)
    (n : ℕ) (hn : Real.logb 2 (1 / δ) ≤ n) :
    Pr (fun ω : Fin n → Ω => ¬ ((1 - ε) * E.Z ≤ median (fun i => E.Zhat (ω i)) ∧
      median (fun i => E.Zhat (ω i)) ≤ (1 + ε) * E.Z)) ≤ δ :=
  FilteredWords.fpras_delta E.Zhat E.Z E.C ε δ E.Ex_Zhat E.second_moment E.Z_nonneg hε hC hδ n hn

end FilteredWords
