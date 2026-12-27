module

public import AffineMem.Minimax
public import AffineMem.Lower1

/-! # Flag optimizers and rounding (Theorem 2, "Uncrossing and rounding")

* `exists_flag_min`, `exists_flag_minN`: both subspace minima have optimizers supported on a
  nested flag; `card_support_of_nested`: such a support has at most `k+1` spaces.
* `limitLN_le`: the last inequality of (3),
  `min_{𝓜_N} Φ ≤ L + (1+t)(s-1-t)_+/s · k/N`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- the support of μ is a nested flag -/
def IsNested (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) : Prop :=
  ∀ V W, μ V ≠ 0 → μ W ≠ 0 → V ≤ W ∨ W ≤ V

/-- a nested law on subspaces of C has at most k+1 spaces in its support -/
theorem card_support_of_nested {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (hμ : IsLawOn C μ)
    (hn : IsNested μ) :
    (Finset.univ.filter fun V => μ V ≠ 0).card ≤ Module.finrank (ZMod 2) C + 1 := by
  rw [← Finset.card_range (finrank (ZMod 2) C + 1)]
  refine Finset.card_le_card_of_injOn (fun V => finrank (ZMod 2) V) ?_ ?_
  · intro V hV
    have hV' : μ V ≠ 0 := by simpa using hV
    simpa using Nat.lt_succ_of_le (Submodule.finrank_mono (hμ.le V hV'))
  · intro V hV W hW h
    have hV' : μ V ≠ 0 := by simpa using hV
    have hW' : μ W ≠ 0 := by simpa using hW
    rcases hn V W hV' hW' with h' | h'
    · exact Submodule.eq_of_le_of_finrank_eq h' h
    · exact (Submodule.eq_of_le_of_finrank_eq h' h.symm).symm

/-! ## Uncrossing -/

open Classical in
/-- Move the mass `min (μ V) (μ W)` from each of `V`, `W` to `V ⊓ W` and `V ⊔ W`. -/
noncomputable def uncross (μ : Submodule (ZMod 2) (Blocks κ) → ℝ)
    (V W : Submodule (ZMod 2) (Blocks κ)) : Submodule (ZMod 2) (Blocks κ) → ℝ :=
  fun U => μ U + min (μ V) (μ W) *
    ((if U = V ⊓ W then 1 else 0) + (if U = V ⊔ W then 1 else 0) - (if U = V then 1 else 0) -
      (if U = W then 1 else 0))

theorem sum_uncross (μ : Submodule (ZMod 2) (Blocks κ) → ℝ)
    (V W : Submodule (ZMod 2) (Blocks κ)) (f : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    ∑ U, uncross μ V W U * f U =
      ∑ U, μ U * f U + min (μ V) (μ W) * (f (V ⊓ W) + f (V ⊔ W) - f V - f W) := by
  classical
  simp only [uncross, add_mul, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem uncross_nonneg {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (h0 : ∀ U, 0 ≤ μ U)
    {V W : Submodule (ZMod 2) (Blocks κ)} (hVW : V ≠ W) (U : Submodule (ZMod 2) (Blocks κ)) :
    0 ≤ uncross μ V W U := by
  classical
  have hε : 0 ≤ min (μ V) (μ W) := le_min (h0 V) (h0 W)
  have h1 := min_le_left (μ V) (μ W)
  have h2 := min_le_right (μ V) (μ W)
  have hU := h0 U
  have ha : (0 : ℝ) ≤ (if U = V ⊓ W then 1 else 0) := by split_ifs <;> norm_num
  have hb : (0 : ℝ) ≤ (if U = V ⊔ W then 1 else 0) := by split_ifs <;> norm_num
  have hma := mul_nonneg hε ha
  have hmb := mul_nonneg hε hb
  unfold uncross
  by_cases c : U = V
  · subst c
    simp only [↓reduceIte, hVW]
    nlinarith
  · by_cases d : U = W
    · subst d
      simp only [↓reduceIte, c]
      nlinarith
    · simp only [↓reduceIte, c, d]
      nlinarith

theorem uncross_isLawOn {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (hμ : IsLawOn C μ)
    {V W : Submodule (ZMod 2) (Blocks κ)} (hV : μ V ≠ 0) (hW : μ W ≠ 0) (hVW : V ≠ W) :
    IsLawOn C (uncross μ V W) := by
  classical
  refine ⟨uncross_nonneg hμ.nonneg hVW, ?_, fun U hU => ?_⟩
  · have h := sum_uncross μ V W (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hμ.sum_one]
    ring
  · by_contra hUC
    have hVC := hμ.le V hV
    have hWC := hμ.le W hW
    have e0 : μ U = 0 := by_contra fun h => hUC (hμ.le U h)
    have e1 : U ≠ V ⊓ W := fun h => hUC (by rw [h]; exact inf_le_left.trans hVC)
    have e2 : U ≠ V ⊔ W := fun h => hUC (by rw [h]; exact sup_le hVC hWC)
    have e3 : U ≠ V := fun h => hUC (by rw [h]; exact hVC)
    have e4 : U ≠ W := fun h => hUC (by rw [h]; exact hWC)
    exact hU (by simp [uncross, e0, e1, e2, e3, e4])

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem uncross_int {N : ℕ} {μ : Submodule (ZMod 2) (Blocks κ) → ℝ}
    (hz : ∀ U, ∃ z : ℤ, (N : ℝ) * μ U = z) (V W U : Submodule (ZMod 2) (Blocks κ)) :
    ∃ z : ℤ, (N : ℝ) * uncross μ V W U = z := by
  classical
  obtain ⟨zU, hU⟩ := hz U
  obtain ⟨zε, hε⟩ : ∃ z : ℤ, (N : ℝ) * min (μ V) (μ W) = z := by
    rcases min_choice (μ V) (μ W) with h | h <;> rw [h] <;> exact hz _
  refine ⟨zU + zε * ((if U = V ⊓ W then 1 else 0) + (if U = V ⊔ W then 1 else 0) -
    (if U = V then 1 else 0) - (if U = W then 1 else 0)), ?_⟩
  unfold uncross
  push_cast
  rw [mul_add, ← mul_assoc, hU, hε]

omit [∀ i, DecidableEq (κ i)] in
/-- Projected ranks are submodular: projection preserves sums and sends intersections into
intersections. -/
theorem rankB_inf_add_sup_le (B : Finset (Fin s)) (V W : Submodule (ZMod 2) (Blocks κ)) :
    rankB B (V ⊓ W) + rankB B (V ⊔ W) ≤ rankB B V + rankB B W := by
  unfold rankB
  have e := Submodule.finrank_sup_add_finrank_inf_eq (V.map (projB κ B)) (W.map (projB κ B))
  have h := Submodule.finrank_mono (show (V ⊓ W).map (projB κ B) ≤
    V.map (projB κ B) ⊓ W.map (projB κ B) from
      le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rw [Submodule.map_sup]
  omega

omit [∀ i, DecidableEq (κ i)] in
theorem gapJ_inf_add_sup_le (J : Finset ℕ) (V W : Submodule (ZMod 2) (Blocks κ)) :
    gapJ J (V ⊓ W) + gapJ J (V ⊔ W) ≤ gapJ J V + gapJ J W := by
  unfold gapJ
  have d := Submodule.finrank_sup_add_finrank_inf_eq V W
  have r : (∑ B ∈ parts s J, (rankB B (V ⊓ W) : ℤ)) + ∑ B ∈ parts s J, (rankB B (V ⊔ W) : ℤ) ≤
      (∑ B ∈ parts s J, (rankB B V : ℤ)) + ∑ B ∈ parts s J, (rankB B W : ℤ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun B _ => by exact_mod_cast rankB_inf_add_sup_le B V W
  omega

theorem Phi_uncross_le (t : ℝ) {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (h0 : ∀ U, 0 ≤ μ U)
    (V W : Submodule (ZMod 2) (Blocks κ)) :
    Phi t C w (uncross μ V W) ≤ Phi t C w μ := by
  rw [Phi_le_iff]
  intro J hJ
  refine le_trans ?_ (le_Phi C w t μ hJ)
  have e1 := sum_uncross μ V W (fun U => (finrank (ZMod 2) U : ℝ))
  have e2 := sum_uncross μ V W (fun U => (gapJ J U : ℝ))
  beta_reduce at e1 e2
  rw [e1, e2]
  have hε : 0 ≤ min (μ V) (μ W) := le_min (h0 V) (h0 W)
  have d : (finrank (ZMod 2) ↥(V ⊓ W) : ℝ) + finrank (ZMod 2) ↥(V ⊔ W) -
      finrank (ZMod 2) V - finrank (ZMod 2) W = 0 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h' : (finrank (ZMod 2) ↥(V ⊔ W) : ℝ) + finrank (ZMod 2) ↥(V ⊓ W) =
        finrank (ZMod 2) V + finrank (ZMod 2) W := by exact_mod_cast h
    linarith
  have g : (gapJ J (V ⊓ W) : ℝ) + gapJ J (V ⊔ W) - gapJ J V - gapJ J W ≤ 0 := by
    have h := gapJ_inf_add_sup_le J V W
    have h' : (gapJ J (V ⊓ W) : ℝ) + gapJ J (V ⊔ W) ≤ gapJ J V + gapJ J W := by
      exact_mod_cast h
    linarith
  rw [d, mul_zero, add_zero]
  have := mul_nonpos_of_nonneg_of_nonpos hε g
  linarith

theorem sq_uncross_lt {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (h0 : ∀ U, 0 ≤ μ U)
    {V W : Submodule (ZMod 2) (Blocks κ)} (hV : μ V ≠ 0) (hW : μ W ≠ 0)
    (h1 : ¬ V ≤ W) (h2 : ¬ W ≤ V) :
    ∑ U, μ U * (finrank (ZMod 2) U : ℝ) ^ 2 <
      ∑ U, uncross μ V W U * (finrank (ZMod 2) U : ℝ) ^ 2 := by
  have e := sum_uncross μ V W (fun U => (finrank (ZMod 2) U : ℝ) ^ 2)
  beta_reduce at e
  rw [e]
  have hε : 0 < min (μ V) (μ W) :=
    lt_min (lt_of_le_of_ne (h0 V) (Ne.symm hV)) (lt_of_le_of_ne (h0 W) (Ne.symm hW))
  have hd : (finrank (ZMod 2) ↥(V ⊔ W) : ℝ) =
      finrank (ZMod 2) V + finrank (ZMod 2) W - finrank (ZMod 2) ↥(V ⊓ W) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h' : (finrank (ZMod 2) ↥(V ⊔ W) : ℝ) + finrank (ZMod 2) ↥(V ⊓ W) =
        finrank (ZMod 2) V + finrank (ZMod 2) W := by exact_mod_cast h
    linarith
  have hVi : (finrank (ZMod 2) ↥(V ⊓ W) : ℝ) < finrank (ZMod 2) V := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun h => h1 (inf_eq_left.mp h))
  have hWi : (finrank (ZMod 2) ↥(V ⊓ W) : ℝ) < finrank (ZMod 2) W := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_right fun h => h2 (inf_eq_right.mp h))
  have key : min (μ V) (μ W) * ((finrank (ZMod 2) ↥(V ⊓ W) : ℝ) ^ 2 +
      (finrank (ZMod 2) ↥(V ⊔ W) : ℝ) ^ 2 - (finrank (ZMod 2) V : ℝ) ^ 2 -
      (finrank (ZMod 2) W : ℝ) ^ 2) =
      2 * (min (μ V) (μ W) * (((finrank (ZMod 2) V : ℝ) - finrank (ZMod 2) ↥(V ⊓ W)) *
        ((finrank (ZMod 2) W : ℝ) - finrank (ZMod 2) ↥(V ⊓ W)))) := by
    rw [hd]; ring
  rw [key]
  have := mul_pos hε (mul_pos (sub_pos.2 hVi) (sub_pos.2 hWi))
  linarith

/-- On a closed set of laws stable under uncrossing, `Φ` has a minimizer with nested support:
among the minimizers take one maximizing `E d(V)^2`. -/
theorem exists_nested_min (t : ℝ) (S : Set (Submodule (ZMod 2) (Blocks κ) → ℝ))
    (hS : IsClosed S) (hsub : S ⊆ {μ | IsLawOn C μ}) (hne : S.Nonempty)
    (hun : ∀ μ ∈ S, ∀ V W, μ V ≠ 0 → μ W ≠ 0 → V ≠ W → uncross μ V W ∈ S) :
    ∃ μ ∈ S, Phi t C w μ = sInf (Phi t C w '' S) ∧ IsNested μ := by
  obtain ⟨μ0, hμ0, hval, hmin⟩ := exists_min_of_closed C w t S hS hsub hne
  have hTc : IsCompact (S ∩ {μ | Phi t C w μ = sInf (Phi t C w '' S)}) :=
    ((isCompact_lawSet C).of_isClosed_subset hS hsub).inter_right
      (isClosed_eq (continuous_Phi C w t) continuous_const)
  have hq : Continuous (fun μ : Submodule (ZMod 2) (Blocks κ) → ℝ =>
      ∑ U, μ U * (finrank (ZMod 2) U : ℝ) ^ 2) := by fun_prop
  obtain ⟨μ, hμT, hmax⟩ := hTc.exists_isMaxOn ⟨μ0, hμ0, hval⟩ hq.continuousOn
  refine ⟨μ, hμT.1, hμT.2, fun V W hV hW => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have hVW : V ≠ W := fun h => hc.1 h.le
  have hν := hun μ hμT.1 V W hV hW hVW
  have h0 := (hsub hμT.1).nonneg
  have hΦμ : Phi t C w μ = sInf (Phi t C w '' S) := hμT.2
  have hΦ : Phi t C w (uncross μ V W) = sInf (Phi t C w '' S) :=
    le_antisymm ((Phi_uncross_le C w t h0 V W).trans hΦμ.le) (hmin _ hν)
  have hle : ∑ U, uncross μ V W U * (finrank (ZMod 2) U : ℝ) ^ 2 ≤
      ∑ U, μ U * (finrank (ZMod 2) U : ℝ) ^ 2 :=
    hmax (show uncross μ V W ∈ S ∩ {μ | Phi t C w μ = sInf (Phi t C w '' S)} from ⟨hν, hΦ⟩)
  exact absurd hle (not_le.2 (sq_uncross_lt h0 hV hW hc.1 hc.2))

/-- Both subspace minima admit optimizers supported on a nested flag (of at most k+1 spaces). -/
theorem exists_flag_min (t : ℝ) :
    ∃ μ, IsLawOn C μ ∧ Phi t C w μ = limitL t C w ∧ IsNested μ := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_nested_min C w t {μ | IsLawOn C μ}
    (isCompact_lawSet C).isClosed subset_rfl ⟨_, isLawOn_single C⟩
    (fun μ hμ V W hV hW hVW => uncross_isLawOn C hμ hV hW hVW)
  exact ⟨μ, h1, h2, h3⟩

theorem exists_flag_minN (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ μ, IsLawOnN N C μ ∧ Phi t C w μ = limitLN N t C w ∧ IsNested μ := by
  have _ := hN
  obtain ⟨μ, h1, h2, h3⟩ := exists_nested_min C w t {μ | IsLawOnN N C μ}
    (isClosed_lawSetN C N) (fun μ hμ => hμ.1) ⟨_, isLawOnN_single C N⟩
    (fun μ hμ V W hV hW hVW =>
      ⟨uncross_isLawOn C hμ.1 hV hW hVW, fun U => uncross_int hμ.2 V W U⟩)
  exact ⟨μ, h1, h2, h3⟩

/-! ## Rounding -/

/-- Averages against an empirical law. -/
theorem emp_sum_mul {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (g : Fin N → α)
    (f : α → ℝ) : ∑ x, flagEmpirical g x * f x = (∑ i, f (g i)) / N := by
  unfold flagEmpirical
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp

open Classical in
/-- The empirical law of a list of `N` subspaces of `C` lies in `𝓜_N`. -/
theorem isLawOnN_emp {N : ℕ} (hN : 0 < N) (g : Fin N → Submodule (ZMod 2) (Blocks κ))
    (hg : ∀ i, g i ≤ C) : IsLawOnN N C (flagEmpirical g) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine ⟨⟨fun U => ?_, ?_, fun U hU => ?_⟩, fun U => ?_⟩
  · unfold flagEmpirical
    rw [sum_boole]
    positivity
  · have h := emp_sum_mul g (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp [hn]
  · by_contra hUC
    apply hU
    unfold flagEmpirical
    rw [Finset.sum_eq_zero, zero_div]
    intro i _
    have hne : g i ≠ U := fun h => hUC (h ▸ hg i)
    simp [hne]
  · exact ⟨((#{i | g i = U} : ℕ) : ℤ), by
      rw [flagEmpirical, sum_boole, mul_div_cancel₀ _ hn]; simp⟩

/-- `Φ` for a law `q` on an index set `ι` carrying subspaces `Vs`. -/
noncomputable def PhiOn {ι : Type} [Fintype ι] (t : ℝ) (C : Submodule (ZMod 2) (Blocks κ))
    (w : ℕ → ℕ) (Vs : ι → Submodule (ZMod 2) (Blocks κ)) (q : ι → ℝ) : ℝ :=
  t * ((finrank (ZMod 2) C : ℝ) - ∑ x, q x * (finrank (ZMod 2) (Vs x) : ℝ)) +
    (cutSets s).sup' ⟨∅, empty_mem_cutSets s⟩
      fun J => (∑ x, q x * (gapJ J (Vs x) : ℝ)) - (wsum w J : ℝ)

open Classical in
theorem Phi_emp {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) {N : ℕ}
    (Vs : ι → Submodule (ZMod 2) (Blocks κ)) (v : Fin N → ι) :
    Phi t C w (flagEmpirical (Vs ∘ v)) = PhiOn t C w Vs (flagEmpirical v) := by
  have e1 : ∑ U, flagEmpirical (Vs ∘ v) U * (finrank (ZMod 2) U : ℝ) =
      ∑ x, flagEmpirical v x * (finrank (ZMod 2) (Vs x) : ℝ) :=
    (emp_sum_mul (Vs ∘ v) _).trans (emp_sum_mul v (fun x => (finrank (ZMod 2) (Vs x) : ℝ))).symm
  have e2 : ∀ J, ∑ U, flagEmpirical (Vs ∘ v) U * (gapJ J U : ℝ) =
      ∑ x, flagEmpirical v x * (gapJ J (Vs x) : ℝ) := fun J =>
    (emp_sum_mul (Vs ∘ v) _).trans (emp_sum_mul v (fun x => (gapJ J (Vs x) : ℝ))).symm
  unfold Phi PhiOn
  rw [e1]
  simp only [e2]

theorem sum_support (μ f : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    ∑ x : {V // μ V ≠ 0}, μ x.1 * f x.1 = ∑ V, μ V * f V := by
  classical
  rw [← Finset.sum_subtype (univ.filter (fun V => μ V ≠ 0)) (by simp) (fun V => μ V * f V)]
  refine sum_subset (subset_univ _) ?_
  intro V _ hV
  have : μ V = 0 := by simpa using hV
  simp [this]

theorem PhiOn_support (t : ℝ) (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    PhiOn t C w (fun x : {V // μ V ≠ 0} => x.1) (fun x => μ x.1) = Phi t C w μ := by
  have e1 := sum_support μ (fun V => (finrank (ZMod 2) V : ℝ))
  have e2 : ∀ J, ∑ x : {V // μ V ≠ 0}, μ x.1 * (gapJ J x.1 : ℝ) =
      ∑ V, μ V * (gapJ J V : ℝ) := fun J => sum_support μ (fun V => (gapJ J V : ℝ))
  beta_reduce at e1
  unfold Phi PhiOn
  rw [e1]
  simp only [e2]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem sum_gapJ_eq {ι : Type} [Fintype ι] (Vs : ι → Submodule (ZMod 2) (Blocks κ))
    (q : ι → ℝ) (J : Finset ℕ) :
    (∑ B ∈ parts s J, ∑ x, q x * (rankB B (Vs x) : ℝ)) -
      ∑ x, q x * (finrank (ZMod 2) (Vs x) : ℝ) = ∑ x, q x * (gapJ J (Vs x) : ℝ) := by
  unfold gapJ
  push_cast
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The abstract price of `AffineRounding`, with ambient space `↥C`, is `Φ`. -/
theorem projectedFlagPrice_eq {ι : Type} [Fintype ι] [LinearOrder ι]
    [Nonempty (cutSets s)] (t : ℝ)
    (Vs : ι → Submodule (ZMod 2) (Blocks κ)) (hC : ∀ x, Vs x ≤ C) (q : ι → ℝ) :
    projectedFlagPrice (K := ZMod 2) (E := C) (fun j : cutSets s => parts s j.1)
      (fun j => (wsum w j.1 : ℝ)) t (fun x => (Vs x).comap C.subtype)
      (fun B : Finset (Fin s) => (projB κ B).comp C.subtype) q = PhiOn t C w Vs q := by
  have hd : ∀ x, finrank (ZMod 2) ((Vs x).comap C.subtype) = finrank (ZMod 2) (Vs x) := by
    intro x
    rw [← Submodule.finrank_map_subtype_eq C, Submodule.map_comap_subtype,
      inf_eq_right.2 (hC x)]
  have hr : ∀ (B : Finset (Fin s)) x,
      finrank (ZMod 2) (((Vs x).comap C.subtype).map ((projB κ B).comp C.subtype)) =
        rankB B (Vs x) := by
    intro B x
    rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.2 (hC x)]
    rfl
  unfold projectedFlagPrice flagPrice PhiOn flagMean
  simp only [hd, hr]
  have hf : ∀ j : cutSets s, (∑ B ∈ parts s j.1, ∑ x, q x * (rankB B (Vs x) : ℝ)) -
      ∑ x, q x * (finrank (ZMod 2) (Vs x) : ℝ) - (wsum w j.1 : ℝ) =
      (∑ x, q x * (gapJ j.1 (Vs x) : ℝ)) - (wsum w j.1 : ℝ) := fun j => by
    rw [sum_gapJ_eq Vs q j.1]
  simp only [hf]
  congr 1
  apply le_antisymm
  · apply sup'_le
    intro j _
    exact le_sup' (fun J => (∑ x, q x * (gapJ J (Vs x) : ℝ)) - (wsum w J : ℝ)) j.2
  · apply sup'_le
    intro J hJ
    exact le_sup' (fun j : cutSets s => (∑ x, q x * (gapJ j.1 (Vs x) : ℝ)) - (wsum w j.1 : ℝ))
      (mem_univ (⟨J, hJ⟩ : cutSets s))

open Classical in
/-- Rounding a flag law to `N` cells. -/
theorem flag_round {ι : Type} [Fintype ι] [LinearOrder ι] {t : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    {N : ℕ} (hN : 0 < N) (Vs : ι → Submodule (ZMod 2) (Blocks κ)) (hmono : Monotone Vs)
    (hC : ∀ x, Vs x ≤ C) (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    ∃ v : Fin N → ι, Phi t C w (flagEmpirical (Vs ∘ v)) ≤ PhiOn t C w Vs p +
      (1 + t) * max ((s : ℝ) - 1 - t) 0 * finrank (ZMod 2) C / ((s : ℝ) * N) := by
  have : Nonempty (cutSets s) := ⟨⟨∅, empty_mem_cutSets s⟩⟩
  obtain ⟨v, -, -, -, hv⟩ := projected_flag_rounding (K := ZMod 2) (E := C) hs hN ht
    (fun j : cutSets s => parts s j.1)
    (fun j => by
      have := Finset.card_image_le (s := (univ : Finset (Fin s))) (f := part j.1)
      simpa [parts] using this)
    (fun j => (wsum w j.1 : ℝ))
    (fun x => (Vs x).comap C.subtype) (fun x y h => Submodule.comap_mono (hmono h))
    (fun B : Finset (Fin s) => (projB κ B).comp C.subtype) p hp h1
  refine ⟨v, ?_⟩
  rw [projectedFlagPrice_eq C w t Vs hC, projectedFlagPrice_eq C w t Vs hC] at hv
  rw [Phi_emp]
  exact hv

/-- the last inequality of (3) -/
theorem limitLN_le {t : ℝ} (ht : 0 ≤ t) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    limitLN N t C w ≤ limitL t C w +
      (1 + t) * max ((s : ℝ) - 1 - t) 0 / s * ((Module.finrank (ZMod 2) C : ℝ) / N) := by
  classical
  obtain ⟨μ, hμ, hΦ, hn⟩ := exists_flag_min C w t
  let : LinearOrder {V : Submodule (ZMod 2) (Blocks κ) // μ V ≠ 0} :=
    { (inferInstance : PartialOrder {V : Submodule (ZMod 2) (Blocks κ) // μ V ≠ 0}) with
      le_total := fun a b => hn a.1 b.1 a.2 b.2
      toDecidableLE := Classical.decRel _ }
  obtain ⟨v, hv⟩ := flag_round C w ht hs hN
    (fun x : {V : Submodule (ZMod 2) (Blocks κ) // μ V ≠ 0} => x.1) (fun _ _ h => h)
    (fun x => hμ.le _ x.2) (fun x => μ x.1) (fun x => hμ.nonneg _)
    (by
      have h := sum_support μ (fun _ => 1)
      simp only [mul_one] at h
      rw [h, hμ.sum_one])
  rw [PhiOn_support, hΦ] at hv
  have hlaw := isLawOnN_emp C hN (fun i => (v i).1) (fun i => hμ.le _ (v i).2)
  obtain ⟨-, -, -, hmin⟩ := exists_PhiN_min C w t hN
  refine (hmin _ hlaw).trans (hv.trans (le_of_eq ?_))
  ring

end Source

end AffineMemory
