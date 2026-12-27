module

public import AffineMem.Defs

/-! # Finite minimax and the attainment of `L`

* `finite_minimax`: von Neumann's minimax theorem for a finite real matrix, proved by
  compactness and the geometric Hahn–Banach theorem (the paper's argument).
* `exists_Phi_min`, `exists_PhiN_min`: the minima defining `L` and `min_{𝓜_N} Φ` are attained.
* `exists_cut_weights`: the dual weights on cut sets,
  `max_λ min_V E_λ[t(k-d(V)) + g_J(V) - w(J)] ≥ L`. -/

@[expose] public section

-- `stdSimplex` (as a set of functions) is deprecated in favour of a bundled type; the set
-- version is what the definitions here use.
set_option linter.deprecated false

namespace AffineMemory

open Finset Module

/-! ## Finite minimax -/

/-- Finite minimax (von Neumann): a real matrix game has a value `v`, a row law `μ` holding
every column average to at most `v`, and a column law `lam` holding every row average to at
least `v`. -/
theorem finite_minimax {V J : Type*} [Fintype V] [Fintype J] [Nonempty V] [Nonempty J]
    (M : V → J → ℝ) :
    ∃ (μ : V → ℝ) (lam : J → ℝ) (v : ℝ), (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧ (∀ j, 0 ≤ lam j) ∧
      ∑ j, lam j = 1 ∧ (∀ j, ∑ x, μ x * M x j ≤ v) ∧ (∀ x, v ≤ ∑ j, lam j * M x j) := by
  classical
  let φ : (V → ℝ) → ℝ := fun μ =>
    (univ : Finset J).sup' univ_nonempty fun j => ∑ x, μ x * M x j
  have hφc : ContinuousOn φ (stdSimplex ℝ V) :=
    ContinuousOn.finset_sup'_apply _ fun j _ => by fun_prop
  have hne : (stdSimplex ℝ V).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary V)⟩
  obtain ⟨μ, hμ, hmin⟩ := (isCompact_stdSimplex ℝ V).exists_isMinOn hne hφc
  set v := φ μ with hv
  let A : Set (J → ℝ) := {y | ∀ j, y j < v}
  let B : Set (J → ℝ) := (fun ν : V → ℝ => fun j => ∑ x, ν x * M x j) '' stdSimplex ℝ V
  have hA : Convex ℝ A := by
    intro y1 h1 y2 h2 a b ha hb hab j
    have e : v = a * v + b * v := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h2 j
    · have := mul_lt_mul_of_pos_left (h1 j) ha'
      have := mul_le_mul_of_nonneg_left (h2 j).le hb
      linarith
  have hAo : IsOpen A := by
    have : A = ⋂ j, {y : J → ℝ | y j < v} := by ext y; simp [A]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have hB : Convex ℝ B := by
    rintro _ ⟨ν1, h1, rfl⟩ _ ⟨ν2, h2, rfl⟩ a b ha hb hab
    refine ⟨a • ν1 + b • ν2, convex_stdSimplex ℝ V h1 h2 ha hb hab, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
      mul_assoc]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ hyA ⟨ν, hν, rfl⟩
    have h1 : φ ν < v := by
      simp only [φ, Finset.sup'_lt_iff]
      exact fun j _ => hyA j
    have h2 : v ≤ φ ν := hmin hν
    linarith
  obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open hA hAo hB hdisj
  let c : J → ℝ := fun j => f fun j' => if j = j' then 1 else 0
  have hf : ∀ y : J → ℝ, f y = ∑ j, c j * y j := by
    intro y
    have := LinearMap.pi_apply_eq_sum_univ (f : (J → ℝ) →ₗ[ℝ] ℝ) y
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact sum_congr rfl fun j _ => mul_comm _ _
  set S := ∑ j, c j with hS
  have hconst : ∀ r : ℝ, f (fun _ => r) = r * S := by
    intro r; rw [hf, hS, mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
  have hconstA : ∀ r : ℝ, r < v → (fun _ => r : J → ℝ) ∈ A := fun r hr j => hr
  have hμB : (fun j => ∑ x, μ x * M x j) ∈ B := ⟨μ, hμ, rfl⟩
  -- coefficients are nonnegative
  have hc : ∀ j, 0 ≤ c j := by
    intro j0
    by_contra hneg
    rw [not_le] at hneg
    set K := f (fun _ => v - 1) with hK
    let T : ℝ := |u - K| / (-c j0)
    have hT : 0 ≤ T := div_nonneg (abs_nonneg _) (by linarith)
    have hne0 : c j0 ≠ 0 := hneg.ne
    have hTc : T * c j0 = -|u - K| := by
      simp only [T]
      field_simp
    let e : J → ℝ := fun j' => if j0 = j' then 1 else 0
    have ha : ((fun _ => v - 1 : J → ℝ) - T • e) ∈ A := by
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      split_ifs <;> linarith
    have := hfA _ ha
    rw [map_sub, map_smul, smul_eq_mul] at this
    have he : f e = c j0 := rfl
    rw [he, hTc, ← hK] at this
    linarith [le_abs_self (u - K)]
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => hc j
  have hSpos : 0 < S := by
    rcases hS0.eq_or_lt with h | h
    · exfalso
      have hz : ∀ j, c j = 0 := fun j =>
        (sum_eq_zero_iff_of_nonneg fun j _ => hc j).1 h.symm j (mem_univ j)
      have hf0 : ∀ y, f y = 0 := fun y => by rw [hf]; simp [hz]
      have h1 := hfA _ (hconstA (v - 1) (by linarith))
      have h2 := hfB _ hμB
      rw [hf0] at h1 h2
      linarith
    · exact h
  have hvS : v * S ≤ u := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h1 := hfA _ (hconstA (v - ε / S) (by have := div_pos hε hSpos; linarith))
    rw [hconst] at h1
    have : (v - ε / S) * S = v * S - ε := by field_simp
    linarith
  refine ⟨μ, fun j => c j / S, v, hμ.1, hμ.2, fun j => div_nonneg (hc j) hS0, ?_, ?_, ?_⟩
  · rw [← sum_div, div_self hSpos.ne']
  · intro j
    exact Finset.le_sup' (fun j => ∑ x, μ x * M x j) (mem_univ j)
  · intro x
    have hxB : (fun j => M x j) ∈ B := by
      refine ⟨Pi.single x 1, single_mem_stdSimplex ℝ x, ?_⟩
      ext j
      simp [Pi.single_apply]
    have h1 := hfB _ hxB
    rw [hf] at h1
    have : ∑ j, c j / S * M x j = (∑ j, c j * M x j) / S := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [this, le_div_iff₀ hSpos]
    linarith

/-! ## Attainment of the minima -/

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- `Φ(μ) ≤ r` iff every cut set's term is at most `r`. -/
theorem Phi_le_iff (t : ℝ) (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) (r : ℝ) :
    Phi t C w μ ≤ r ↔ ∀ J ∈ cutSets s,
      t * ((finrank (ZMod 2) C : ℝ) - ∑ V, μ V * (finrank (ZMod 2) V : ℝ)) +
        ((∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ)) ≤ r := by
  unfold Phi
  rw [← le_sub_iff_add_le']
  refine (Finset.sup'_le_iff _ _).trans ?_
  constructor <;> intro h J hJ <;> linarith [h J hJ]

/-- Each cut set's term is at most `Φ(μ)`. -/
theorem le_Phi (t : ℝ) (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) {J : Finset ℕ}
    (hJ : J ∈ cutSets s) :
    t * ((finrank (ZMod 2) C : ℝ) - ∑ V, μ V * (finrank (ZMod 2) V : ℝ)) +
        ((∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ)) ≤ Phi t C w μ :=
  (Phi_le_iff C w t μ _).1 le_rfl J hJ

/-- For a law, the term of a cut set is the average score. -/
theorem sum_score_eq (t : ℝ) {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (hμ : ∑ V, μ V = 1)
    (J : Finset ℕ) :
    ∑ V, μ V * (t * ((finrank (ZMod 2) C : ℝ) - (finrank (ZMod 2) V : ℝ)) + (gapJ J V : ℝ) -
        (wsum w J : ℝ)) =
      t * ((finrank (ZMod 2) C : ℝ) - ∑ V, μ V * (finrank (ZMod 2) V : ℝ)) +
        ((∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ)) := by
  have : ∀ V, μ V * (t * ((finrank (ZMod 2) C : ℝ) - (finrank (ZMod 2) V : ℝ)) + (gapJ J V : ℝ) -
        (wsum w J : ℝ)) = (t * (finrank (ZMod 2) C : ℝ) - (wsum w J : ℝ)) * μ V -
          t * (μ V * (finrank (ZMod 2) V : ℝ)) + μ V * (gapJ J V : ℝ) := fun V => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ]
  ring

theorem continuous_Phi (t : ℝ) : Continuous (Phi t C w) := by
  rw [← continuousOn_univ]
  unfold Phi
  exact ContinuousOn.add (by fun_prop)
    (ContinuousOn.finset_sup'_apply _ fun J _ => by fun_prop)

theorem isLawOn_iff (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    IsLawOn C μ ↔ μ ∈ stdSimplex ℝ (Submodule (ZMod 2) (Blocks κ)) ∧ ∀ V, ¬ V ≤ C → μ V = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun V hV => by_contra fun h => hV (h3 V h)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun V hV => by_contra fun h => hV (h3 V h)⟩

theorem isCompact_lawSet : IsCompact {μ | IsLawOn C μ} := by
  have : {μ | IsLawOn C μ} = stdSimplex ℝ (Submodule (ZMod 2) (Blocks κ)) ∩
      ⋂ V, ⋂ (_ : ¬ V ≤ C), {μ | μ V = 0} := by
    ext μ; simp [isLawOn_iff]
  rw [this]
  refine (isCompact_stdSimplex ℝ _).inter_right ?_
  exact isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply V) continuous_const

open Classical in
/-- The point mass at `C` is a law on the subspaces of `C`. -/
theorem isLawOn_single : IsLawOn C (Pi.single C 1) := by
  refine ⟨fun V => ?_, by simp, fun V hV => ?_⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · rw [Pi.single_apply] at hV
    split_ifs at hV with h
    · exact h.le
    · exact absurd rfl hV

/-- `Φ` attains its minimum on every nonempty closed set of laws. -/
theorem exists_min_of_closed (t : ℝ) (S : Set (Submodule (ZMod 2) (Blocks κ) → ℝ))
    (hS : IsClosed S) (hsub : S ⊆ {μ | IsLawOn C μ}) (hne : S.Nonempty) :
    ∃ μ ∈ S, Phi t C w μ = sInf (Phi t C w '' S) ∧
      ∀ ν ∈ S, sInf (Phi t C w '' S) ≤ Phi t C w ν := by
  have hc : IsCompact S := (isCompact_lawSet C).of_isClosed_subset hS hsub
  obtain ⟨μ, hμ, hmin⟩ := hc.exists_isMinOn hne (continuous_Phi C w t).continuousOn
  have hl : IsLeast (Phi t C w '' S) (Phi t C w μ) :=
    ⟨Set.mem_image_of_mem _ hμ, by rintro _ ⟨ν, hν, rfl⟩; exact hmin hν⟩
  refine ⟨μ, hμ, hl.csInf_eq.symm, fun ν hν => ?_⟩
  rw [hl.csInf_eq]; exact hmin hν

/-- L is attained. -/
theorem exists_Phi_min (t : ℝ) : ∃ μ, IsLawOn C μ ∧ Phi t C w μ = limitL t C w ∧
    ∀ ν, IsLawOn C ν → limitL t C w ≤ Phi t C w ν := by
  classical
  obtain ⟨μ, hμ, h1, h2⟩ := exists_min_of_closed C w t {μ | IsLawOn C μ}
    (isCompact_lawSet C).isClosed subset_rfl ⟨_, isLawOn_single C⟩
  exact ⟨μ, hμ, h1, h2⟩

theorem isClosed_lawSetN (N : ℕ) : IsClosed {μ | IsLawOnN N C μ} := by
  have : {μ | IsLawOnN N C μ} = {μ | IsLawOn C μ} ∩
      ⋂ V, (fun μ : Submodule (ZMod 2) (Blocks κ) → ℝ => (N : ℝ) * μ V) ⁻¹'
        Set.range ((↑) : ℤ → ℝ) := by
    ext μ
    simp only [IsLawOnN, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_range]
    exact and_congr Iff.rfl (forall_congr' fun V => ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩,
      fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩)
  rw [this]
  refine (isCompact_lawSet C).isClosed.inter (isClosed_iInter fun V => ?_)
  exact Real.isClosed_range_intCast.preimage (by fun_prop)

open Classical in
theorem isLawOnN_single (N : ℕ) : IsLawOnN N C (Pi.single C 1) := by
  refine ⟨isLawOn_single C, fun V => ?_⟩
  rw [Pi.single_apply]
  split_ifs
  · exact ⟨N, by simp⟩
  · exact ⟨0, by simp⟩

/-- min over 𝓜_N is attained (N ≥ 1). -/
theorem exists_PhiN_min (t : ℝ) {N : ℕ} (_hN : 1 ≤ N) :
    ∃ μ, IsLawOnN N C μ ∧ Phi t C w μ = limitLN N t C w ∧
      ∀ ν, IsLawOnN N C ν → limitLN N t C w ≤ Phi t C w ν := by
  classical
  obtain ⟨μ, hμ, h1, h2⟩ := exists_min_of_closed C w t {μ | IsLawOnN N C μ}
    (isClosed_lawSetN C N) (fun μ hμ => hμ.1) ⟨_, isLawOnN_single C N⟩
  exact ⟨μ, hμ, h1, h2⟩

theorem limitL_le_limitLN (t : ℝ) {N : ℕ} (hN : 1 ≤ N) : limitL t C w ≤ limitLN N t C w := by
  obtain ⟨μ, hμ, h1, -⟩ := exists_PhiN_min C w t hN
  obtain ⟨-, -, -, h2⟩ := exists_Phi_min C w t
  rw [← h1]; exact h2 μ hμ.1

/-! ## The dual weights -/

open Classical in
/-- The subspaces of `C`, as a finset. -/
noncomputable def rowsC : Finset (Submodule (ZMod 2) (Blocks κ)) := univ.filter (· ≤ C)

theorem mem_rowsC {V : Submodule (ZMod 2) (Blocks κ)} : V ∈ rowsC C ↔ V ≤ C := by
  simp [rowsC]

/-- Extending a weight on a finset by zero does not change weighted sums. -/
theorem sum_extend_zero {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (g : S → ℝ)
    (F : α → ℝ) :
    ∑ a, (if h : a ∈ S then g ⟨a, h⟩ else 0) * F a = ∑ x : S, g x * F x := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (by intro a _ ha; simp [ha]),
    ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- the dual weights on cut sets: max_λ min_V E_λ[t(k-d(V)) + g_J(V) - w(J)] ≥ L -/
theorem exists_cut_weights (t : ℝ) : ∃ lam : Finset ℕ → ℝ, (∀ J, 0 ≤ lam J) ∧
    ∑ J ∈ cutSets s, lam J = 1 ∧
    ∀ V : Submodule (ZMod 2) (Blocks κ), V ≤ C →
      limitL t C w ≤ ∑ J ∈ cutSets s, lam J *
        (t * ((Module.finrank (ZMod 2) C : ℝ) - Module.finrank (ZMod 2) V) + (gapJ J V : ℝ) -
          (wsum w J : ℝ)) := by
  classical
  have : Nonempty (rowsC C) := ⟨⟨C, (mem_rowsC C).2 le_rfl⟩⟩
  have : Nonempty (cutSets s) := ⟨⟨∅, empty_mem_cutSets s⟩⟩
  obtain ⟨μ, lam, v, hμ0, hμ1, hl0, hl1, hcol, hrow⟩ := finite_minimax
    (fun (x : rowsC C) (j : cutSets s) =>
      t * ((finrank (ZMod 2) C : ℝ) - (finrank (ZMod 2) x.1 : ℝ)) + (gapJ j.1 x.1 : ℝ) -
        (wsum w j.1 : ℝ))
  -- the row law, extended by zero
  let μ' : Submodule (ZMod 2) (Blocks κ) → ℝ := fun V => if h : V ∈ rowsC C then μ ⟨V, h⟩ else 0
  have hμ'sum : ∑ V, μ' V = 1 := by
    have := sum_extend_zero (rowsC C) μ (fun _ => 1)
    simp only [mul_one] at this
    rw [← hμ1, ← this]
  have hμ' : IsLawOn C μ' := by
    refine ⟨fun V => ?_, hμ'sum, fun V hV => ?_⟩
    · simp only [μ']; split_ifs
      · exact hμ0 _
      · exact le_rfl
    · by_contra h
      have hn : V ∉ rowsC C := fun h' => h ((mem_rowsC C).1 h')
      exact hV (by simp [μ', hn])
  have hLv : limitL t C w ≤ v := by
    obtain ⟨-, -, -, h2⟩ := exists_Phi_min C w t
    refine (h2 μ' hμ').trans ((Phi_le_iff C w t μ' v).2 fun J hJ => ?_)
    rw [← sum_score_eq C w t hμ'sum J]
    have := sum_extend_zero (rowsC C) μ (fun V =>
      t * ((finrank (ZMod 2) C : ℝ) - (finrank (ZMod 2) V : ℝ)) + (gapJ J V : ℝ) -
        (wsum w J : ℝ))
    rw [this]
    exact hcol ⟨J, hJ⟩
  refine ⟨fun J => if h : J ∈ cutSets s then lam ⟨J, h⟩ else 0, fun J => ?_, ?_, fun V hV => ?_⟩
  · dsimp only
    split_ifs
    · exact hl0 _
    · exact le_rfl
  · rw [← hl1, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by simp
  · refine hLv.trans ((hrow ⟨V, (mem_rowsC C).2 hV⟩).trans (le_of_eq ?_))
    rw [← Finset.sum_coe_sort (cutSets s)]
    exact Finset.sum_congr rfl fun x _ => by simp

end Source

end AffineMemory
