module

public import AffineMem.Minimax
public import AffineMem.Polytope

/-! # Exact lengths: a common denominator of optimal laws

The paper's paragraph "Exact lengths".  The pairs `(μ, z)` with `μ` a law on the subspaces of
`C`, `|z| ≤ K` and `z ≥ E_μ g_J(V) - w(J)` for every cut set `J` form a rational polytope
independent of `t` (`K` is an integer bound that never excludes the least feasible `z`).  The
objective `t (k - E_μ d) + z` is linear, so by `exists_common_denominator` it is minimized at
a point with coordinates in `(1/m0) ℤ`, for one `m0` and every real `t`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- The sign `±1` of a Boolean. -/
def sgn (β : Bool) : ℚ := if β then 1 else -1

/-- Index set of the constraints of the epigraph polytope. -/
abbrev PIdx (s : ℕ) (κ : Fin s → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] : Type :=
  Submodule (ZMod 2) (Blocks κ) ⊕ Submodule (ZMod 2) (Blocks κ) ⊕ Bool ⊕ Bool ⊕ ↥(cutSets s)

open Classical in
/-- Constraint matrix of the epigraph polytope; variables are `some V` (the mass of `V`) and
`none` (the epigraph variable `z`). -/
noncomputable def pA : PIdx s κ → Option (Submodule (ZMod 2) (Blocks κ)) → ℚ :=
  Sum.elim (fun V o => o.elim 0 fun V' => if V' = V then -1 else 0)
  (Sum.elim (fun V o => o.elim 0 fun V' => if V' = V ∧ ¬ V ≤ C then 1 else 0)
  (Sum.elim (fun β o => o.elim 0 fun _ => sgn β)
  (Sum.elim (fun β o => o.elim (sgn β) fun _ => 0)
    (fun J o => o.elim (-1) fun V => (gapJ J.1 V : ℚ)))))

/-- The bound on the epigraph variable. -/
noncomputable def pK : ℚ :=
  ∑ J ∈ cutSets s, ∑ V : Submodule (ZMod 2) (Blocks κ), |(gapJ J V : ℚ) - (wsum w J : ℚ)|

/-- Right-hand sides of the epigraph polytope. -/
noncomputable def pb : PIdx s κ → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim sgn
    (Sum.elim (fun _ => pK (κ := κ) w) (fun J => (wsum w J.1 : ℚ)))))

theorem mem_pPoly (x : Option (Submodule (ZMod 2) (Blocks κ)) → ℝ) :
    x ∈ ratPoly (pA C) (pb (κ := κ) w) ↔
      (∀ V, 0 ≤ x (some V)) ∧ (∀ V, ¬ V ≤ C → x (some V) ≤ 0) ∧
      (∑ V, x (some V) ≤ 1 ∧ 1 ≤ ∑ V, x (some V)) ∧
      (x none ≤ (pK (κ := κ) w : ℝ) ∧ -x none ≤ (pK (κ := κ) w : ℝ)) ∧
      ∀ J ∈ cutSets s, ∑ V, (gapJ J V : ℝ) * x (some V) - x none ≤ (wsum w J : ℝ) := by
  classical
  change (∀ i, ∑ o, (pA C i o : ℝ) * x o ≤ pb w i) ↔ _
  simp only [Sum.forall, pA, pb, Sum.elim_inl, Sum.elim_inr, Fintype.sum_option, Option.elim,
    Bool.forall_bool, sgn]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall_congr' fun V => ?_
    simp [apply_ite (Rat.cast : ℚ → ℝ), ite_mul, Finset.sum_ite_eq']
  · refine forall_congr' fun V => ?_
    by_cases h : V ≤ C <;> simp [h, apply_ite (Rat.cast : ℚ → ℝ), ite_mul, Finset.sum_ite_eq']
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    push_cast
    simp only [zero_mul, zero_add, neg_one_mul, one_mul, sum_neg_distrib]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    push_cast
    simp only [zero_mul, sum_const_zero, add_zero, neg_one_mul, one_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · constructor
    · intro h J hJ
      have := h ⟨J, hJ⟩
      push_cast at this
      linarith
    · intro h b
      have := h b.1 b.2
      push_cast
      linarith

/-- The maximum term of `Φ`. -/
noncomputable def maxTerm (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) : ℝ :=
  (cutSets s).sup' ⟨∅, empty_mem_cutSets s⟩
    fun J => (∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ)

theorem Phi_eq (t : ℝ) (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    Phi t C w μ = t * ((finrank (ZMod 2) C : ℝ) - ∑ V, μ V * (finrank (ZMod 2) V : ℝ)) +
      maxTerm w μ := rfl

theorem le_maxTerm (μ : Submodule (ZMod 2) (Blocks κ) → ℝ) {J : Finset ℕ} (hJ : J ∈ cutSets s) :
    (∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ) ≤ maxTerm w μ :=
  Finset.le_sup' (fun J => (∑ V, μ V * (gapJ J V : ℝ)) - (wsum w J : ℝ)) hJ

/-- The bound `K` never excludes the least feasible epigraph value. -/
theorem abs_maxTerm_le {ν : Submodule (ZMod 2) (Blocks κ) → ℝ} (hν : IsLawOn C ν) :
    |maxTerm w ν| ≤ (pK (κ := κ) w : ℝ) := by
  have hK : (pK (κ := κ) w : ℝ) = ∑ J ∈ cutSets s,
      ∑ V : Submodule (ZMod 2) (Blocks κ), |(gapJ J V : ℝ) - (wsum w J : ℝ)| := by
    simp only [pK]
    push_cast
    rfl
  have hle1 : ∀ V, ν V ≤ 1 := fun V =>
    hν.sum_one ▸ Finset.single_le_sum (fun V _ => hν.nonneg V) (mem_univ V)
  have hterm : ∀ J ∈ cutSets s,
      |(∑ V, ν V * (gapJ J V : ℝ)) - (wsum w J : ℝ)| ≤ (pK (κ := κ) w : ℝ) := by
    intro J hJ
    have e : (∑ V, ν V * (gapJ J V : ℝ)) - (wsum w J : ℝ) =
        ∑ V, ν V * ((gapJ J V : ℝ) - (wsum w J : ℝ)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν.sum_one, one_mul]
    rw [e]
    calc |∑ V, ν V * ((gapJ J V : ℝ) - (wsum w J : ℝ))|
        ≤ ∑ V, |ν V * ((gapJ J V : ℝ) - (wsum w J : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ V : Submodule (ZMod 2) (Blocks κ), |(gapJ J V : ℝ) - (wsum w J : ℝ)| := by
          refine sum_le_sum fun V _ => ?_
          rw [abs_mul, abs_of_nonneg (hν.nonneg V)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hle1 V)
      _ ≤ (pK (κ := κ) w : ℝ) := by
          rw [hK]
          exact Finset.single_le_sum
            (f := fun J => ∑ V : Submodule (ZMod 2) (Blocks κ), |(gapJ J V : ℝ) - (wsum w J : ℝ)|)
            (fun J _ => sum_nonneg fun V _ => abs_nonneg _) hJ
  rw [abs_le]
  constructor
  · have h1 := (abs_le.1 (hterm ∅ (empty_mem_cutSets s))).1
    exact h1.trans (le_maxTerm w ν (empty_mem_cutSets s))
  · exact Finset.sup'_le _ _ fun J hJ => (abs_le.1 (hterm J hJ)).2

/-- **Exact lengths.**  One denominator `m0`, independent of `t`, such that for every real `t`
some minimizer of `Φ` has all masses in `(1/m0) ℤ`. -/
theorem exists_period : ∃ m0 : ℕ, 0 < m0 ∧ ∀ t : ℝ,
    ∃ μ, IsLawOn C μ ∧ Phi t C w μ = limitL t C w ∧ ∀ V, ∃ z : ℤ, (m0 : ℝ) * μ V = z := by
  classical
  have hpt : ∀ ν, IsLawOn C ν →
      (fun o : Option (Submodule (ZMod 2) (Blocks κ)) => o.elim (maxTerm w ν) ν) ∈
        ratPoly (pA C) (pb (κ := κ) w) := by
    intro ν hν
    rw [mem_pPoly]
    have habs := abs_le.1 (abs_maxTerm_le C w hν)
    refine ⟨fun V => hν.nonneg V, fun V hV => le_of_eq (by_contra fun h => hV (hν.le V h)),
      ⟨hν.sum_one.le, hν.sum_one.ge⟩, ⟨habs.2, by
        show -maxTerm w ν ≤ _
        linarith [habs.1]⟩, fun J hJ => ?_⟩
    have h1 := le_maxTerm w ν hJ
    have e : ∑ V, (gapJ J V : ℝ) * ν V = ∑ V, ν V * (gapJ J V : ℝ) :=
      sum_congr rfl fun V _ => mul_comm _ _
    simp only [Option.elim]
    rw [e]
    linarith
  have hne : (ratPoly (pA C) (pb (κ := κ) w)).Nonempty := ⟨_, hpt _ (isLawOn_single C)⟩
  have hbdd : ∀ x ∈ ratPoly (pA C) (pb (κ := κ) w), ∀ o, |x o| ≤ 1 + |(pK (κ := κ) w : ℝ)| := by
    intro x hx o
    rw [mem_pPoly] at hx
    obtain ⟨h0, -, ⟨h1, -⟩, ⟨h2, h3⟩, -⟩ := hx
    cases o with
    | none =>
      have : |x none| ≤ (pK (κ := κ) w : ℝ) := abs_le.2 ⟨by linarith, h2⟩
      linarith [le_abs_self (pK (κ := κ) w : ℝ)]
    | some V =>
      have : x (some V) ≤ 1 := (Finset.single_le_sum (fun V _ => h0 V) (mem_univ V)).trans h1
      rw [abs_of_nonneg (h0 V)]
      linarith [abs_nonneg (pK (κ := κ) w : ℝ)]
  obtain ⟨m0, hm0, H⟩ := exists_common_denominator (pA C) (pb (κ := κ) w) hbdd hne
  refine ⟨m0, hm0, fun t => ?_⟩
  obtain ⟨x, hx, hmin, hint⟩ := H (fun o => o.elim 1 fun V => -t * (finrank (ZMod 2) V : ℝ))
  have hobj : ∀ y : Option (Submodule (ZMod 2) (Blocks κ)) → ℝ,
      ∑ o, (o.elim 1 fun V => -t * (finrank (ZMod 2) V : ℝ)) * y o =
        y none - t * ∑ V, y (some V) * (finrank (ZMod 2) V : ℝ) := by
    intro y
    rw [Fintype.sum_option, mul_sum]
    simp only [Option.elim]
    rw [one_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun V _ => by ring
  obtain ⟨μ, hμdef⟩ : ∃ μ : Submodule (ZMod 2) (Blocks κ) → ℝ, ∀ V, μ V = x (some V) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h0, hC, ⟨h1, h1'⟩, -, hJ⟩ := (mem_pPoly C w x).1 hx
  simp only [← hμdef] at h0 hC h1 h1' hJ
  have hμ : IsLawOn C μ := ⟨h0, le_antisymm h1 h1',
    fun V hV => by_contra fun h => hV (le_antisymm (hC V h) (h0 V))⟩
  have key : ∀ ν, IsLawOn C ν → Phi t C w μ ≤ Phi t C w ν := by
    intro ν hν
    have h := hmin _ (hpt ν hν)
    rw [hobj, hobj] at h
    simp only [Option.elim, ← hμdef] at h
    rw [Phi_eq C w t ν]
    refine (Phi_le_iff C w t μ _).2 fun J hJ' => ?_
    have h5 := hJ J hJ'
    have e : ∑ V, (gapJ J V : ℝ) * μ V = ∑ V, μ V * (gapJ J V : ℝ) :=
      sum_congr rfl fun V _ => mul_comm _ _
    rw [e] at h5
    linarith
  obtain ⟨μ0, hμ0, e0, hle⟩ := exists_Phi_min C w t
  exact ⟨μ, hμ, le_antisymm (e0 ▸ key μ0 hμ0) (hle μ hμ),
    fun V => by rw [hμdef]; exact hint (some V)⟩

/-- For every multiple `N ≥ 1` of the period, the minimum over `𝓜_N` equals `L`, for every
real `t` simultaneously. -/
theorem limitLN_eq_limitL_of_period : ∃ m0 : ℕ, 0 < m0 ∧ ∀ t : ℝ, ∀ N : ℕ, 1 ≤ N → m0 ∣ N →
    limitLN N t C w = limitL t C w := by
  obtain ⟨m0, hm0, H⟩ := exists_period C w
  refine ⟨m0, hm0, fun t N hN hdiv => le_antisymm ?_ (limitL_le_limitLN C w t hN)⟩
  obtain ⟨μ, hμ, hΦ, hint⟩ := H t
  obtain ⟨e, rfl⟩ := hdiv
  obtain ⟨-, -, -, h2⟩ := exists_PhiN_min C w t hN
  rw [← hΦ]
  refine h2 μ ⟨hμ, fun V => ?_⟩
  obtain ⟨z, hz⟩ := hint V
  exact ⟨e * z, by push_cast; rw [← hz]; ring⟩

end Source

end AffineMemory
