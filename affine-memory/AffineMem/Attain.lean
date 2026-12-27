module

public import AffineMem.Theorem1
public import AffineMem.Theorem2

/-! # The minima `A_N` are attained, and are subadditive

The chain laws with given budgets form a compact set (finitely many vectors of state counts, and
for each a compact set of kernels with the law depending polynomially on them).  Below order one the
affinity is continuous, so `A_N` is attained.  Products of chains on disjoint groups of copies
give `A_{N+M} ≤ A_N + A_M`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Compact

variable {s : ℕ} (Z : Fin s → Type) [∀ i, Fintype (Z i)] (w : ℕ → ℕ)

/-- The path sum as a function of the kernels, for fixed state counts. -/
noncomputable def kerLaw (m : Fin (s + 1) → ℕ)
    (K : ∀ i : Fin s, Fin (m i.castSucc) → Z i → Fin (m i.succ) → ℝ) (y : ∀ i, Z i) : ℝ :=
  ∑ τ : (∀ j : Fin (s + 1), Fin (m j)), ∏ i : Fin s, K i (τ i.castSucc) (y i) (τ i.succ)

/-- Stochastic kernels for fixed state counts. -/
def kerSet (m : Fin (s + 1) → ℕ) :
    Set (∀ i : Fin s, Fin (m i.castSucc) → Z i → Fin (m i.succ) → ℝ) :=
  {K | (∀ i u y t, 0 ≤ K i u y t) ∧ ∀ i u, ∑ y, ∑ t, K i u y t = 1}

theorem isCompact_kerSet (m : Fin (s + 1) → ℕ) : IsCompact (kerSet Z m) := by
  refine (isCompact_Icc (a := fun _ _ _ _ => (0 : ℝ)) (b := fun _ _ _ _ => 1)).of_isClosed_subset
    ?_ ?_
  · have : kerSet Z m = (⋂ i, ⋂ u, ⋂ y, ⋂ t, {K | 0 ≤ K i u y t}) ∩
        ⋂ i, ⋂ u, {K | ∑ y, ∑ t, K i u y t = 1} := by
      ext K; simp [kerSet]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun u => isClosed_iInter fun y =>
        isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun u =>
        isClosed_eq (by fun_prop) continuous_const
  · rintro K ⟨h0, h1⟩
    refine ⟨fun i u y t => h0 i u y t, fun i u y t => ?_⟩
    change K i u y t ≤ 1
    rw [← h1 i u]
    exact (Finset.single_le_sum (f := fun t => K i u y t) (fun t _ => h0 i u y t) (mem_univ t)).trans
      (Finset.single_le_sum (f := fun y => ∑ t, K i u y t)
        (fun y _ => Finset.sum_nonneg fun t _ => h0 i u y t) (mem_univ y))

omit [∀ i, Fintype (Z i)] in
theorem continuous_kerLaw (m : Fin (s + 1) → ℕ) : Continuous (kerLaw Z m) := by
  unfold kerLaw
  fun_prop

/-- The laws of chains with given budgets form a compact set. -/
theorem isCompact_chainLaws : IsCompact (chainLaws Z w) := by
  let ok : Set (Fin (s + 1) → ℕ) := {m | m 0 = 1 ∧ m (Fin.last s) = 1 ∧
    ∀ j : Fin (s + 1), 0 < (j : ℕ) → (j : ℕ) < s → m j ≤ 2 ^ w j}
  have hfin : ok.Finite := by
    refine (Set.finite_Iic (fun j : Fin (s + 1) => 2 ^ w j)).subset ?_
    rintro m ⟨h0, hl, h⟩ j
    by_cases h1 : j = 0
    · rw [h1, h0]; exact Nat.one_le_two_pow
    by_cases h2 : j = Fin.last s
    · rw [h2, hl]; exact Nat.one_le_two_pow
    refine h j (Nat.pos_of_ne_zero fun h => h1 (Fin.ext h)) ?_
    have := j.isLt
    have : (j : ℕ) ≠ s := fun h => h2 (Fin.ext h)
    omega
  have : chainLaws Z w = ⋃ m ∈ ok, kerLaw Z m '' kerSet Z m := by
    ext Q
    simp only [Set.mem_iUnion, chainLaws, Set.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.m, ⟨c.m_zero, c.m_last, c.m_le⟩, c.K, ⟨c.K_nonneg, c.K_sum⟩, rfl⟩
    · rintro ⟨m, ⟨h0, hl, h⟩, K, ⟨k0, k1⟩, rfl⟩
      exact ⟨⟨m, h0, hl, h, K, k0, k1⟩, rfl⟩
  rw [this]
  exact hfin.isCompact_biUnion fun m _ => (isCompact_kerSet Z m).image (continuous_kerLaw Z m)

variable {Z w}

/-- Below order one the least divergence over chains is attained. -/
theorem exists_min_renyi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (F : (∀ i, Z i) → ℝ)
    (hne : (chainLaws Z w).Nonempty) :
    ∃ Q ∈ chainLaws Z w, ∀ Q' ∈ chainLaws Z w,
      renyiDiv (ENNReal.ofReal a) F Q ≤ renyiDiv (ENNReal.ofReal a) F Q' := by
  have hc : Continuous fun Q : (∀ i, Z i) → ℝ => renyiAffinity a F Q := by
    unfold renyiAffinity
    refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
    exact (continuous_apply x).rpow_const fun _ => Or.inr (by linarith)
  obtain ⟨Q, hQ, hmax⟩ := (isCompact_chainLaws Z w).exists_isMaxOn hne hc.continuousOn
  refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
  have h : renyiAffinity a F Q' ≤ renyiAffinity a F Q := hmax hQ'
  have ht : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0.le
  by_cases hz : 0 < renyiAffinity a F Q'
  · rw [renyiDiv_of_lt_one_of_pos (Q := Q') (ofReal_lt_one_of ha1) (by rwa [ht]),
      renyiDiv_of_lt_one_of_pos (Q := Q) (ofReal_lt_one_of ha1)
        (by rw [ht]; exact hz.trans_le h), ht,
      EReal.coe_le_coe_iff]
    exact div_le_div_of_nonpos_of_le (by linarith)
      (Real.logb_le_logb_of_le (by norm_num) hz h)
  · rw [renyiDiv_of_lt_one_of_not_pos (Q := Q') (ofReal_lt_one_of ha1) (by rwa [ht])]
    exact le_top

end Compact

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- `A_N` is attained below order one. -/
theorem costA_attained {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    ∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w),
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q = costA (ENNReal.ofReal a) C w N := by
  obtain ⟨Q, hQ, h⟩ := exists_min_renyi ha0 ha1 (srcLaw (powN N C))
    ⟨_, enlargement_mem_chainLaws (powN N C) (wN N w)⟩
  refine ⟨Q, hQ, le_antisymm (le_sInf ?_) (sInf_le (Set.mem_image_of_mem _ hQ))⟩
  rintro _ ⟨Q', hQ', rfl⟩
  exact h Q' hQ'

/-- For every order the minima `A_N`, `A_N^aff` are attained and finite. -/
theorem minima_attained {α : ENNReal} (h0 : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w),
      renyiDiv α (srcLaw (powN N C)) Q = costA α C w N) ∧
    (∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w), IsUniformAffine Q ∧
      renyiDiv α (srcLaw (powN N C)) Q = costAaff α C w N) ∧
    costA α C w N ≠ ⊤ ∧ costAaff α C w N ≠ ⊤ := by
  obtain ⟨Q, hQ, hQaff, -, -, hdiv, -⟩ := theorem1_enlargement C w N
  have hfa : costAaff α C w N ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      ((sInf_le (Set.mem_image_of_mem _ (And.intro hQ hQaff))).trans (hdiv α h0).le)
  have hf : costA α C w N ≠ ⊤ := ne_top_of_le_ne_top hfa (costA_le_costAaff C w α N)
  by_cases h1 : α < 1
  · have hne : α ≠ ⊤ := ne_top_of_lt h1
    have ha0 : 0 < α.toReal := ENNReal.toReal_pos h0.ne' hne
    have ha1 : α.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).2 h1
      simpa using this
    have e : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal hne
    have g1 := costA_attained C w ha0 ha1 N
    have g2 := costAaff_attained C w ha0 ha1 hN
    rw [e] at g1 g2
    exact ⟨g1, g2, hf, hfa⟩
  · obtain ⟨J, hJ, hJm⟩ := exists_priceD_eq C w
    have hα : α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal := by
      by_cases ht : α = ⊤
      · exact Or.inl ht
      · right
        have : (1 : ℝ) ≤ α.toReal := by
          have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top ht).2 (not_lt.1 h1)
          simpa using this
        have : (0 : ℝ) ≤ 1 / ((parts s J).card : ℝ) := by positivity
        linarith
    obtain ⟨Q, q1, q2, q3, q4⟩ := theorem1_attained C w N hJ hJm h0 hα
    exact ⟨⟨Q, q1, q3⟩, ⟨Q, q1, q2, q4⟩, hf, hfa⟩

/-- Split a grouped block of `N + M` copies. -/
def splitBlk (N M : ℕ) (κ : Fin s → Type) (i : Fin s) :
    Blk (κN N κ) i × Blk (κN M κ) i ≃ Blk (κN (N + M) κ) i where
  toFun p := fun k => Fin.addCases (fun c => p.1 (c, k.2)) (fun c => p.2 (c, k.2)) k.1
  invFun y := (fun k => y (Fin.castAdd M k.1, k.2), fun k => y (Fin.natAdd N k.1, k.2))
  left_inv p := by
    ext k <;> simp
  right_inv y := by
    funext k
    obtain ⟨c, k⟩ := k
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;> simp

/-- Subadditivity: `A_{N+M} ≤ A_N + A_M`. -/
theorem costA_add_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N M : ℕ) {x y : ℝ}
    (hx : costA (ENNReal.ofReal a) C w N = (x : EReal))
    (hy : costA (ENNReal.ofReal a) C w M = (y : EReal)) :
    costA (ENNReal.ofReal a) C w (N + M) ≤ ((x + y : ℝ) : EReal) := by
  classical
  obtain ⟨Q₁, hQ₁, e₁⟩ := costA_attained C w ha0 ha1 N
  obtain ⟨Q₂, hQ₂, e₂⟩ := costA_attained C w ha0 ha1 M
  rw [hx] at e₁
  rw [hy] at e₂
  have ht : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0.le
  have hmem := chainLaws_equiv (splitBlk N M κ) (chainLaws_prod hQ₁ hQ₂)
  set Q : Blocks (κN (N + M) κ) → ℝ := fun y' => Q₁ (fun i => ((splitBlk N M κ i).symm (y' i)).1) *
    Q₂ (fun i => ((splitBlk N M κ i).symm (y' i)).2) with hQdef
  have hw : (fun j => wN N w j + wN M w j) = wN (N + M) w := by
    funext j; simp only [wN]; ring
  rw [hw] at hmem
  have hpos : ∀ {N : ℕ} {Q : Blocks (κN N κ) → ℝ} {z : ℝ},
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q = (z : EReal) →
      0 < renyiAffinity a (srcLaw (powN N C)) Q ∧
        Real.logb 2 (renyiAffinity a (srcLaw (powN N C)) Q) / (a - 1) = z := by
    intro N Q z h
    by_cases hz : 0 < renyiAffinity a (srcLaw (powN N C)) Q
    · refine ⟨hz, ?_⟩
      rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of ha1) (by rwa [ht]), ht] at h
      exact_mod_cast h
    · rw [renyiDiv_of_lt_one_of_not_pos (ofReal_lt_one_of ha1) (by rwa [ht])] at h
      exact absurd h.symm (EReal.coe_ne_top z)
  obtain ⟨p₁, l₁⟩ := hpos e₁
  obtain ⟨p₂, l₂⟩ := hpos e₂
  -- the big equivalence on words
  let E : Blocks (κN N κ) × Blocks (κN M κ) ≃ Blocks (κN (N + M) κ) :=
    { toFun := fun p i => splitBlk N M κ i (p.1 i, p.2 i)
      invFun := fun y => (fun i => ((splitBlk N M κ i).symm (y i)).1,
        fun i => ((splitBlk N M κ i).symm (y i)).2)
      left_inv := fun p => by simp
      right_inv := fun y => by funext i; simp }
  have hmemE : ∀ p, E p ∈ powN (N + M) C ↔ p.1 ∈ powN N C ∧ p.2 ∈ powN M C := by
    intro p
    simp only [powN, Submodule.mem_iInf, Submodule.mem_comap]
    constructor
    · intro h
      refine ⟨fun c => ?_, fun c => ?_⟩
      · have := h (Fin.castAdd M c)
        convert this using 1
        funext i k
        simp [E, copyMap, splitBlk]
      · have := h (Fin.natAdd N c)
        convert this using 1
        funext i k
        simp [E, copyMap, splitBlk]
    · rintro ⟨h1, h2⟩ c
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · convert h1 c using 1
        funext i k
        simp [E, copyMap, splitBlk]
      · convert h2 c using 1
        funext i k
        simp [E, copyMap, splitBlk]
  have hfr : ∀ N, finrank (ZMod 2) (powN N C) = N * finrank (ZMod 2) C := fun N => by
    rw [powN_eq_prodN, finrank_prodN]; simp
  have hsrc : ∀ p, srcLaw (powN (N + M) C) (E p) =
      srcLaw (powN N C) p.1 * srcLaw (powN M C) p.2 := by
    intro p
    by_cases h1 : p.1 ∈ powN N C <;> by_cases h2 : p.2 ∈ powN M C
    · rw [srcLaw_of_mem _ ((hmemE p).2 ⟨h1, h2⟩), srcLaw_of_mem _ h1, srcLaw_of_mem _ h2,
        ← mul_inv, ← pow_add, hfr, hfr, hfr, add_mul]
    all_goals
      have h3 : E p ∉ powN (N + M) C := fun h => by have := (hmemE p).1 h; tauto
      simp [srcLaw, unifOn, h1, h2, h3]
  have hQE : ∀ p, Q (E p) = Q₁ p.1 * Q₂ p.2 := fun p => by simp [hQdef, E]
  have hF0 : ∀ (N : ℕ) x, 0 ≤ srcLaw (powN N C) x := fun N x => (srcLaw_isLaw (powN N C)).nonneg x
  have hq1 : ∀ x, 0 ≤ Q₁ x := by obtain ⟨c, rfl⟩ := hQ₁; exact c.law_isLaw.nonneg
  have hq2 : ∀ x, 0 ≤ Q₂ x := by obtain ⟨c, rfl⟩ := hQ₂; exact c.law_isLaw.nonneg
  have haff : renyiAffinity a (srcLaw (powN (N + M) C)) Q =
      renyiAffinity a (srcLaw (powN N C)) Q₁ * renyiAffinity a (srcLaw (powN M C)) Q₂ := by
    unfold renyiAffinity
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [hsrc, hQE, Real.mul_rpow (hF0 _ _) (hF0 _ _), Real.mul_rpow (hq1 _) (hq2 _)]
    ring
  refine (sInf_le (Set.mem_image_of_mem _ hmem)).trans (le_of_eq ?_)
  change renyiDiv (ENNReal.ofReal a) (srcLaw (powN (N + M) C)) Q = _
  rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of ha1)
    (by rw [ht, haff]; exact mul_pos p₁ p₂), ht, haff, Real.logb_mul p₁.ne' p₂.ne', add_div, l₁, l₂]

end Source

end AffineMemory
