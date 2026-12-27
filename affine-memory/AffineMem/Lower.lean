module

public import AffineMem.Lower2

/-! # The lower bound of Theorem 1

For every chain with budgets `w` and every order `α > 0` with `α ≥ 1 - 1/p`, where `p` is the
number of parts of a partition attaining the cut price `D`, the Rényi divergence of the source
from the chain law is at least `D`.  The statement is for an arbitrary source `C` (one copy);
the grouped source `powN N C` with budgets `wN N w` is an instance. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem rankB_univ (C : Submodule (ZMod 2) (Blocks κ)) :
    rankB univ C = finrank (ZMod 2) C := by
  have hinj : Function.Injective (projB κ univ) := by
    intro x y h
    funext i
    exact congrFun h ⟨i, mem_univ i⟩
  exact (Submodule.equivMapOfInjective (projB κ univ) hinj C).finrank_eq.symm

/-- The empty cut set has gap zero. -/
theorem gapJ_empty (C : Submodule (ZMod 2) (Blocks κ)) : gapJ ∅ C = 0 := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have : finrank (ZMod 2) C = 0 := finrank_zero_of_subsingleton
    simp [gapJ, parts_zero, this]
  · rw [gapJ, parts_empty hs, sum_singleton, rankB_univ, sub_self]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem le_priceD (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) {J : Finset ℕ}
    (hJ : J ∈ cutSets s) : gapJ J C - (wsum w J : ℤ) ≤ priceD C w :=
  Finset.le_sup' (fun J => gapJ J C - (wsum w J : ℤ)) hJ

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem exists_priceD_eq (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) :
    ∃ J ∈ cutSets s, gapJ J C - (wsum w J : ℤ) = priceD C w := by
  obtain ⟨J, hJ, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_cutSets s⟩
    (fun J => gapJ J C - (wsum w J : ℤ))
  exact ⟨J, hJ, h.symm⟩

/-- `D ≥ 0`. -/
theorem priceD_nonneg (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) : 0 ≤ priceD C w := by
  have h := le_priceD C w (empty_mem_cutSets s)
  rw [gapJ_empty] at h
  simpa [wsum] using h

/-- The core estimate: `D_1(R‖Q) ≥ g_J(C) - w(J) - (p-1) e` with `e = D_1(R‖F)`, for every law
`R` supported on `C` and on the support of the chain law `Q`. -/
theorem gap_sub_le_finiteKL (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)
    (c : Chain (Blk κ) w) {J : Finset ℕ} (hJ : J ∈ cutSets s) {R : Blocks κ → ℝ}
    (hR : IsLaw R) (hRF : AbsCont R (srcLaw C)) (hRQ : AbsCont R c.law) :
    ((gapJ J C : ℝ) - (wsum w J : ℝ)) -
        (((parts s J).card : ℝ) - 1) * finiteKL R (srcLaw C) ≤ finiteKL R c.law := by
  have h1 := cut_inequality c hR hRQ hJ
  have he := finiteKL_srcLaw C hR hRF
  have h2 : ∑ B ∈ parts s J, ((rankB B C : ℝ) - entropyBits (margB (Z := Blk κ) B R)) ≤
      ((parts s J).card : ℝ) * finiteKL R (srcLaw C) := by
    calc _ ≤ ∑ _B ∈ parts s J, finiteKL R (srcLaw C) :=
          sum_le_sum fun B _ => by
            rw [he]
            exact rankB_sub_entropy_le C hR hRF B
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib] at h2
  have hg : (gapJ J C : ℝ) = (∑ B ∈ parts s J, (rankB B C : ℝ)) - (finrank (ZMod 2) C : ℝ) := by
    unfold gapJ
    push_cast
    rfl
  have h3 : (((parts s J).card : ℝ) - 1) * finiteKL R (srcLaw C) =
      ((parts s J).card : ℝ) * finiteKL R (srcLaw C) - finiteKL R (srcLaw C) := by ring
  rw [h3, hg]
  linarith

/-- The lower bound at order one. -/
theorem klDiv1_ge_priceD (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)
    (c : Chain (Blk κ) w) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (hJmax : gapJ J C - (wsum w J : ℤ) = priceD C w) :
    ((priceD C w : ℝ) : EReal) ≤ klDiv1 (srcLaw C) c.law := by
  by_cases hac : AbsCont (srcLaw C) c.law
  · rw [klDiv1_of_absCont hac, EReal.coe_le_coe_iff]
    have h := gap_sub_le_finiteKL C w c hJ (srcLaw_isLaw C) (fun _ hx => hx) hac
    rw [finiteKL_self, mul_zero, sub_zero] at h
    rw [← hJmax]
    push_cast
    exact h
  · rw [klDiv1_of_not_absCont hac]
    exact le_top

/-- (e) **Lower bound of Theorem 1.**  If `J` attains the cut price `D` and its partition has
`p` parts, then `D_α(F‖Q) ≥ D` for every chain law `Q` and every order `α > 0` with
`α ≥ 1 - 1/p`, including `α = ∞`. -/
theorem renyiDiv_ge_priceD (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)
    (c : Chain (Blk κ) w) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (hJmax : gapJ J C - (wsum w J : ℤ) = priceD C w)
    {α : ENNReal} (h0 : 0 < α) (hα : α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal) :
    ((priceD C w : ℝ) : EReal) ≤ renyiDiv α (srcLaw C) c.law := by
  have hF := srcLaw_isLaw C
  have hQ := c.law_isLaw
  rcases le_or_gt 1 α with h1 | h1
  · exact (klDiv1_ge_priceD C w c hJ hJmax).trans (klDiv1_le_renyiDiv hF h1)
  · have ht : α ≠ ⊤ := (h1.trans ENNReal.one_lt_top).ne
    have ha0 : 0 < α.toReal := ENNReal.toReal_pos h0.ne' ht
    have ha1 : α.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).2 h1
      simpa using this
    have hp : (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal := hα.resolve_left ht
    by_cases hz : 0 < renyiAffinity α.toReal (srcLaw C) c.law
    · have ht' := renyiTilt_feasible ha0 ha1 hF.nonneg hQ.nonneg hz
      have hatt := renyiTilt_attains ha0 ha1 hF.nonneg hQ.nonneg hz
      set R := renyiTilt α.toReal (srcLaw C) c.law with hRdef
      have hR : IsLaw R := ⟨ht'.nonneg, ht'.sum_eq_one⟩
      have hRF : AbsCont R (srcLaw C) := fun x hx => (ht'.support x hx).1
      have hRQ : AbsCont R c.law := fun x hx => (ht'.support x hx).2
      have hcore := gap_sub_le_finiteKL C w c hJ hR hRF hRQ
      have he : 0 ≤ finiteKL R (srcLaw C) :=
        finiteKL_nonneg hR.nonneg hR.sum_one hF.nonneg hF.sum_one hRF
      have hval : Real.logb 2 (renyiAffinity α.toReal (srcLaw C) c.law) / (α.toReal - 1) =
          α.toReal / (1 - α.toReal) * finiteKL R (srcLaw C) + finiteKL R c.law := hatt.symm
      rw [renyiDiv_of_lt_one_of_pos h1 hz, hval, EReal.coe_le_coe_iff]
      have h1a : 0 < 1 - α.toReal := by linarith
      have hpt : ((parts s J).card : ℝ) - 1 ≤ α.toReal / (1 - α.toReal) := by
        rcases Nat.eq_zero_or_pos (parts s J).card with h | h
        · rw [h] at hp
          simp at hp
          linarith
        · have hc : (0 : ℝ) < ((parts s J).card : ℝ) := by exact_mod_cast h
          have h4 : 1 / ((parts s J).card : ℝ) ≥ 1 - α.toReal := by linarith
          have h5 : ((parts s J).card : ℝ) * (1 - α.toReal) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left h4 hc.le
            rwa [mul_one_div_cancel hc.ne'] at this
          rw [le_div_iff₀ h1a]
          linarith
      have hD : ((priceD C w : ℤ) : ℝ) = (gapJ J C : ℝ) - (wsum w J : ℝ) := by
        rw [← hJmax]
        push_cast
        rfl
      rw [hD]
      nlinarith [mul_nonneg (sub_nonneg.2 hpt) he]
    · rw [renyiDiv_of_lt_one_of_not_pos h1 hz]
      exact le_top

/-- The pointwise form: any `d` with `F ≤ 2^d Q` for a chain law `Q` is at least `D`. -/
theorem pointwise_price_ge (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)
    (c : Chain (Blk κ) w) {d : ℝ}
    (h : ∀ y, srcLaw C y ≤ (2 : ℝ) ^ d * c.law y) : (priceD C w : ℝ) ≤ d := by
  obtain ⟨J, hJ, hJmax⟩ := exists_priceD_eq C w
  have h1 := renyiDiv_ge_priceD C w c hJ hJmax (α := ⊤) (by simp) (Or.inl rfl)
  have h2 := (renyiDiv_top_le_iff (srcLaw_isLaw C) c.law_isLaw d).2 h
  exact EReal.coe_le_coe_iff.1 (h1.trans h2)

end Source

end AffineMemory

end
