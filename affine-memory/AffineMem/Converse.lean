module

public import AffineMem.Lower2
public import AffineMem.Separate
public import AffineMem.Extremizer
public import AffineMem.Minimax

/-! # The unrestricted converse of Theorem 2: `L ≤ A_N / N`

For every order `0 < α < 1`, `t = α/(1-α)`, every number of copies `N` and every chain with
the pooled budgets, `D_α(F^N ‖ Q) ≥ N L`.

The proof follows the paper: the tilted law `R` of the variational formula (2), the cut
inequality (1) averaged over a law `λ` on cut sets, the entropy extremizer (4), the
separation of copies (5), and the dual weights of the finite minimax. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Converse

variable {s : ℕ}

/-- `c_B = P_λ(B ∈ 𝓑_J)`: the `λ`-probability that `B` is a whole part. -/
noncomputable def partWeight (s : ℕ) (lam : Finset ℕ → ℝ) (B : Finset (Fin s)) : ℝ :=
  ∑ J ∈ cutSets s, if B ∈ parts s J then lam J else 0

theorem partWeight_nonneg {lam : Finset ℕ → ℝ} (hl0 : ∀ J, 0 ≤ lam J) (B : Finset (Fin s)) :
    0 ≤ partWeight s lam B := by
  unfold partWeight
  refine sum_nonneg fun J _ => ?_
  split_ifs
  · exact hl0 J
  · exact le_rfl

/-- The bookkeeping identity `∑_J λ_J ∑_{B ∈ 𝓑_J} f(B) = ∑_B c_B f(B)`. -/
theorem sum_parts_weight (lam : Finset ℕ → ℝ) (f : Finset (Fin s) → ℝ) :
    ∑ J ∈ cutSets s, lam J * ∑ B ∈ parts s J, f B = ∑ B, partWeight s lam B * f B := by
  unfold partWeight
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun J _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Averaging a score `x + ∑_{B ∈ 𝓑_J} f(B) - g(J)` against a law on cut sets. -/
theorem sum_cut_average {lam : Finset ℕ → ℝ} (hl1 : ∑ J ∈ cutSets s, lam J = 1) (x : ℝ)
    (f : Finset (Fin s) → ℝ) (g : Finset ℕ → ℝ) :
    ∑ J ∈ cutSets s, lam J * (x + (∑ B ∈ parts s J, f B) - g J) =
      x + ∑ B, partWeight s lam B * f B - ∑ J ∈ cutSets s, lam J * g J := by
  rw [← sum_parts_weight]
  have h : ∀ J ∈ cutSets s, lam J * (x + (∑ B ∈ parts s J, f B) - g J) =
      lam J * x + lam J * (∑ B ∈ parts s J, f B) - lam J * g J := fun J _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hl1, one_mul]

variable {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

omit [∀ i, DecidableEq (κ i)] in
theorem finrank_powN (N : ℕ) :
    finrank (ZMod 2) (powN N C) = N * finrank (ZMod 2) C := by
  rw [powN_eq_prodN, finrank_prodN]
  simp

/-- The cut inequality (1) averaged over a law on cut sets, inserted in the right side of
the variational formula (2): for a chain law `Q` with the pooled budgets and every law `R`
dominated by `F^N` and by `Q`,
`t D(R‖F^N) + D(R‖Q) ≥ t (N k - H(R)) + ∑_J λ_J (∑_{B ∈ 𝓑_J} H(R_B) - H(R) - N w(J))`. -/
theorem variational_cut_average (N : ℕ) {Q : Blocks (κN N κ) → ℝ}
    (hQ : Q ∈ chainLaws (Blk (κN N κ)) (wN N w)) {R : Blocks (κN N κ) → ℝ} (hR : IsLaw R)
    (hRF : AbsCont R (srcLaw (powN N C))) (hRQ : AbsCont R Q) {lam : Finset ℕ → ℝ}
    (hl0 : ∀ J, 0 ≤ lam J) (hl1 : ∑ J ∈ cutSets s, lam J = 1) (t : ℝ) :
    t * ((N : ℝ) * (finrank (ZMod 2) C : ℝ) - entropyBits R) +
        ∑ J ∈ cutSets s, lam J * ((∑ B ∈ parts s J, entropyBits (margB B R)) - entropyBits R -
          (N : ℝ) * (wsum w J : ℝ)) ≤
      t * finiteKL R (srcLaw (powN N C)) + finiteKL R Q := by
  obtain ⟨c, rfl⟩ := hQ
  have hF := finiteKL_srcLaw (powN N C) hR hRF
  rw [finrank_powN] at hF
  push_cast at hF
  have hcut : ∀ J ∈ cutSets s,
      lam J * ((∑ B ∈ parts s J, entropyBits (margB B R)) - entropyBits R -
        (N : ℝ) * (wsum w J : ℝ)) ≤ lam J * finiteKL R c.law := by
    intro J hJ
    have h := cut_inequality c hR hRQ hJ
    rw [wsum_wN] at h
    push_cast at h
    exact mul_le_mul_of_nonneg_left h (hl0 J)
  have hsum := Finset.sum_le_sum hcut
  rw [← Finset.sum_mul, hl1, one_mul] at hsum
  rw [hF]
  linarith

/-- The entropy side of the converse: (4), (5) and the dual weights.  For weights `λ` on cut
sets that are good for every subspace of `C`, and every law `R` on `C^N`,
`N L ≤ t (N k - H(R)) + ∑_J λ_J (∑_{B ∈ 𝓑_J} H(R_B) - H(R) - N w(J))`. -/
theorem limitL_le_entropy_form {a t : ℝ} (ha1 : a < 1) (ht0 : 0 ≤ 1 + t)
    (ht : (1 + t) * (1 - a) = 1) (N : ℕ) {lam : Finset ℕ → ℝ} (hl0 : ∀ J, 0 ≤ lam J)
    (hl1 : ∑ J ∈ cutSets s, lam J = 1)
    (hlam : ∀ V : Submodule (ZMod 2) (Blocks κ), V ≤ C →
      limitL t C w ≤ ∑ J ∈ cutSets s, lam J *
        (t * ((finrank (ZMod 2) C : ℝ) - finrank (ZMod 2) V) + (gapJ J V : ℝ) -
          (wsum w J : ℝ)))
    {R : Blocks (κN N κ) → ℝ} (hR : IsLaw R) (hRF : AbsCont R (srcLaw (powN N C))) :
    (N : ℝ) * limitL t C w ≤
      t * ((N : ℝ) * (finrank (ZMod 2) C : ℝ) - entropyBits R) +
        ∑ J ∈ cutSets s, lam J * ((∑ B ∈ parts s J, entropyBits (margB B R)) - entropyBits R -
          (N : ℝ) * (wsum w J : ℝ)) := by
  classical
  have h1a : 0 < 1 - a := by linarith
  have hc0 : ∀ B, 0 ≤ partWeight s lam B := partWeight_nonneg hl0
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ J ∈ cutSets s, lam J * (wsum w J : ℝ) := ⟨_, rfl⟩
  -- the right side, averaged
  have hA : ∑ J ∈ cutSets s, lam J * ((∑ B ∈ parts s J, entropyBits (margB B R)) -
      entropyBits R - (N : ℝ) * (wsum w J : ℝ)) =
      ∑ B, partWeight s lam B * entropyBits (margB B R) - entropyBits R - N * W := by
    have h := sum_cut_average hl1 (-entropyBits R) (fun B => entropyBits (margB B R))
      (fun J => (N : ℝ) * (wsum w J : ℝ))
    have e2 : ∑ J ∈ cutSets s, lam J * ((N : ℝ) * (wsum w J : ℝ)) = N * W := by
      rw [hW, Finset.mul_sum]
      exact sum_congr rfl fun J _ => by ring
    rw [e2] at h
    have e : ∀ J ∈ cutSets s, lam J * ((∑ B ∈ parts s J, entropyBits (margB B R)) -
        entropyBits R - (N : ℝ) * (wsum w J : ℝ)) =
        lam J * (-entropyBits R + (∑ B ∈ parts s J, entropyBits (margB B R)) -
          (N : ℝ) * (wsum w J : ℝ)) := fun J _ => by ring
    rw [Finset.sum_congr rfl e, h]
    ring
  -- (4): an extremal subspace
  have hsupp : ∀ x, 0 < R x → x ∈ powN N C := fun x hx => mem_of_srcLaw_pos _ (hRF x hx)
  obtain ⟨U, hU, hE⟩ := entropy_extremizer (E := Blocks (κN N κ)) (ι := Finset (Fin s))
    (F := fun B => (∀ i : B, κN N κ i → ZMod 2))
    (fun B => projB (κN N κ) B) (fun B => (1 - a) * partWeight s lam B)
    (fun B => mul_nonneg h1a.le (hc0 B)) (powN N C) hR hsupp
  have hE' : entropyBits R - (1 - a) * ∑ B, partWeight s lam B * entropyBits (margB B R) ≤
      (finrank (ZMod 2) U : ℝ) - (1 - a) * ∑ B, partWeight s lam B * (rankB B U : ℝ) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    exact hE
  -- (5): separate the copies
  have hC : (finrank (ZMod 2) U : ℝ) - (1 - a) * ∑ B, partWeight s lam B * (rankB B U : ℝ) ≤
      ∑ n, (finrank (ZMod 2) (sepV U n) : ℝ) -
        (1 - a) * ∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ) := by
    have h1 : (finrank (ZMod 2) U : ℝ) = ∑ n, (finrank (ZMod 2) (sepV U n) : ℝ) := by
      have := finrank_sepV U
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) this
    have h2 : ∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ) ≤
        ∑ B, partWeight s lam B * (rankB B U : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun B _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hc0 B)
      exact_mod_cast rankB_sepV_le U B
    have := mul_le_mul_of_nonneg_left h2 h1a.le
    linarith
  -- the dual weights on each separated copy
  have hD : ∀ n : Fin N, limitL t C w ≤
      t * (finrank (ZMod 2) C : ℝ) - t * (finrank (ZMod 2) (sepV U n) : ℝ) +
        ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ) -
        (finrank (ZMod 2) (sepV U n) : ℝ) - W := by
    intro n
    refine (hlam _ (sepV_le hU n)).trans_eq ?_
    have h := sum_cut_average hl1
      (t * ((finrank (ZMod 2) C : ℝ) - finrank (ZMod 2) (sepV U n)) -
        (finrank (ZMod 2) (sepV U n) : ℝ))
      (fun B => (rankB B (sepV U n) : ℝ)) (fun J => (wsum w J : ℝ))
    rw [← hW] at h
    have e : ∀ J ∈ cutSets s, lam J *
        (t * ((finrank (ZMod 2) C : ℝ) - finrank (ZMod 2) (sepV U n)) +
          (gapJ J (sepV U n) : ℝ) - (wsum w J : ℝ)) =
        lam J * (t * ((finrank (ZMod 2) C : ℝ) - finrank (ZMod 2) (sepV U n)) -
          (finrank (ZMod 2) (sepV U n) : ℝ) +
          (∑ B ∈ parts s J, (rankB B (sepV U n) : ℝ)) - (wsum w J : ℝ)) := by
      intro J _
      unfold gapJ
      push_cast
      ring
    rw [Finset.sum_congr rfl e, h]
    ring
  have hsumD : (N : ℝ) * limitL t C w ≤
      N * (t * (finrank (ZMod 2) C : ℝ)) - (1 + t) * ∑ n, (finrank (ZMod 2) (sepV U n) : ℝ) +
        ∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ) - N * W := by
    have h := Finset.sum_le_sum fun (n : Fin N) (_ : n ∈ Finset.univ) => hD n
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← Finset.mul_sum] at h
    linarith
  have hm := mul_le_mul_of_nonneg_left (hE'.trans hC) ht0
  have e1 : (1 + t) * (entropyBits R -
      (1 - a) * ∑ B, partWeight s lam B * entropyBits (margB B R)) =
      (1 + t) * entropyBits R - ∑ B, partWeight s lam B * entropyBits (margB B R) := by
    linear_combination (-(∑ B, partWeight s lam B * entropyBits (margB B R))) * ht
  have e2 : (1 + t) * (∑ n, (finrank (ZMod 2) (sepV U n) : ℝ) -
      (1 - a) * ∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ)) =
      (1 + t) * ∑ n, (finrank (ZMod 2) (sepV U n) : ℝ) -
        ∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ) := by
    linear_combination
      (-(∑ n, ∑ B, partWeight s lam B * (rankB B (sepV U n) : ℝ))) * ht
  rw [e1, e2] at hm
  rw [hA]
  linarith

/-- The per-chain converse: `N L ≤ D_α(F^N ‖ Q)` for every chain law `Q` with the pooled
budgets and every order below one. -/
theorem renyiDiv_ge_limitL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ)
    {Q : Blocks (κN N κ) → ℝ} (hQ : Q ∈ chainLaws (Blk (κN N κ)) (wN N w)) :
    (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ≤
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q := by
  classical
  have hF := srcLaw_isLaw (powN N C)
  have hQl : IsLaw Q := by
    obtain ⟨c, rfl⟩ := hQ
    exact c.law_isLaw
  have h1a : 0 < 1 - a := by linarith
  by_cases hz : 0 < renyiAffinity a (srcLaw (powN N C)) Q
  · obtain ⟨R, hR, hRF, hRQ, heq⟩ := exists_variational_eq ha0 ha1 hF hQl hz
    obtain ⟨lam, hl0, hl1, hlam⟩ := exists_cut_weights C w (a / (1 - a))
    rw [heq, EReal.coe_le_coe_iff]
    have ht : (1 + a / (1 - a)) * (1 - a) = 1 := by
      field_simp
      ring
    have ht0 : 0 ≤ 1 + a / (1 - a) := by
      have : 0 ≤ a / (1 - a) := div_nonneg ha0.le h1a.le
      linarith
    exact (limitL_le_entropy_form C w ha1 ht0 ht N hl0 hl1 hlam hR hRF).trans
      (variational_cut_average C w N hQ hR hRF hRQ hl0 hl1 _)
  · have htop : renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q = ⊤ :=
      (renyiDiv_eq_top_iff ha0 ha1 hF hQl).2
        (by rwa [← renyiAffinity_pos_iff ha0 ha1 hF.nonneg hQl.nonneg])
    rw [htop]
    exact le_top

/-- L ≤ A_N / N for every order below one -/
theorem costA_ge_limitL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N := by
  unfold costA
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact renyiDiv_ge_limitL C w ha0 ha1 N hQ

end Converse

end AffineMemory

end
