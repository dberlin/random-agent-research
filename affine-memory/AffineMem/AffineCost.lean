module

public import AffineMem.Theorem1
public import AffineMem.Minimax

/-! # The finite affine cost formula of Theorem 2

For every order `0 < α < 1`, with `t = α / (1 - α)`,
`A_N^aff = N · min_{μ ∈ 𝓜_N} Φ(μ)`, and the minimum defining `A_N^aff` is attained.

Lower bound: a uniform affine chain law `Q` whose support meets `C^N` is translated by a
common point to a uniform law on a linear space `E`; the optimizer of (2) is supported on
`U = E ∩ C^N`, the cut inequality (in the form `klDiv1_ge_priceD` for the source `U`) gives
`dim E - dim U ≥ max_J (g_J(U) - N w(J))`, and (5) passes to the empirical law of the
separated copies of `U`.  Upper bound: realize a minimizer `μ ∈ 𝓜_N` by a list of spaces, take
their product `U` and the enlargement of `U` at the pooled budgets, with the uniform law on
`U` as a candidate in (2). -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Reindexing a divergence -/

section Generic

variable {X : Type*} [Fintype X]

theorem renyiAffinity_comp_equiv (e : X ≃ X) (a : ℝ) (P Q : X → ℝ) :
    renyiAffinity a (fun x => P (e x)) (fun x => Q (e x)) = renyiAffinity a P Q := by
  unfold renyiAffinity
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

/-- Below order one the divergence is invariant under a common relabelling. -/
theorem renyiDiv_comp_equiv {α : ENNReal} (h1 : α < 1) (e : X ≃ X) (P Q : X → ℝ) :
    renyiDiv α (fun x => P (e x)) (fun x => Q (e x)) = renyiDiv α P Q := by
  by_cases hz : 0 < renyiAffinity α.toReal P Q
  · rw [renyiDiv_of_lt_one_of_pos h1 hz,
      renyiDiv_of_lt_one_of_pos h1 (by rwa [renyiAffinity_comp_equiv]),
      renyiAffinity_comp_equiv]
  · rw [renyiDiv_of_lt_one_of_not_pos h1 hz,
      renyiDiv_of_lt_one_of_not_pos h1 (by rwa [renyiAffinity_comp_equiv])]

end Generic

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-! ## Nested uniform laws on subspaces -/

omit [∀ i, DecidableEq (κ i)] in
theorem absCont_srcLaw {U E : Submodule (ZMod 2) (Blocks κ)} (h : U ≤ E) :
    AbsCont (srcLaw U) (srcLaw E) := fun x hx => by
  rw [srcLaw_of_mem E (h (mem_of_srcLaw_pos U hx))]
  positivity

/-- `D_1(unif U ‖ unif E) = dim E - dim U` for `U ≤ E`. -/
theorem finiteKL_srcLaw_srcLaw {U E : Submodule (ZMod 2) (Blocks κ)} (h : U ≤ E) :
    finiteKL (srcLaw U) (srcLaw E) =
      (finrank (ZMod 2) E : ℝ) - (finrank (ZMod 2) U : ℝ) := by
  rw [finiteKL_srcLaw E (srcLaw_isLaw U) (absCont_srcLaw h)]
  congr 1
  exact entropyBits_unifOn_submodule U

/-! ## Empirical laws of lists of subspaces -/

section Emp

variable {N : ℕ}

open Classical in
/-- The empirical law of a list `V_1,…,V_N` of subspaces: `μ(W) = #{n | V_n = W} / N`. -/
noncomputable def empLaw (V : Fin N → Submodule (ZMod 2) (Blocks κ))
    (W : Submodule (ZMod 2) (Blocks κ)) : ℝ :=
  ((univ.filter fun n => V n = W).card : ℝ) / N

/-- Averages against the empirical law are averages over the list. -/
theorem sum_empLaw_mul (V : Fin N → Submodule (ZMod 2) (Blocks κ))
    (f : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    ∑ W, empLaw V W * f W = (∑ n, f (V n)) / N := by
  classical
  have hfib : ∀ W, ∑ n ∈ univ.filter (fun n => V n = W), f (V n) =
      ((univ.filter fun n => V n = W).card : ℝ) * f W := by
    intro W
    rw [Finset.sum_congr rfl (fun n hn => by rw [(mem_filter.1 hn).2] :
      ∀ n ∈ univ.filter (fun n => V n = W), f (V n) = f W), sum_const, nsmul_eq_mul]
  rw [← Finset.sum_fiberwise (s := univ) (g := V) (f := fun n => f (V n)), Finset.sum_div]
  refine sum_congr rfl fun W _ => ?_
  rw [hfib W]
  unfold empLaw
  rw [div_mul_eq_mul_div]

/-- The empirical law of a list of subspaces of `C` lies in `𝓜_N`. -/
theorem isLawOnN_empLaw {C : Submodule (ZMod 2) (Blocks κ)} (hN : 1 ≤ N)
    {V : Fin N → Submodule (ZMod 2) (Blocks κ)} (hV : ∀ n, V n ≤ C) :
    IsLawOnN N C (empLaw V) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⟨fun W => ?_, ?_, fun W hW => ?_⟩, fun W => ⟨((univ.filter fun n => V n = W).card : ℤ), ?_⟩⟩
  · unfold empLaw
    positivity
  · have h := sum_empLaw_mul V (fun _ => (1 : ℝ))
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [h, div_self hNpos.ne']
  · have hne : (univ.filter fun n => V n = W).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hW
      unfold empLaw
      rw [h0]
      simp
    obtain ⟨n, hn⟩ := hne
    rw [← (mem_filter.1 hn).2]
    exact hV n
  · unfold empLaw
    rw [mul_div_cancel₀ _ hNpos.ne']
    push_cast
    rfl

/-- Every law in `𝓜_N` is the empirical law of a list of `N` subspaces of `C`. -/
theorem exists_empLaw_eq {C : Submodule (ZMod 2) (Blocks κ)} (hN : 1 ≤ N)
    {μ : Submodule (ZMod 2) (Blocks κ) → ℝ} (hμ : IsLawOnN N C μ) :
    ∃ V : Fin N → Submodule (ZMod 2) (Blocks κ), (∀ n, V n ≤ C) ∧ empLaw V = μ := by
  classical
  obtain ⟨hlaw, hint⟩ := hμ
  choose z hz using hint
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hz0 : ∀ W, 0 ≤ z W := fun W => by
    have : (0 : ℝ) ≤ z W := by
      rw [← hz W]
      exact mul_nonneg hNpos.le (hlaw.nonneg W)
    exact_mod_cast this
  have hc : ∀ W, (((z W).toNat : ℕ) : ℝ) = N * μ W := fun W => by
    rw [hz W]
    have := Int.toNat_of_nonneg (hz0 W)
    exact_mod_cast this
  have hsum : ∑ W, (z W).toNat = N := by
    have : ((∑ W, (z W).toNat : ℕ) : ℝ) = N := by
      push_cast
      simp_rw [hc]
      rw [← mul_sum, hlaw.sum_one, mul_one]
    exact_mod_cast this
  have hcard : Fintype.card (Σ W : Submodule (ZMod 2) (Blocks κ), Fin (z W).toNat) =
      Fintype.card (Fin N) := by
    rw [Fintype.card_sigma]
    simp [hsum]
  let e : Fin N ≃ Σ W : Submodule (ZMod 2) (Blocks κ), Fin (z W).toNat :=
    (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun n => (e n).1, fun n => ?_, ?_⟩
  · apply hlaw.le
    intro h0
    have h1 := hc (e n).1
    rw [h0, mul_zero] at h1
    have h2 : (z (e n).1).toNat = 0 := by exact_mod_cast h1
    have h3 := (e n).2.pos
    omega
  · funext W
    have hcount : (univ.filter fun n => (e n).1 = W).card = (z W).toNat := by
      rw [Finset.card_filter,
        Equiv.sum_comp e (fun x : Σ W : Submodule (ZMod 2) (Blocks κ), Fin (z W).toNat =>
          if x.1 = W then 1 else 0),
        Fintype.sum_sigma]
      refine (Finset.sum_congr rfl (g := fun W' => if W' = W then (z W').toNat else 0)
        fun W' _ => ?_).trans (by simp)
      by_cases h : W' = W <;> simp [h]
    unfold empLaw
    have hcount' : ((univ.filter fun n => (e n).1 = W).card : ℝ) = N * μ W := by
      rw [← hc W, ← hcount]
    rw [hcount', mul_div_cancel_left₀ _ hNpos.ne']

/-- The score of an empirical law, multiplied out. -/
theorem empLaw_score (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) (hN : 1 ≤ N) (t : ℝ)
    (V : Fin N → Submodule (ZMod 2) (Blocks κ)) (J : Finset ℕ) :
    (N : ℝ) * (t * ((finrank (ZMod 2) C : ℝ) -
        ∑ W, empLaw V W * (finrank (ZMod 2) W : ℝ)) +
        ((∑ W, empLaw V W * (gapJ J W : ℝ)) - (wsum w J : ℝ))) =
      t * ((N : ℝ) * (finrank (ZMod 2) C : ℝ) - ∑ n, (finrank (ZMod 2) (V n) : ℝ)) +
        ((∑ n, (gapJ J (V n) : ℝ)) - (N : ℝ) * (wsum w J : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_empLaw_mul V (fun W => (finrank (ZMod 2) W : ℝ)),
    sum_empLaw_mul V (fun W => (gapJ J W : ℝ))]
  field_simp

end Emp

/-! ## The cost of a uniform affine chain law -/

variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

omit [∀ i, DecidableEq (κ i)] in
theorem finrank_powN (N : ℕ) :
    finrank (ZMod 2) (powN N C) = N * finrank (ZMod 2) C := by
  rw [powN_eq_prodN, finrank_prodN]
  simp

/-- Lower bound for a uniform law on a linear space. -/
theorem linear_cost_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    (E : Submodule (ZMod 2) (Blocks (κN N κ)))
    (hE : unifOn (E : Set (Blocks (κN N κ))) ∈ chainLaws (Blk (κN N κ)) (wN N w)) :
    (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) ≤
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) (unifOn (E : Set (Blocks (κN N κ)))) := by
  have ht : 0 ≤ a / (1 - a) := div_nonneg ha0.le (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hF := srcLaw_isLaw (powN N C)
  have hQ : IsLaw (srcLaw E) := srcLaw_isLaw E
  have hz : 0 < renyiAffinity a (srcLaw (powN N C)) (srcLaw E) := by
    refine (renyiAffinity_pos_iff ha0 ha1 hF.nonneg hQ.nonneg).2 ⟨0, ?_, ?_⟩
    · rw [srcLaw_of_mem _ (zero_mem _)]
      positivity
    · rw [srcLaw_of_mem _ (zero_mem _)]
      positivity
  obtain ⟨R, hR, hRF, hRQ, hval⟩ := exists_variational_eq ha0 ha1 hF hQ hz
  change _ ≤ renyiDiv _ _ (srcLaw E)
  rw [hval, EReal.coe_le_coe_iff]
  have hUle : E ⊓ powN N C ≤ powN N C := inf_le_right
  have hUE : E ⊓ powN N C ≤ E := inf_le_left
  have hRU : AbsCont R (srcLaw (E ⊓ powN N C)) := fun x hx => by
    rw [srcLaw_of_mem (E ⊓ powN N C)
      ⟨mem_of_srcLaw_pos E (hRQ x hx), mem_of_srcLaw_pos _ (hRF x hx)⟩]
    positivity
  have h1 := finiteKL_srcLaw _ hR hRF
  have h2 := finiteKL_srcLaw _ hR hRQ
  have h3 := finiteKL_srcLaw _ hR hRU
  have h4 := finiteKL_nonneg hR.nonneg hR.sum_one (srcLaw_isLaw (E ⊓ powN N C)).nonneg
    (srcLaw_isLaw (E ⊓ powN N C)).sum_one hRU
  -- the cut price of `U`
  obtain ⟨c, hc⟩ := hE
  have hc' : c.law = unifOn (E : Set (Blocks (κN N κ))) := hc
  obtain ⟨J0, hJ0, hJ0max⟩ := exists_priceD_eq (E ⊓ powN N C) (wN N w)
  have h5 : ((priceD (E ⊓ powN N C) (wN N w) : ℝ) : EReal) ≤
      klDiv1 (srcLaw (E ⊓ powN N C)) (srcLaw E) := by
    have := klDiv1_ge_priceD (E ⊓ powN N C) (wN N w) c hJ0 hJ0max
    rw [hc'] at this
    exact this
  rw [klDiv1_of_absCont (absCont_srcLaw hUE), EReal.coe_le_coe_iff,
    finiteKL_srcLaw_srcLaw hUE] at h5
  -- the empirical law of the separated copies
  have hμ : IsLawOnN N C (empLaw (sepV (E ⊓ powN N C))) :=
    isLawOnN_empLaw hN (fun n => sepV_le hUle n)
  obtain ⟨-, -, -, hmin⟩ := exists_PhiN_min C w (a / (1 - a)) hN
  have h6 := hmin _ hμ
  have hK : (finrank (ZMod 2) (powN N C) : ℝ) = (N : ℝ) * (finrank (ZMod 2) C : ℝ) := by
    exact_mod_cast finrank_powN C N
  have h7 : (N : ℝ) * Phi (a / (1 - a)) C w (empLaw (sepV (E ⊓ powN N C))) ≤
      a / (1 - a) * ((finrank (ZMod 2) (powN N C) : ℝ) -
        (finrank (ZMod 2) (E ⊓ powN N C : Submodule (ZMod 2) (Blocks (κN N κ))) : ℝ)) +
        (priceD (E ⊓ powN N C) (wN N w) : ℝ) := by
    rw [← le_div_iff₀' hNpos, Phi_le_iff]
    intro J hJ
    rw [le_div_iff₀' hNpos, empLaw_score C w hN]
    have g1 := gapJ_sepV_le (E ⊓ powN N C) J
    have g2 := le_priceD (E ⊓ powN N C) (wN N w) hJ
    rw [wsum_wN] at g2
    have g3 := finrank_sepV (E ⊓ powN N C)
    have g1' : (∑ n, (gapJ J (sepV (E ⊓ powN N C) n) : ℝ)) ≤
        (gapJ J (E ⊓ powN N C) : ℝ) := by exact_mod_cast g1
    have g2' : (gapJ J (E ⊓ powN N C) : ℝ) - (N : ℝ) * (wsum w J : ℝ) ≤
        (priceD (E ⊓ powN N C) (wN N w) : ℝ) := by exact_mod_cast g2
    have g3' : (finrank (ZMod 2) (E ⊓ powN N C : Submodule (ZMod 2) (Blocks (κN N κ))) : ℝ) =
        ∑ n, (finrank (ZMod 2) (sepV (E ⊓ powN N C) n) : ℝ) := by exact_mod_cast g3
    rw [← g3', ← hK]
    linarith
  have h8 := mul_le_mul_of_nonneg_left h6 hNpos.le
  have h9 := mul_le_mul_of_nonneg_left h4 ht
  rw [h3] at h9 h4
  rw [h1, h2]
  nlinarith

/-- Lower bound: every uniform affine chain law costs at least `N min_{𝓜_N} Φ`. -/
theorem affine_cost_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {Q : Blocks (κN N κ) → ℝ} (hQ : Q ∈ chainLaws (Blk (κN N κ)) (wN N w))
    (hA : IsUniformAffine Q) :
    (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) ≤
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q := by
  obtain ⟨E, y0, rfl⟩ := hA
  have hQlaw : IsLaw (unifOn {y : Blocks (κN N κ) | y - y0 ∈ E}) :=
    unifOn_isLaw ⟨y0, by simp⟩
  by_cases hex : ∃ x, 0 < srcLaw (powN N C) x ∧ 0 < unifOn {y : Blocks (κN N κ) | y - y0 ∈ E} x
  · obtain ⟨x0, hx0F, hx0Q⟩ := hex
    have hx0S := mem_of_srcLaw_pos _ hx0F
    have hx0T : x0 - y0 ∈ E := by
      by_contra h
      unfold unifOn at hx0Q
      rw [ite_eq_right (by exact h)] at hx0Q
      exact lt_irrefl _ hx0Q
    have hFe : (fun x => srcLaw (powN N C) (Equiv.addRight x0 x)) = srcLaw (powN N C) := by
      funext x
      have hmem : Equiv.addRight x0 x ∈ (powN N C : Set (Blocks (κN N κ))) ↔
          x ∈ (powN N C : Set (Blocks (κN N κ))) := (powN N C).add_mem_iff_left hx0S
      unfold srcLaw unifOn
      by_cases hx : x ∈ (powN N C : Set (Blocks (κN N κ)))
      · rw [ite_eq_left (hmem.2 hx), ite_eq_left hx]
      · rw [ite_eq_right (mt hmem.1 hx), ite_eq_right hx]
    have hQe : (fun x => unifOn {y : Blocks (κN N κ) | y - y0 ∈ E} (Equiv.addRight x0 x)) =
        unifOn (E : Set (Blocks (κN N κ))) := by
      funext x
      have hmem : Equiv.addRight x0 x ∈ {y : Blocks (κN N κ) | y - y0 ∈ E} ↔
          x ∈ (E : Set (Blocks (κN N κ))) := by
        show x + x0 - y0 ∈ E ↔ x ∈ E
        rw [add_sub_assoc]
        exact E.add_mem_iff_left hx0T
      have hcard : ({y : Blocks (κN N κ) | y - y0 ∈ E}).ncard =
          (E : Set (Blocks (κN N κ))).ncard := by
        have himg : {y : Blocks (κN N κ) | y - y0 ∈ E} =
            (fun y => y + y0) '' (E : Set (Blocks (κN N κ))) := by
          ext y
          constructor
          · intro hy
            exact ⟨y - y0, hy, sub_add_cancel y y0⟩
          · rintro ⟨z, hz, rfl⟩
            show z + y0 - y0 ∈ E
            rwa [add_sub_cancel_right]
        rw [himg, Set.ncard_image_of_injective _ (add_left_injective y0)]
      unfold unifOn
      rw [hcard]
      by_cases hx : x ∈ (E : Set (Blocks (κN N κ)))
      · rw [ite_eq_left (hmem.2 hx), ite_eq_left hx]
      · rw [ite_eq_right (mt hmem.1 hx), ite_eq_right hx]
    rw [← renyiDiv_comp_equiv (ofReal_lt_one_of ha1) (Equiv.addRight x0), hFe, hQe]
    apply linear_cost_ge C w ha0 ha1 hN E
    have hch := chainLaws_equiv (fun i => (Equiv.addRight (x0 i)).symm) hQ
    rw [← hQe]
    exact hch
  · rw [(renyiDiv_eq_top_iff ha0 ha1 (srcLaw_isLaw (powN N C)) hQlaw).2 hex]
    exact le_top

/-- Upper bound: a uniform (linear) chain law costing at most `N min_{𝓜_N} Φ`. -/
theorem exists_affine_cost_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ Q, Q ∈ chainLaws (Blk (κN N κ)) (wN N w) ∧ IsUniformAffine Q ∧
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q ≤
        (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) := by
  obtain ⟨μ, hμ, hΦ, -⟩ := exists_PhiN_min C w (a / (1 - a)) hN
  obtain ⟨V, hV, rfl⟩ := exists_empLaw_eq hN hμ
  have hU : prodN V ≤ powN N C := prodN_le_powN V hV
  have hUE : prodN V ≤ enlargement (prodN V) (wN N w) := le_enlargement _ _
  refine ⟨unifOn (enlargement (prodN V) (wN N w) : Set (Blocks (κN N κ))),
    enlargement_mem_chainLaws _ _, ⟨enlargement (prodN V) (wN N w), 0, ?_⟩, ?_⟩
  · congr 1
    ext y
    simp
  change renyiDiv _ _ (srcLaw (enlargement (prodN V) (wN N w))) ≤ _
  have h :=
    renyiDiv_le_variational ha0 ha1 (srcLaw_isLaw (powN N C))
      (srcLaw_isLaw (enlargement (prodN V) (wN N w))) (srcLaw_isLaw (prodN V))
      (absCont_srcLaw hU) (absCont_srcLaw hUE)
  refine h.trans ?_
  rw [EReal.coe_le_coe_iff, finiteKL_srcLaw_srcLaw hU, finiteKL_srcLaw_srcLaw hUE, ← hΦ]
  obtain ⟨J, hJ, hJeq⟩ := exists_priceD_eq (prodN V) (wN N w)
  have hfe : (finrank (ZMod 2) (enlargement (prodN V) (wN N w)) : ℝ) =
      (finrank (ZMod 2) (prodN V) : ℝ) + (priceD (prodN V) (wN N w) : ℝ) := by
    exact_mod_cast finrank_enlargement (prodN V) (wN N w)
  rw [gapJ_prodN, wsum_wN] at hJeq
  have hJ' : (priceD (prodN V) (wN N w) : ℝ) =
      (∑ n, (gapJ J (V n) : ℝ)) - (N : ℝ) * (wsum w J : ℝ) := by
    rw [← hJeq]
    push_cast
    ring
  have hs := empLaw_score C w hN (a / (1 - a)) V J
  have hle := le_Phi C w (a / (1 - a)) (empLaw V) hJ
  have hK : (finrank (ZMod 2) (powN N C) : ℝ) = (N : ℝ) * (finrank (ZMod 2) C : ℝ) := by
    exact_mod_cast finrank_powN C N
  have hd : (finrank (ZMod 2) (prodN V) : ℝ) = ∑ n, (finrank (ZMod 2) (V n) : ℝ) := by
    exact_mod_cast finrank_prodN V
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) N)
  rw [hs] at hmul
  rw [hfe, hJ', hK, hd]
  linarith

/-! ## The finite affine cost formula -/

/-- A_N^aff / N = min over 𝓜_N of Φ, for every order below one -/
theorem costAaff_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    costAaff (ENNReal.ofReal a) C w N = (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) := by
  unfold costAaff
  apply le_antisymm
  · obtain ⟨Q, hQ, hA, hle⟩ := exists_affine_cost_le C w ha0 ha1 hN
    exact (sInf_le (Set.mem_image_of_mem _ (And.intro hQ hA))).trans hle
  · apply le_sInf
    rintro _ ⟨Q, ⟨hQ, hA⟩, rfl⟩
    exact affine_cost_ge C w ha0 ha1 hN hQ hA

/-- and the minimum is attained by a uniform affine chain law -/
theorem costAaff_attained {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ Q, Q ∈ chainLaws (Blk (κN N κ)) (wN N w) ∧ IsUniformAffine Q ∧
      renyiDiv (ENNReal.ofReal a) (srcLaw (powN N C)) Q = costAaff (ENNReal.ofReal a) C w N := by
  obtain ⟨Q, hQ, hA, hle⟩ := exists_affine_cost_le C w ha0 ha1 hN
  refine ⟨Q, hQ, hA, le_antisymm ?_ (sInf_le (Set.mem_image_of_mem _ (And.intro hQ hA)))⟩
  rw [costAaff_eq C w ha0 ha1 hN]
  exact hle

end Source

end AffineMemory

end
