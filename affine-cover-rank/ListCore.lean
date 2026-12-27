import ListAux

/-!
# Lemma 20 (intersection) in the nowhere-zero case

* `core`: the product form. On `𝔽₂^k × 𝔽₂^l`, a nowhere-zero label whose good rows are
  combinations of the characters in `TA`, whose good columns are combinations of the characters
  in `TB`, with few bad rows and columns, and which is covered by `0/1` tests `V` with
  `sp(G V) ≤ M`, is a combination of the products `χ_η(u) χ_η'(v)`, `η ∈ TB`, `η' ∈ TA`.
* `fiber_split`: the fiber `z + (A ∩ B)^⊥` is parametrized by `𝔽₂^k × 𝔽₂^l`, the first factor
  running over `B^⊥`, the second inside `A^⊥`.
* `frac`, `Aux.meet`, `intersection`: Lemma 20 for auxiliary tests: the intersected scope, accepting
  where both failure fractions on the fiber are below `2^(-4a)`, with one list of size at most
  `2^(2a)`.
-/

namespace AffineCoverRank.Flats

open Finset Module Classical

noncomputable section

variable {m n k l : ℕ}

/-! ## Spaces of functions with prescribed Walsh support -/

/-- Functions on `𝔽₂^k` whose Walsh support lies in `T`. -/
def wspan (T : Finset (Cube k)) : Submodule ℝ (Cube k → ℝ) where
  carrier := {e | ∀ ζ ∉ T, walsh e ζ = 0}
  add_mem' := by
    intro e e' he he' ζ hζ
    simp only [Set.mem_ofPred_eq] at he he'
    rw [walsh_add, he ζ hζ, he' ζ hζ, add_zero]
  zero_mem' := by
    intro ζ _; simp [walsh]
  smul_mem' := by
    intro c e he ζ hζ
    simp only [Set.mem_ofPred_eq] at he ⊢
    have : walsh (c • e) ζ = c * walsh e ζ := by
      simp only [walsh, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [this, he ζ hζ, mul_zero]

lemma mem_wspan {T : Finset (Cube k)} {e : Cube k → ℝ} : e ∈ wspan T ↔ ∀ ζ ∉ T, walsh e ζ = 0 :=
  Iff.rfl

lemma sp_le_of_mem_wspan {T : Finset (Cube k)} {e : Cube k → ℝ} (he : e ∈ wspan T) :
    sp e ≤ T.card := by
  refine card_le_card fun ζ hζ => ?_
  by_contra h
  exact (mem_filter.mp hζ).2 (he ζ h)

lemma sp_sub_le (f h : Cube k → ℝ) : sp (f - h) ≤ sp f + sp h := by
  unfold sp
  refine le_trans (card_le_card (fun u hu => ?_)) (card_union_le _ _)
  simp only [wsupp, mem_filter, mem_univ, true_and, mem_union] at hu ⊢
  by_contra hc
  push Not at hc
  apply hu
  have : walsh (f - h) u = walsh f u - walsh h u := by
    simp [walsh, sub_mul, sum_sub_distrib]
  rw [this, hc.1, hc.2, sub_zero]

/-- A function of small sparsity vanishing outside few points vanishes. Real-valued form. -/
lemma injective_of_small {T : Finset (Cube k)} (BX : Finset (Cube k)) {a : ℝ} (ha : 10 ≤ a)
    (hT : (T.card : ℝ) ≤ (2 : ℝ) ^ a) (hB : (BX.card : ℝ) < (2 : ℝ) ^ (-(4 * a)) * 2 ^ k)
    (e : Cube k → ℝ) (he : e ∈ wspan T) (h0 : ∀ x ∈ BXᶜ, e x = 0) : e = 0 := by
  apply vanish_of_sparse e BX (fun x hx => h0 x (mem_compl.mpr hx))
  have h1 := (intersection_arith (M := 0) (w := a) ha le_rfl (by positivity) le_rfl).1
  have hs0 : (sp e : ℝ) ≤ T.card := by exact_mod_cast sp_le_of_mem_wspan he
  have hs : (sp e : ℝ) ≤ (2 : ℝ) ^ a := hs0.trans hT
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  calc (BX.card : ℝ) * sp e ≤ BX.card * (2 : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ < (2 : ℝ) ^ (-(4 * a)) * 2 ^ k * (2 : ℝ) ^ a := mul_lt_mul_of_pos_right hB h2a
    _ = ((2 : ℝ) ^ a * (2 : ℝ) ^ (-(4 * a))) * 2 ^ k := by ring
    _ < 1 * 2 ^ k := mul_lt_mul_of_pos_right h1 hk
    _ = 2 ^ k := one_mul _

/-! ## The product form of Lemma 20 -/

/-- **Lemma 20, product form (nowhere-zero case).** -/
theorem core (G : Cube k → Cube l → ℝ) (TA : Finset (Cube l)) (TB : Finset (Cube k))
    (BX : Finset (Cube k)) (BY : Finset (Cube l)) {a M : ℝ} (ha : 10 ≤ a) (hM0 : 0 ≤ M)
    (hM : M ≤ (2 : ℝ) ^ a) (hTA : (TA.card : ℝ) ≤ (2 : ℝ) ^ a) (hTB : (TB.card : ℝ) ≤ (2 : ℝ) ^ a)
    (hBX : (BX.card : ℝ) < (2 : ℝ) ^ (-(4 * a)) * 2 ^ k)
    (hBY : (BY.card : ℝ) < (2 : ℝ) ^ (-(4 * a)) * 2 ^ l)
    (rows : ∀ u ∉ BX, ∀ ζ ∉ TA, walsh (G u) ζ = 0)
    (cols : ∀ v ∉ BY, ∀ ζ ∉ TB, walsh (fun u => G u v) ζ = 0)
    (nz : ∀ u v, G u v ≠ 0)
    (cover : ∀ z : Cube (k + l), ∃ V : Cube (k + l) → ℝ, V z = 1 ∧ (∀ y, V y = 0 ∨ V y = 1) ∧
      (sp (fun y => G (fstC y) (sndC y) * V y) : ℝ) ≤ M) :
    ∃ c : Cube k → Cube l → ℝ, ∀ u v,
      G u v = ∑ η ∈ TB, ∑ η' ∈ TA, c η η' * (chi η u * chi η' v) := by
  -- the completion
  obtain ⟨g0, hcol0, hrow0, hagree⟩ := completion (wspan TB) (wspan TA) BXᶜ {v | v ∉ BY}
    (injective_of_small BX ha hTB hBX)
    (fun e he h0 => injective_of_small BY ha hTA hBY e he
      (fun v hv => h0 v (by simpa using hv)))
    G (fun v hv => cols v hv) (fun u hu => rows u (by simpa using hu))
  -- `g0` is a combination of products
  set b : Cube k → Cube l → ℝ := fun ζ v => walsh (fun u => g0 u v) ζ with hb
  have hbF : ∀ ζ, b ζ ∈ wspan TA := by
    intro ζ
    have e : b ζ = ∑ u, chi ζ u • g0 u := by
      funext v; simp [hb, walsh, Finset.sum_apply, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hrow0 u)
  set c : Cube k → Cube l → ℝ := fun ζ η' =>
    ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ l)⁻¹ * walsh (b ζ) η' with hc
  have hg0 : ∀ u v, g0 u v = ∑ η ∈ TB, ∑ η' ∈ TA, c η η' * (chi η u * chi η' v) := by
    intro u v
    rw [eq_comb_of_wsupp (fun u => g0 u v) TB (hcol0 v) u]
    refine sum_congr rfl fun η _ => ?_
    rw [show walsh (fun u => g0 u v) η = b η v from rfl,
      eq_comb_of_wsupp (b η) TA (hbF η) v, mul_sum, sum_mul]
    refine sum_congr rfl fun η' _ => ?_
    simp only [hc]; ring
  refine ⟨c, fun u v => ?_⟩
  rw [← hg0]
  by_contra hne
  -- the discrepancy on the joint cube
  obtain ⟨V, hV1, hV01, hVsp⟩ := cover (cat u v)
  set Gj : Cube (k + l) → ℝ := fun y => G (fstC y) (sndC y) * V y with hGj
  set g0j : Cube (k + l) → ℝ := fun y => g0 (fstC y) (sndC y) with hg0j
  set Dp : Cube (k + l) → ℝ := Gj * Gj - Gj * g0j with hDp
  have hDval : ∀ y, Dp y = Gj y * (G (fstC y) (sndC y) - g0 (fstC y) (sndC y)) := by
    intro y
    simp only [hDp, hGj, hg0j, Pi.sub_apply, Pi.mul_apply]
    rcases hV01 y with h | h <;> rw [h] <;> ring
  have hDz : Dp (cat u v) ≠ 0 := by
    rw [hDval]
    simp only [hGj, fstC_cat, sndC_cat, hV1, mul_one]
    exact mul_ne_zero (nz u v) (sub_ne_zero.mpr hne)
  set F := univ.filter fun y : Cube (k + l) => fstC y ∈ BX ∧ sndC y ∈ BY with hF
  have hFv : ∀ y, y ∉ F → Dp y = 0 := by
    intro y hy
    rw [hDval]
    have : fstC y ∈ BXᶜ ∨ sndC y ∈ {v | v ∉ BY} := by
      simp only [hF, mem_filter, mem_univ, true_and, not_and_or] at hy
      rcases hy with h | h
      · exact Or.inl (mem_compl.mpr h)
      · exact Or.inr h
    rw [hagree _ _ this, sub_self, mul_zero]
  have hFc : (F.card : ℝ) = BX.card * BY.card := by
    rw [hF, card_split (· ∈ BX) (· ∈ BY), filter_mem_eq_inter, filter_mem_eq_inter, univ_inter,
      univ_inter]
    push_cast; rfl
  -- sparsity of the discrepancy
  have hg0sp : (sp g0j : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
    have e : g0j = fun y => ∑ p ∈ TB ×ˢ TA, c p.1 p.2 * chi (cat p.1 p.2) y := by
      funext y
      simp only [hg0j, hg0, sum_product, chi_cat]
    have h1 : sp g0j ≤ (TB ×ˢ TA).card := by rw [e]; exact sp_comb_le _ _ _
    rw [card_product] at h1
    have e2 : (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ a * (2 : ℝ) ^ a := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    calc (sp g0j : ℝ) ≤ (TB.card : ℝ) * TA.card := by exact_mod_cast h1
      _ ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ a := mul_le_mul hTB hTA (Nat.cast_nonneg _) (by positivity)
      _ = _ := e2.symm
  have hGsp : (sp Gj : ℝ) ≤ M := hVsp
  have hDsp : (sp Dp : ℝ) ≤ (2 : ℝ) ^ (3 * a + 1) := by
    have h1 : sp Dp ≤ sp Gj * sp Gj + sp Gj * sp g0j :=
      (sp_sub_le _ _).trans (Nat.add_le_add (sp_mul_le _ _) (sp_mul_le _ _))
    have h2 := (intersection_arith (w := a) ha hM0 hM le_rfl).2.2.1
    have hG0 : (0 : ℝ) ≤ sp Gj := by positivity
    calc (sp Dp : ℝ) ≤ sp Gj * sp Gj + sp Gj * sp g0j := by exact_mod_cast h1
      _ ≤ M ^ 2 + M * (2 : ℝ) ^ (2 * a) := by
          have := mul_le_mul hGsp hGsp hG0 hM0
          have := mul_le_mul hGsp hg0sp (by positivity) hM0
          nlinarith
      _ ≤ _ := h2
  have hsmall : (F.card : ℝ) * sp Dp < 2 ^ (k + l) := by
    have h4 := (intersection_arith (w := a) ha hM0 hM le_rfl).2.2.2.1
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have hl : (0 : ℝ) < 2 ^ l := by positivity
    have hFlt : (F.card : ℝ) < (2 : ℝ) ^ (-(8 * a)) * 2 ^ (k + l) := by
      rw [hFc]
      have e8 : (2 : ℝ) ^ (-(8 * a)) = (2 : ℝ) ^ (-(4 * a)) * (2 : ℝ) ^ (-(4 * a)) := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf
      rw [e8, pow_add]
      calc (BX.card : ℝ) * BY.card ≤ BX.card * ((2 : ℝ) ^ (-(4 * a)) * 2 ^ l) :=
            mul_le_mul_of_nonneg_left hBY.le (Nat.cast_nonneg _)
        _ < (2 : ℝ) ^ (-(4 * a)) * 2 ^ k * ((2 : ℝ) ^ (-(4 * a)) * 2 ^ l) :=
            mul_lt_mul_of_pos_right hBX (by positivity)
        _ = _ := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * a + 1) := by positivity
    calc (F.card : ℝ) * sp Dp ≤ F.card * (2 : ℝ) ^ (3 * a + 1) :=
          mul_le_mul_of_nonneg_left hDsp (Nat.cast_nonneg _)
      _ < (2 : ℝ) ^ (-(8 * a)) * 2 ^ (k + l) * (2 : ℝ) ^ (3 * a + 1) :=
          mul_lt_mul_of_pos_right hFlt hpos
      _ = ((2 : ℝ) ^ (3 * a + 1) * (2 : ℝ) ^ (-(8 * a))) * 2 ^ (k + l) := by ring
      _ < 1 * 2 ^ (k + l) := mul_lt_mul_of_pos_right h4 (by positivity)
      _ = _ := one_mul _
  have h0 := vanish_of_sparse Dp F hFv hsmall
  exact hDz (by rw [h0]; rfl)

/-! ## The fiber of an intersection of scopes -/

/-- The joint parametrization `(u, v) ↦ iQ u + iP v`. -/
def joint (iQ : Cube k →ₗ[ZMod 2] Cube m) (iP : Cube l →ₗ[ZMod 2] Cube m) :
    Cube (k + l) →ₗ[ZMod 2] Cube m :=
  iQ.comp fstL + iP.comp sndL

lemma joint_apply (iQ : Cube k →ₗ[ZMod 2] Cube m) (iP : Cube l →ₗ[ZMod 2] Cube m)
    (z : Cube (k + l)) : joint iQ iP z = iQ (fstC z) + iP (sndC z) := rfl

lemma cat_zero : cat (0 : Cube k) (0 : Cube l) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cat]

/-- **Fiber splitting.** For scopes `A`, `B` there are injective linear maps `iQ` onto `B^⊥` and
`iP` into `A^⊥` such that `(u, v) ↦ iQ u + iP v` is a bijection onto `(A ∩ B)^⊥`. -/
theorem fiber_split (A B : Space m) : ∃ (k l : ℕ) (iQ : Cube k →ₗ[ZMod 2] Cube m)
    (iP : Cube l →ₗ[ZMod 2] Cube m), Function.Injective iQ ∧ LinearMap.range iQ = perp B ∧
    (∀ v, iP v ∈ perp A) ∧ Function.Injective (joint iQ iP) ∧
    LinearMap.range (joint iQ iP) = perp (A ⊓ B) := by
  set P := perp A
  set Q := perp B
  obtain ⟨C, hC⟩ := (P ⊓ Q).exists_isCompl
  set P1 := C ⊓ P
  refine ⟨dim Q, dim P1, inc Q, inc P1, inc_inj Q, inc_range Q,
    fun v => (inc_mem P1 v).2, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [joint_apply] at hz
    have e : inc Q (fstC z) = inc P1 (sndC z) := (add_eq_zero_iff_eq' _ _).mp hz
    have hmem : inc Q (fstC z) ∈ (P ⊓ Q) ⊓ C := by
      refine ⟨⟨?_, inc_mem Q _⟩, ?_⟩
      · rw [e]; exact (inc_mem P1 _).2
      · rw [e]; exact (inc_mem P1 _).1
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have h1 : fstC z = 0 := inc_inj Q (by rw [hmem, map_zero])
    have h2 : sndC z = 0 := inc_inj P1 (by rw [← e, hmem, map_zero])
    rw [← cat_split z, h1, h2, cat_zero]
  · rw [perp_inf]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [joint_apply, add_comm]
      exact Submodule.add_mem_sup (inc_mem P1 _).2 (inc_mem Q _)
    · intro x hx
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
      have htop : p ∈ C ⊔ (P ⊓ Q) := by rw [hC.symm.sup_eq_top]; trivial
      obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.mp htop
      have hcP : c ∈ P := by
        have := P.add_mem hp hr.1
        rwa [add_assoc, add_self_cube, add_zero] at this
      have hc1 : c ∈ LinearMap.range (inc P1) := by rw [inc_range]; exact ⟨hc, hcP⟩
      have hq1 : r + q ∈ LinearMap.range (inc Q) := by rw [inc_range]; exact Q.add_mem hr.2 hq
      obtain ⟨v, hv⟩ := hc1
      obtain ⟨u, hu⟩ := hq1
      refine ⟨cat u v, ?_⟩
      rw [joint_apply, fstC_cat, sndC_cat, hu, hv]
      abel

lemma dot_joint (iQ : Cube k →ₗ[ZMod 2] Cube m) (iP : Cube l →ₗ[ZMod 2] Cube m) (ζ : Cube m) :
    tr (joint iQ iP) ζ = cat (tr iQ ζ) (tr iP ζ) := by
  rw [← sub_eq_zero]
  refine dot_eq_zero fun z => ?_
  rw [sub_cube, dot_add_left, dot_tr, joint_apply, dot_add_right, dot_cat_left, dot_tr, dot_tr]
  have key : ∀ p : ZMod 2, p + p = 0 := by decide
  exact key _

/-! ## Failure fractions and the intersected test -/

/-- The fraction of the fiber `z + H` on which `bad` holds. -/
def frac (bad : Cube m → Prop) (z : Cube m) (H : Space m) : ℝ :=
  (cnt bad z H : ℝ) / 2 ^ dim H

lemma frac_shift (bad : Cube m → Prop) (z h : Cube m) (H : Space m) (hh : h ∈ H) :
    frac bad (z + h) H = frac bad z H := by
  unfold frac; rw [cnt_shift bad z h H hh]

lemma frac_param (bad : Cube m → Prop) [DecidablePred bad] (z : Cube m) (H : Space m)
    (L : Cube n →ₗ[ZMod 2] Cube m) (hL : Function.Injective L) (hr : LinearMap.range L = H) :
    frac bad z H = ((univ.filter fun y => bad (L y + z)).card : ℝ) / 2 ^ n := by
  unfold frac
  rw [cnt_param bad z H L hL hr]
  congr 2
  rw [← hr]
  show finrank (ZMod 2) (LinearMap.range L) = n
  rw [LinearMap.finrank_range_of_inj hL]
  simp

lemma frac_nonneg (bad : Cube m → Prop) (z : Cube m) (H : Space m) : 0 ≤ frac bad z H := by
  unfold frac; positivity

lemma frac_le_one (bad : Cube m → Prop) (z : Cube m) (H : Space m) : frac bad z H ≤ 1 := by
  rw [frac_param bad z H (inc H) (inc_inj H) (inc_range H), div_le_one (by positivity)]
  have := card_le_univ (univ.filter fun y => bad (inc H y + z))
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact_mod_cast this

/-- The intersected test of Lemma 20, with threshold `θ` and list `S`. -/
def Aux.meet (TA TB : Aux m) (θ : ℝ) (S : Finset (Cube m)) : Aux m :=
  ⟨TA.U ⊓ TB.U, fun z => frac (fun x => ¬ TA.acc x) z (perp (TA.U ⊓ TB.U)) < θ ∧
    frac (fun x => ¬ TB.acc x) z (perp (TA.U ⊓ TB.U)) < θ, S⟩

/-- The failure fraction of the first test on the fiber of the intersection equals its failure
fraction on the fiber of the second scope (the averaging identity of Lemma 21). -/
theorem frac_meet_left (A B : Space m) (bad : Cube m → Prop)
    (hbad : ∀ x y, x + y ∈ perp A → (bad x ↔ bad y)) (z : Cube m) :
    frac bad z (perp (A ⊓ B)) = frac bad z (perp B) := by
  obtain ⟨k, l, iQ, iP, hQ, hQr, hP, hJ, hJr⟩ := fiber_split A B
  rw [frac_param bad z _ _ hJ hJr, frac_param bad z _ _ hQ hQr]
  have e : (univ.filter fun y => bad (joint iQ iP y + z)) =
      univ.filter fun y : Cube (k + l) => bad (iQ (fstC y) + z) ∧ True := by
    ext y
    simp only [mem_filter, mem_univ, true_and, and_true]
    refine hbad _ _ ?_
    rw [joint_apply]
    have : iQ (fstC y) + iP (sndC y) + z + (iQ (fstC y) + z) = iP (sndC y) := by
      rw [add_comm (iQ (fstC y)) (iP (sndC y)), add_assoc, add_assoc, ← add_assoc z,
        add_comm z, add_assoc, ← add_assoc (iQ _), add_self_cube, zero_add, add_self_cube,
        add_zero]
    rw [this]; exact hP _
  rw [e, card_split (fun u => bad (iQ u + z)) (fun _ => True)]
  simp only [filter_true, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [pow_add]
  field_simp

/-- **Lemma 20 (intersection), nowhere-zero case.** -/
theorem intersection (g : Cube m → ℝ) {a M : ℝ} (ha : 10 ≤ a) (hM0 : 0 ≤ M)
    (hM : M ≤ (2 : ℝ) ^ a) (nz : ∀ x, g x ≠ 0)
    (cover : ∀ x, ∃ V : Cube m → ℝ, V x = 1 ∧ (∀ y, V y = 0 ∨ V y = 1) ∧ (sp (g * V) : ℝ) ≤ M)
    (TA TB : Aux m) (hA : TA.Valid g) (hB : TB.Valid g) (cA : (TA.S.card : ℝ) ≤ (2 : ℝ) ^ a)
    (cB : (TB.S.card : ℝ) ≤ (2 : ℝ) ^ a) :
    ∃ S : Finset (Cube m), (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * a) ∧
      (Aux.meet TA TB ((2 : ℝ) ^ (-(4 * a))) S).Valid g := by
  obtain ⟨k, l, iQ, iP, hQ, hQr, hP, hJ, hJr⟩ := fiber_split TA.U TB.U
  set J := joint iQ iP
  have hsurj := tr_surj J hJ
  set Zf : Cube m × Cube m → Cube m :=
    fun p => Function.surjInv hsurj (cat (tr iQ p.1) (tr iP p.2)) with hZf
  have hZ : ∀ p, tr iQ (Zf p) = tr iQ p.1 ∧ tr iP (Zf p) = tr iP p.2 := by
    intro p
    have e := Function.surjInv_eq hsurj (cat (tr iQ p.1) (tr iP p.2))
    rw [dot_joint] at e
    have e1 := congrArg fstC e
    have e2 := congrArg sndC e
    simp only [fstC_cat, sndC_cat] at e1 e2
    exact ⟨e1, e2⟩
  set S := (TB.S ×ˢ TA.S).image Zf with hS
  have hScard : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
    have h1 : S.card ≤ TB.S.card * TA.S.card := card_image_le.trans (card_product _ _).le
    have e2 : (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ a * (2 : ℝ) ^ a := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    calc (S.card : ℝ) ≤ (TB.S.card : ℝ) * TA.S.card := by exact_mod_cast h1
      _ ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ a := mul_le_mul cB cA (by positivity) (by positivity)
      _ = _ := e2.symm
  refine ⟨S, hScard, ?_, ?_⟩
  · -- acceptance depends only on the answer on the intersected scope
    intro x y h
    have e : y = x + (x + y) := by rw [← add_assoc, add_self_cube, zero_add]
    simp only [Aux.meet]
    rw [e, frac_shift _ x (x + y) (perp (TA.U ⊓ TB.U)) h,
      frac_shift _ x (x + y) (perp (TA.U ⊓ TB.U)) h]
  intro z hz
  simp only [Aux.meet] at hz
  obtain ⟨hzA, hzB⟩ := hz
  -- the label on the fiber, in product coordinates
  set G : Cube k → Cube l → ℝ := fun u v => g (J (cat u v) + z) with hG
  have hJc : ∀ u v, J (cat u v) = iQ u + iP v := fun u v => by
    rw [show J = joint iQ iP from rfl, joint_apply, fstC_cat, sndC_cat]
  set BX := univ.filter fun u => ¬ TA.acc (iQ u + z) with hBX
  set BY := univ.filter fun v => ¬ TB.acc (iP v + z) with hBY
  have hQB : ∀ u, iQ u ∈ perp TB.U := fun u => by rw [← hQr]; exact ⟨u, rfl⟩
  -- the bad rows and columns are few
  have cardX : (BX.card : ℝ) < (2 : ℝ) ^ (-(4 * a)) * 2 ^ k := by
    rw [frac_param _ z _ J hJ hJr] at hzA
    have e : (univ.filter fun y => ¬ TA.acc (J y + z)) =
        univ.filter fun y : Cube (k + l) => fstC y ∈ BX ∧ True := by
      ext y
      simp only [mem_filter, mem_univ, true_and, and_true, hBX]
      refine not_congr (hA.1 _ _ ?_)
      rw [show J y = iQ (fstC y) + iP (sndC y) from rfl]
      have : iQ (fstC y) + iP (sndC y) + z + (iQ (fstC y) + z) = iP (sndC y) := by
        rw [add_comm (iQ (fstC y)) (iP (sndC y))]
        rw [add_assoc, add_assoc, ← add_assoc z, add_comm z, add_assoc, ← add_assoc (iQ _),
          add_self_cube, zero_add, add_self_cube, add_zero]
      rw [this]; exact hP _
    rw [e, card_split (· ∈ BX) (fun _ => True)] at hzA
    simp only [filter_true, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      filter_mem_eq_inter, univ_inter] at hzA
    push_cast at hzA
    rw [pow_add, mul_div_mul_right _ _ (by positivity), div_lt_iff₀ (by positivity)] at hzA
    exact hzA
  have cardY : (BY.card : ℝ) < (2 : ℝ) ^ (-(4 * a)) * 2 ^ l := by
    rw [frac_param _ z _ J hJ hJr] at hzB
    have e : (univ.filter fun y => ¬ TB.acc (J y + z)) =
        univ.filter fun y : Cube (k + l) => True ∧ sndC y ∈ BY := by
      ext y
      simp only [mem_filter, mem_univ, true_and, hBY]
      refine not_congr (hB.1 _ _ ?_)
      rw [show J y = iQ (fstC y) + iP (sndC y) from rfl]
      have : iQ (fstC y) + iP (sndC y) + z + (iP (sndC y) + z) = iQ (fstC y) := by
        rw [add_assoc, add_assoc, ← add_assoc z, add_comm z, add_assoc, ← add_assoc (iP _),
          add_self_cube, zero_add, add_self_cube, add_zero]
      rw [this]; exact hQB _
    rw [e, card_split (fun _ => True) (· ∈ BY)] at hzB
    simp only [filter_true, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      filter_mem_eq_inter, univ_inter] at hzB
    push_cast at hzB
    rw [pow_add, mul_div_mul_left _ _ (by positivity),
      div_lt_iff₀ (by positivity)] at hzB
    exact hzB
  -- rows and columns
  have rows : ∀ u ∉ BX, ∀ ζ ∉ TA.S.image (tr iP), walsh (G u) ζ = 0 := by
    intro u hu ζ hζ
    have hacc : TA.acc (iQ u + z) := by simpa [hBX] using hu
    obtain ⟨c, hc⟩ := hA.2 _ hacc
    have e : G u = fun v => ∑ ξ ∈ TA.S, (c ξ * chi ξ (iQ u + z)) * chi (tr iP ξ) v := by
      funext v
      have hmem : J (cat u v) + z + (iQ u + z) ∈ perp TA.U := by
        rw [hJc]
        have : iQ u + iP v + z + (iQ u + z) = iP v := by
          rw [add_comm (iQ u) (iP v), add_assoc, add_assoc, ← add_assoc z, add_comm z,
            add_assoc, ← add_assoc (iQ u), add_self_cube, zero_add, add_self_cube, add_zero]
        rw [this]; exact hP v
      simp only [hG]
      rw [hc _ hmem]
      refine sum_congr rfl fun ξ _ => ?_
      rw [hJc, show iQ u + iP v + z = iP v + (iQ u + z) by abel, chi_affine]; ring
    rw [e]
    exact walsh_comb_eq_zero _ _ _ _ (fun ξ hξ => mem_image_of_mem _ hξ) ζ hζ
  have cols : ∀ v ∉ BY, ∀ ζ ∉ TB.S.image (tr iQ), walsh (fun u => G u v) ζ = 0 := by
    intro v hv ζ hζ
    have hacc : TB.acc (iP v + z) := by simpa [hBY] using hv
    obtain ⟨c, hc⟩ := hB.2 _ hacc
    have e : (fun u => G u v) = fun u => ∑ ξ ∈ TB.S, (c ξ * chi ξ (iP v + z)) * chi (tr iQ ξ) u := by
      funext u
      have hmem : J (cat u v) + z + (iP v + z) ∈ perp TB.U := by
        rw [hJc]
        have : iQ u + iP v + z + (iP v + z) = iQ u := by
          rw [add_assoc, add_assoc, ← add_assoc z, add_comm z, add_assoc, ← add_assoc (iP v),
            add_self_cube, zero_add, add_self_cube, add_zero]
        rw [this]; exact hQB u
      simp only [hG]
      rw [hc _ hmem]
      refine sum_congr rfl fun ξ _ => ?_
      rw [hJc, show iQ u + iP v + z = iQ u + (iP v + z) by abel, chi_affine]; ring
    rw [e]
    exact walsh_comb_eq_zero _ _ _ _ (fun ξ hξ => mem_image_of_mem _ hξ) ζ hζ
  have coverG : ∀ y : Cube (k + l), ∃ V : Cube (k + l) → ℝ, V y = 1 ∧
      (∀ y', V y' = 0 ∨ V y' = 1) ∧ (sp (fun y' => G (fstC y') (sndC y') * V y') : ℝ) ≤ M := by
    intro y
    obtain ⟨V, hV1, hV01, hVsp⟩ := cover (J y + z)
    refine ⟨fun y' => V (J y' + z), hV1, fun y' => hV01 _, ?_⟩
    have e : (fun y' => G (fstC y') (sndC y') * V (J y' + z)) =
        fun y' => (g * V) (J y' + z) := by
      funext y'; simp only [hG, cat_split, Pi.mul_apply]
    rw [e]
    exact (by exact_mod_cast sp_affine (g * V) J z : (sp (fun y' => (g * V) (J y' + z)) : ℝ) ≤
      sp (g * V)).trans hVsp
  obtain ⟨c, hc⟩ := core G (TA.S.image (tr iP)) (TB.S.image (tr iQ)) BX BY ha hM0 hM
    ((by exact_mod_cast card_image_le : ((TA.S.image (tr iP)).card : ℝ) ≤ TA.S.card).trans cA)
    ((by exact_mod_cast card_image_le : ((TB.S.image (tr iQ)).card : ℝ) ≤ TB.S.card).trans cB)
    cardX cardY rows cols (fun u v => nz _) coverG
  -- back to frequencies of the current domain
  set preB : Cube k → Cube m := Function.invFunOn (tr iQ) (TB.S : Set (Cube m))
  set preA : Cube l → Cube m := Function.invFunOn (tr iP) (TA.S : Set (Cube m))
  set Ψ : Cube k × Cube l → Cube m := fun p => Zf (preB p.1, preA p.2)
  have hΨ : ∀ p ∈ (TB.S.image (tr iQ)) ×ˢ (TA.S.image (tr iP)), Ψ p ∈ S ∧
      ∀ w, chi p.1 (fstC w) * chi p.2 (sndC w) = chi (Ψ p) z * chi (Ψ p) (J w + z) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have ex1 : ∃ a ∈ (TB.S : Set (Cube m)), tr iQ a = p.1 := by
      obtain ⟨a, ha, e⟩ := mem_image.mp h1; exact ⟨a, ha, e⟩
    have ex2 : ∃ a ∈ (TA.S : Set (Cube m)), tr iP a = p.2 := by
      obtain ⟨a, ha, e⟩ := mem_image.mp h2; exact ⟨a, ha, e⟩
    have m1 := Function.invFunOn_mem ex1
    have m2 := Function.invFunOn_mem ex2
    have e1 := Function.invFunOn_eq ex1
    have e2 := Function.invFunOn_eq ex2
    refine ⟨mem_image.mpr ⟨(preB p.1, preA p.2), mem_product.mpr ⟨m1, m2⟩, rfl⟩, fun w => ?_⟩
    rw [chi_affine J z, dot_joint, chi_cat, (hZ _).1, (hZ _).2]
    simp only
    rw [show tr iQ (preB p.1) = p.1 from e1, show tr iP (preA p.2) = p.2 from e2,
      ← mul_assoc, chi_mul_self, one_mul]
  obtain ⟨c', hc'⟩ := comb_reindex ((TB.S.image (tr iQ)) ×ˢ (TA.S.image (tr iP)))
    (fun p => c p.1 p.2 * chi (Ψ p) z) Ψ S (fun p hp => (hΨ p hp).1)
  refine ⟨c', fun y hy => ?_⟩
  have hyr : y + z ∈ LinearMap.range J := by rw [show J = joint iQ iP from rfl, hJr]; exact hy
  obtain ⟨w, hw⟩ := hyr
  have hy' : y = J w + z := by rw [hw, add_assoc, add_self_cube, add_zero]
  rw [hy']
  show g (J w + z) = ∑ ξ ∈ S, c' ξ * chi ξ (J w + z)
  rw [← hc']
  have hg : g (J w + z) = G (fstC w) (sndC w) := by simp only [hG, cat_split]
  rw [hg, hc, sum_product]
  refine sum_congr rfl fun η hη => sum_congr rfl fun η' hη' => ?_
  rw [(hΨ (η, η') (mem_product.mpr ⟨hη, hη'⟩)).2 w]
  ring

end

end AffineCoverRank.Flats
