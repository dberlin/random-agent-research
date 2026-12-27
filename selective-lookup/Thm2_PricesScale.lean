module

public import Thm2_Wires4

@[expose] public section

namespace SelectiveLookup.Thm2.Prices

open Finset Filter
open scoped Classical NNReal

noncomputable section

theorem exists_ranking (n : ℕ) (f : ℕ → ℝ≥0) :
    ∃ (g : ℕ → ℝ≥0) (rk : ℕ → ℕ), Antitone g ∧ Set.InjOn rk (range n : Finset ℕ) ∧
      (∀ i < n, f i = g (rk i)) ∧
      ∑ p ∈ range n, g p = ∑ i ∈ range n, f i ∧ ∀ p, n ≤ p → g p = 0 := by
  obtain ⟨f', hf'⟩ : ∃ f' : Fin n → ℝ≥0, ∀ i, f' i = f i := ⟨fun i => f i, fun _ => rfl⟩
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (f' ∘ σ) :=
    ⟨_, Tuple.monotone_sort f'⟩
  refine ⟨fun p => if h : p < n then f' (σ (Fin.rev ⟨p, h⟩)) else 0,
    fun i => if h : i < n then ((Fin.rev (σ.symm ⟨i, h⟩) : Fin n) : ℕ) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p p' hpp
    by_cases h' : p' < n
    · have h : p < n := lt_of_le_of_lt hpp h'
      simp only [h, h', ↓reduceDIte]
      apply hmono
      rw [Fin.rev_le_rev]
      exact hpp
    · simp only [h', ↓reduceDIte]
      exact zero_le
  · intro i hi i' hi' heq
    have h := Finset.mem_range.1 hi
    have h' := Finset.mem_range.1 hi'
    simp only [h, h', ↓reduceDIte] at heq
    have e1 := Fin.rev_injective (Fin.ext heq)
    have e2 := σ.symm.injective e1
    exact congrArg Fin.val e2
  · intro i hi
    have hlt : ((Fin.rev (σ.symm ⟨i, hi⟩) : Fin n) : ℕ) < n := Fin.is_lt _
    simp only [hi, hlt, ↓reduceDIte, Fin.eta, Fin.rev_rev, Equiv.apply_symm_apply]
    exact (hf' ⟨i, hi⟩).symm
  · rw [← Fin.sum_univ_eq_sum_range
      (fun p => if h : p < n then f' (σ (Fin.rev ⟨p, h⟩)) else 0) n,
      ← Fin.sum_univ_eq_sum_range f n]
    have hpt : ∀ p : Fin n,
        (if h : (p : ℕ) < n then f' (σ (Fin.rev ⟨p, h⟩)) else 0) = f' (σ (Fin.rev p)) := by
      intro p
      simp only [p.2, ↓reduceDIte, Fin.eta]
    simp only [hpt, ← hf']
    exact Fintype.sum_equiv (Fin.revPerm.trans σ) _ _ (fun p => rfl)
  · intro p hp
    simp only [not_lt.2 hp, ↓reduceDIte]

/-- Cauchy condensation for a nonincreasing sequence that vanishes from `n` on. -/
theorem condensed (g : ℕ → ℝ≥0) (n : ℕ) (hanti : Antitone g) (hzero : ∀ p, n ≤ p → g p = 0)
    (j₀ j₁ : ℕ) (hj : 1 ≤ j₀) :
    ∑ j ∈ Icc j₀ j₁, 2 ^ j * g (2 ^ j) ≤ 2 * ∑ p ∈ range n, g p := by
  have h1 := Finset.sum_condensed_le' (f := g) (fun m n _ hmn => hanti hmn) j₁
  have h2 : ∑ k ∈ Ico 2 (2 ^ j₁ + 1), g k ≤ ∑ p ∈ range n, g p := by
    calc ∑ k ∈ Ico 2 (2 ^ j₁ + 1), g k ≤ ∑ k ∈ range (max n (2 ^ j₁ + 1)), g k :=
          Finset.sum_le_sum_of_subset (fun x hx => by
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_range]
            exact lt_of_lt_of_le hx.2 (le_max_right _ _))
      _ = ∑ p ∈ range n, g p :=
          (Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _))
            (fun x _ hx => hzero x (by simpa using hx))).symm
  have e := Finset.sum_Ico_add' (fun x => 2 ^ x * g (2 ^ x)) 0 j₁ 1
  have h3 : ∑ j ∈ Icc j₀ j₁, 2 ^ j * g (2 ^ j) ≤
      ∑ k ∈ range j₁, 2 ^ (k + 1) * g (2 ^ (k + 1)) := by
    rw [Finset.range_eq_Ico]
    refine le_trans ?_ e.symm.le
    exact Finset.sum_le_sum_of_subset (fun x hx => by
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ico]
      omega)
  have h4 : ∑ k ∈ range j₁, 2 ^ (k + 1) * g (2 ^ (k + 1)) =
      2 * ∑ k ∈ range j₁, 2 ^ k • g (2 ^ (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring
  exact h3.trans (h4.le.trans (mul_le_mul_of_nonneg_left (h1.trans h2) zero_le))

def dT (f : ℕ → ℝ≥0) (rk : ℕ → ℕ) (j : ℕ) : Option ℕ → ℝ
  | some i => if 2 ^ j ≤ rk i then (f i : ℝ) else 0
  | none => 0

theorem dT_nonneg (f : ℕ → ℝ≥0) (rk : ℕ → ℕ) (j : ℕ) (o : Option ℕ) : 0 ≤ dT f rk j o := by
  cases o with
  | none => exact le_rfl
  | some i =>
    show 0 ≤ (if 2 ^ j ≤ rk i then (f i : ℝ) else 0)
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl

theorem exists_scale {E : Type*} (Ws : Finset E) (n : ℕ) (a : E → ℝ≥0) (f : ℕ → ℝ≥0) (dest : E → Option ℕ)
    (hdest : ∀ e i, dest e = some i → i < n) (j₀ j₁ : ℕ) (hj : 1 ≤ j₀) (hjj : j₀ ≤ j₁)
    (κ₁ : ℝ) (hκ : 0 ≤ κ₁) :
    ∃ rk : ℕ → ℕ, Set.InjOn rk (range n : Finset ℕ) ∧ ∃ j ∈ Icc j₀ j₁,
      ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e))) ≤
        2 / ((j₁ - j₀ + 1 : ℕ) : ℝ) * (κ₁ * (∑ e ∈ Ws, (a e : ℝ)) * 2 ^ (j₁ + 1) + (Ws.card : ℝ) * (
          4 * Real.log (1 + 4 * κ₁ * ((∑ i ∈ range n, f i : ℝ≥0) : ℝ) /
            ((j₁ - j₀ + 1 : ℕ) : ℝ)))) := by
  obtain ⟨g, rk, hanti, hinj, hfg, hsum, hzero⟩ := exists_ranking n f
  refine ⟨rk, hinj, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = j₁ - j₀ + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, R = ∑ i ∈ range n, f i := ⟨_, rfl⟩
  rw [← hJ, ← hR]
  have hJpos : 0 < J := by omega
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hTcard : (Icc j₀ j₁).card = J := by
    rw [Nat.card_Icc]
    omega
  have hcond : ∑ j ∈ Icc j₀ j₁, 2 ^ j * g (2 ^ j) ≤ 2 * R := by
    rw [hR, ← hsum]
    exact condensed g n hanti hzero j₀ j₁ hj
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ,
      G = (Icc j₀ j₁).filter fun j => 2 ^ j * g (2 ^ j) * J ≤ 4 * R := ⟨_, rfl⟩
  have hGcard : J ≤ 2 * G.card := by
    obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset ℕ,
        Bd = (Icc j₀ j₁).filter fun j => ¬ (2 ^ j * g (2 ^ j) * J ≤ 4 * R) := ⟨_, rfl⟩
    have hsplit : G.card + Bd.card = J := by
      rw [← hTcard, hG, hBd]
      exact Finset.card_filter_add_card_filter_not _
    by_contra hcon
    have h2 : J < 2 * Bd.card := by omega
    have hne : Bd.Nonempty := Finset.card_pos.1 (by omega)
    have hbad : (Bd.card : ℝ≥0) * (4 * R) < ∑ j ∈ Bd, 2 ^ j * g (2 ^ j) * J := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj => ?_
      rw [hBd] at hj
      exact not_le.1 (Finset.mem_filter.1 hj).2
    have hle : ∑ j ∈ Bd, 2 ^ j * g (2 ^ j) * J ≤ 2 * R * J := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum_of_subset ?_) hcond) (zero_le)
      rw [hBd]
      exact Finset.filter_subset _ _
    have h2' : (J : ℝ≥0) ≤ 2 * Bd.card := by exact_mod_cast h2.le
    exact (not_le.2 (hbad.trans_le hle)) (by
      calc 2 * R * J ≤ 2 * R * (2 * Bd.card) := mul_le_mul_of_nonneg_left h2' (zero_le)
        _ = _ := by ring)
  have hGne : G.Nonempty := Finset.card_pos.1 (by omega)
  have hGT : ∀ j ∈ G, j ∈ Icc j₀ j₁ := fun j hjG => by
    rw [hG] at hjG
    exact (Finset.mem_filter.1 hjG).1
  have hX : (0 : ℝ) ≤ 4 * κ₁ * (R : ℝ) / (J : ℝ) := by positivity
  have hlogX : 0 ≤ Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hpair : ∀ e ∈ Ws, ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e))) ≤
      κ₁ * (a e : ℝ) * 2 ^ (j₁ + 1) + 4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ)) := by
    intro e _
    have h1 : ∀ j ∈ G, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e))) ≤
        min 1 (κ₁ * 2 ^ j * (a e : ℝ)) + min 1 (κ₁ * 2 ^ j * dT f rk j (dest e)) := fun j _ => by
      rw [mul_add]
      exact min_add_le _ _ (by positivity) (mul_nonneg (by positivity) (dT_nonneg _ _ _ _))
    have h2 : ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (a e : ℝ)) ≤ κ₁ * (a e : ℝ) * 2 ^ (j₁ + 1) := by
      calc ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (a e : ℝ)) ≤ ∑ j ∈ G, κ₁ * 2 ^ j * (a e : ℝ) :=
            Finset.sum_le_sum fun j _ => min_le_right _ _
        _ = κ₁ * (a e : ℝ) * ∑ j ∈ G, (2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ κ₁ * (a e : ℝ) * 2 ^ (j₁ + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := Nat.geomSum_lt (m := 2) (n := j₁ + 1) (s := G) le_rfl (fun k hk => by
              have := Finset.mem_Icc.1 (hGT k hk)
              omega)
            exact_mod_cast this.le
    have h3 : ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * dT f rk j (dest e)) ≤
        4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ)) := by
      cases hd : dest e with
      | none =>
        simp only [dT, mul_zero]
        rw [Finset.sum_const, min_eq_right zero_le_one, smul_zero]
        positivity
      | some i =>
        have hi := hdest e i hd
        have hterm : ∀ j ∈ G, min 1 (κ₁ * 2 ^ j * dT f rk j (some i)) =
            if 2 ^ j ≤ rk i then min 1 (κ₁ * f i * 2 ^ j) else 0 := by
          intro j _
          show min 1 (κ₁ * 2 ^ j * (if 2 ^ j ≤ rk i then (f i : ℝ) else 0)) = _
          split_ifs with h
          · congr 1
            ring
          · rw [mul_zero, min_eq_right zero_le_one]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        apply sum_min_le (κ₁ * f i) _ (by positivity) hX
        intro j hj
        obtain ⟨hjG, hjr⟩ := Finset.mem_filter.1 hj
        rw [hG] at hjG
        have hgood := (Finset.mem_filter.1 hjG).2
        have hle : f i ≤ g (2 ^ j) := by
          rw [hfg i hi]
          exact hanti hjr
        have hnat : (2 : ℝ≥0) ^ j * f i * J ≤ 4 * R :=
          le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (zero_le)) (zero_le)) hgood
        have hreal : (2 : ℝ) ^ j * f i * J ≤ 4 * R := by exact_mod_cast hnat
        rw [le_div_iff₀ hJR]
        nlinarith [mul_le_mul_of_nonneg_left hreal hκ]
    calc ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e)))
        ≤ ∑ j ∈ G, (min 1 (κ₁ * 2 ^ j * (a e : ℝ)) + min 1 (κ₁ * 2 ^ j * dT f rk j (dest e))) :=
          Finset.sum_le_sum h1
      _ = ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (a e : ℝ)) + ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * dT f rk j (dest e)) :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add h2 h3
  obtain ⟨Tot, hTot⟩ : ∃ Tot : ℝ, Tot = κ₁ * (∑ e ∈ Ws, (a e : ℝ)) * 2 ^ (j₁ + 1) + (Ws.card : ℝ) * (
      4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ))) := ⟨_, rfl⟩
  rw [← hTot]
  have hTot0 : 0 ≤ Tot := by
    rw [hTot]
    positivity
  have htot : ∑ j ∈ G, ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e))) ≤ Tot := by
    rw [Finset.sum_comm]
    calc ∑ e ∈ Ws, ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e)))
        ≤ ∑ e ∈ Ws, (κ₁ * (a e : ℝ) * 2 ^ (j₁ + 1) + 4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ))) :=
          Finset.sum_le_sum hpair
      _ = Tot := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, hTot]
  have hGR : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 hGne
  obtain ⟨j, hjG, hjle⟩ := Finset.exists_le_of_sum_le hGne
    (f := fun j => ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * ((a e : ℝ) + dT f rk j (dest e))))
    (g := fun _ => Tot / G.card) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hGR.ne']
      exact htot)
  refine ⟨j, hGT j hjG, hjle.trans ?_⟩
  have hGJ : (J : ℝ) ≤ 2 * G.card := by exact_mod_cast hGcard
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hGR hJR]
  nlinarith

end
end SelectiveLookup.Thm2.Prices

#print axioms SelectiveLookup.Thm2.Prices.exists_scale
