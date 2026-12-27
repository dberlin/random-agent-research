module

public import Mathlib

/-!
# Theorem 2, depth four: the choice of the scale

Paper, "Depth four: a tradeoff in the reach price". Order the gates of `U` by
nonincreasing reach cost and use the first `2 ^ j` as hubs. Summing the clipped
prices over the good dyadic scales costs each wire a common term and
`O(ln (1 + R / J))` for its reach term. No circuits appear here.

* `exists_ranking`: sorting the degrees.
* `condensed`: `∑_j 2^j g(2^j) ≤ 2 ∑ g` for nonincreasing `g`.
* `sum_min_le`: the clipped geometric sum.
* `exists_scale`: some scale has small total price.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

namespace Thm2

/-- Sorting: `rk i` is the rank of gate `i` from the top and `g p` is the degree
of the gate of rank `p`. -/
theorem exists_ranking (n : ℕ) (f : ℕ → ℕ) :
    ∃ (g rk : ℕ → ℕ), Antitone g ∧ Set.InjOn rk (range n : Finset ℕ) ∧
      (∀ i < n, f i = g (rk i)) ∧
      ∑ p ∈ range n, g p = ∑ i ∈ range n, f i ∧ ∀ p, n ≤ p → g p = 0 := by
  obtain ⟨f', hf'⟩ : ∃ f' : Fin n → ℕ, ∀ i, f' i = f i := ⟨fun i => f i, fun _ => rfl⟩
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
      exact Nat.zero_le _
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
theorem condensed (g : ℕ → ℕ) (n : ℕ) (hanti : Antitone g) (hzero : ∀ p, n ≤ p → g p = 0)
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
    rw [smul_eq_mul, pow_succ]
    ring
  omega

theorem min_one_le (x : ℝ) (hx : 0 ≤ x) :
    min 1 x ≤ 4 * (Real.log (1 + x) - Real.log (1 + x / 2)) := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 + x / 2 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne', inv_div] at h
  have e : 1 - (1 + x / 2) / (1 + x) = x / 2 / (1 + x) := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  rw [e] at h
  have h3 : min 1 x ≤ 2 * x / (1 + x) := by
    rw [le_div_iff₀ h1]
    rcases le_total 1 x with h' | h'
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right h']
      nlinarith
  have e2 : 2 * x / (1 + x) = 4 * (x / 2 / (1 + x)) := by ring
  linarith

theorem min_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]
    have h1 := min_le_left 1 (x + y)
    have h2 : 0 ≤ min 1 y := le_min zero_le_one hy
    linarith
  · rw [min_eq_right h]
    rcases le_total 1 y with h' | h'
    · rw [min_eq_left h']
      have h1 := min_le_left 1 (x + y)
      linarith
    · rw [min_eq_right h']
      exact min_le_right _ _

/-- A clipped geometric sum with ratio two whose terms stay below `X`. -/
theorem sum_min_le (x0 X : ℝ) (hx0 : 0 ≤ x0) (hX : 0 ≤ X) (S : Finset ℕ)
    (hS : ∀ j ∈ S, x0 * 2 ^ j ≤ X) :
    ∑ j ∈ S, min 1 (x0 * 2 ^ j) ≤ 4 * Real.log (1 + X) := by
  have hlogX : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = Real.log (1 + x0 * 2 ^ j / 2) :=
    ⟨_, fun _ => rfl⟩
  have hterm : ∀ j, min 1 (x0 * 2 ^ j) ≤ 4 * (F (j + 1) - F j) := by
    intro j
    have h := min_one_le (x0 * 2 ^ j) (by positivity)
    have e : x0 * 2 ^ (j + 1) / 2 = x0 * 2 ^ j := by
      rw [pow_succ]
      ring
    rw [hF, hF, e]
    exact h
  have hnn : ∀ j, 0 ≤ 4 * (F (j + 1) - F j) := fun j =>
    le_trans (le_min zero_le_one (by positivity)) (hterm j)
  calc ∑ j ∈ S, min 1 (x0 * 2 ^ j) ≤ ∑ j ∈ S, 4 * (F (j + 1) - F j) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ range (S.max' hne + 1), 4 * (F (j + 1) - F j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' S j hj)))
          (fun j _ _ => hnn j)
    _ = 4 * (F (S.max' hne + 1) - F 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 4 * Real.log (1 + X) := by
        have h0 : 0 ≤ F 0 := by
          rw [hF]
          exact Real.log_nonneg (by simp only [pow_zero, mul_one]; linarith)
        have h1 : F (S.max' hne + 1) ≤ Real.log (1 + X) := by
          have e : x0 * 2 ^ (S.max' hne + 1) / 2 = x0 * 2 ^ (S.max' hne) := by
            rw [pow_succ]
            ring
          rw [hF, e]
          exact Real.log_le_log (by positivity) (by linarith [hS _ (Finset.max'_mem S hne)])
        linarith

/-- The reach term of a wire with destination `dest` at scale `j`: the degree of
the destination when it is not among the `2 ^ j` hubs. -/
def dT (f rk : ℕ → ℕ) (j : ℕ) : Option ℕ → ℝ
  | some i => if 2 ^ j ≤ rk i then (f i : ℝ) else 0
  | none => 0

theorem dT_nonneg (f rk : ℕ → ℕ) (j : ℕ) (o : Option ℕ) : 0 ≤ dT f rk j o := by
  cases o with
  | none => exact le_rfl
  | some i =>
    show 0 ≤ (if 2 ^ j ≤ rk i then (f i : ℝ) else 0)
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

/-- **The choice of the scale.** There is a ranking of the gates such that at
some dyadic scale `2 ^ j`, `j₀ ≤ j ≤ j₁`, the clipped prices
`min 1 (κ₁ 2^j (1 + reach term))` have small total. -/
theorem exists_scale {E : Type*} (Ws : Finset E) (n : ℕ) (f : ℕ → ℕ) (dest : E → Option ℕ)
    (hdest : ∀ e i, dest e = some i → i < n) (j₀ j₁ : ℕ) (hj : 1 ≤ j₀) (hjj : j₀ ≤ j₁)
    (κ₁ : ℝ) (hκ : 0 ≤ κ₁) :
    ∃ rk : ℕ → ℕ, Set.InjOn rk (range n : Finset ℕ) ∧ ∃ j ∈ Icc j₀ j₁,
      ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e))) ≤
        2 / ((j₁ - j₀ + 1 : ℕ) : ℝ) * ((Ws.card : ℝ) * (κ₁ * 2 ^ (j₁ + 1) +
          4 * Real.log (1 + 4 * κ₁ * ((∑ i ∈ range n, f i : ℕ) : ℝ) /
            ((j₁ - j₀ + 1 : ℕ) : ℝ)))) := by
  obtain ⟨g, rk, hanti, hinj, hfg, hsum, hzero⟩ := exists_ranking n f
  refine ⟨rk, hinj, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = j₁ - j₀ + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∑ i ∈ range n, f i := ⟨_, rfl⟩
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
    have hbad : Bd.card * (4 * R + 1) ≤ ∑ j ∈ Bd, 2 ^ j * g (2 ^ j) * J := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hBd] at hj
      have := (Finset.mem_filter.1 hj).2
      rw [one_mul]
      exact Nat.succ_le_of_lt (not_le.1 this)
    have hle : ∑ j ∈ Bd, 2 ^ j * g (2 ^ j) * J ≤ 2 * R * J := by
      rw [← Finset.sum_mul]
      refine Nat.mul_le_mul_right _ (le_trans (Finset.sum_le_sum_of_subset ?_) hcond)
      rw [hBd]
      exact Finset.filter_subset _ _
    by_contra hcon
    have h2 : J + 1 ≤ 2 * Bd.card := by omega
    have h3 := hbad.trans hle
    nlinarith [Nat.mul_le_mul h2 (le_refl (4 * R + 1))]
  have hGne : G.Nonempty := Finset.card_pos.1 (by omega)
  have hGT : ∀ j ∈ G, j ∈ Icc j₀ j₁ := fun j hjG => by
    rw [hG] at hjG
    exact (Finset.mem_filter.1 hjG).1
  have hX : (0 : ℝ) ≤ 4 * κ₁ * (R : ℝ) / (J : ℝ) := by positivity
  have hlogX : 0 ≤ Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hpair : ∀ e ∈ Ws, ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e))) ≤
      κ₁ * 2 ^ (j₁ + 1) + 4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ)) := by
    intro e _
    have h1 : ∀ j ∈ G, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e))) ≤
        min 1 (κ₁ * 2 ^ j) + min 1 (κ₁ * 2 ^ j * dT f rk j (dest e)) := fun j _ => by
      rw [mul_add, mul_one]
      exact min_add_le _ _ (by positivity) (mul_nonneg (by positivity) (dT_nonneg _ _ _ _))
    have h2 : ∑ j ∈ G, min 1 (κ₁ * 2 ^ j) ≤ κ₁ * 2 ^ (j₁ + 1) := by
      calc ∑ j ∈ G, min 1 (κ₁ * 2 ^ j) ≤ ∑ j ∈ G, κ₁ * 2 ^ j :=
            Finset.sum_le_sum fun j _ => min_le_right _ _
        _ = κ₁ * ∑ j ∈ G, (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ κ₁ * 2 ^ (j₁ + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hκ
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
        have hnat : 2 ^ j * f i * J ≤ 4 * R :=
          le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) hgood
        have hreal : (2 : ℝ) ^ j * f i * J ≤ 4 * R := by exact_mod_cast hnat
        rw [le_div_iff₀ hJR]
        nlinarith [mul_le_mul_of_nonneg_left hreal hκ]
    calc ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e)))
        ≤ ∑ j ∈ G, (min 1 (κ₁ * 2 ^ j) + min 1 (κ₁ * 2 ^ j * dT f rk j (dest e))) :=
          Finset.sum_le_sum h1
      _ = ∑ j ∈ G, min 1 (κ₁ * 2 ^ j) + ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * dT f rk j (dest e)) :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add h2 h3
  obtain ⟨Tot, hTot⟩ : ∃ Tot : ℝ, Tot = (Ws.card : ℝ) * (κ₁ * 2 ^ (j₁ + 1) +
      4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ))) := ⟨_, rfl⟩
  rw [← hTot]
  have hTot0 : 0 ≤ Tot := by
    rw [hTot]
    positivity
  have htot : ∑ j ∈ G, ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e))) ≤ Tot := by
    rw [Finset.sum_comm]
    calc ∑ e ∈ Ws, ∑ j ∈ G, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e)))
        ≤ ∑ _e ∈ Ws, (κ₁ * 2 ^ (j₁ + 1) + 4 * Real.log (1 + 4 * κ₁ * (R : ℝ) / (J : ℝ))) :=
          Finset.sum_le_sum hpair
      _ = Tot := by rw [Finset.sum_const, nsmul_eq_mul, hTot]
  have hGR : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 hGne
  obtain ⟨j, hjG, hjle⟩ := Finset.exists_le_of_sum_le hGne
    (f := fun j => ∑ e ∈ Ws, min 1 (κ₁ * 2 ^ j * (1 + dT f rk j (dest e))))
    (g := fun _ => Tot / G.card) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hGR.ne']
      exact htot)
  refine ⟨j, hGT j hjG, hjle.trans ?_⟩
  have hGJ : (J : ℝ) ≤ 2 * G.card := by exact_mod_cast hGcard
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hGR hJR]
  nlinarith

end Thm2

end SelectiveLookup
