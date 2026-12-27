module

public import AffineMem.Theorem2
public import AffineMem.EntRV

/-! # Mixtures of the full space and the zero space

For a source whose last two blocks determine one another, and budgets vanishing except at the last
cut, we bound `Φ` at the mixture `p·δ_C + (1-p)·δ_0`: only the cut set of all cuts, and the same
without the last cut, matter. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Mix

variable {n : ℕ} {κ : Fin (n + 2) → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (C : Submodule (ZMod 2) (Blocks κ))

omit [∀ i, DecidableEq (κ i)] in
theorem finrank_blkB (B : Finset (Fin (n + 2))) :
    finrank (ZMod 2) (∀ i : B, κ i → ZMod 2) = ∑ i ∈ B, Fintype.card (κ i) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card]
  exact Finset.sum_coe_sort B (fun i => Fintype.card (κ i))

omit [∀ i, DecidableEq (κ i)] in
theorem rankB_le_card (B : Finset (Fin (n + 2))) :
    rankB B C ≤ ∑ i ∈ B, Fintype.card (κ i) := by
  rw [← finrank_blkB]
  exact Submodule.finrank_le _

omit [∀ i, DecidableEq (κ i)] in
/-- A block determined by another one adds no rank. -/
theorem rankB_erase_le (ψ : Blk κ (Fin.last n).castSucc → Blk κ (Fin.last (n + 1)))
    (hd : ∀ y ∈ C, y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc))
    {B : Finset (Fin (n + 2))} (ha : (Fin.last n).castSucc ∈ B) :
    rankB B C ≤ ∑ i ∈ B, if i = Fin.last (n + 1) then 0 else Fintype.card (κ i) := by
  have h1 : rankB B C ≤ rankB (B.erase (Fin.last (n + 1))) C := by
    have e1 := grp_finrank_map_add_inf_ker (projB κ B) C
    have e2 := grp_finrank_map_add_inf_ker (projB κ (B.erase (Fin.last (n + 1)))) C
    have h : C ⊓ LinearMap.ker (projB κ (B.erase (Fin.last (n + 1)))) ≤
        C ⊓ LinearMap.ker (projB κ B) := by
      rintro y ⟨hy, hk⟩
      refine ⟨hy, ?_⟩
      have hk' : ∀ i ∈ B.erase (Fin.last (n + 1)), y i = 0 := fun i hi =>
        congrFun (LinearMap.mem_ker.1 hk) ⟨i, hi⟩
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      change y i = 0
      by_cases hi : (i : Fin (n + 2)) = Fin.last (n + 1)
      · rw [hi, hd y hy, hk' _ (mem_erase.2 ⟨Fin.castSucc_ne_last _, ha⟩)]
        exact (hd 0 C.zero_mem).symm
      · exact hk' _ (mem_erase.2 ⟨hi, i.2⟩)
    have := Submodule.finrank_mono h
    unfold rankB
    omega
  refine (h1.trans (rankB_le_card C _)).trans (le_of_eq ?_)
  rw [← Finset.sum_erase B (a := Fin.last (n + 1)) (by simp)]
  exact Finset.sum_congr rfl fun i hi => (ite_eq_right (ne_of_mem_erase hi)).symm

theorem sum_over_parts (J : Finset ℕ) (c : Fin (n + 2) → ℕ) :
    ∑ B ∈ parts (n + 2) J, ∑ i ∈ B, c i = ∑ i, c i := by
  rw [← biUnion_parts (s := n + 2) (J := J), Finset.sum_biUnion parts_pairwiseDisjoint]
  rfl

omit [∀ i, DecidableEq (κ i)] in
theorem gapJ_le_total (J : Finset ℕ) :
    gapJ J C ≤ (∑ i, Fintype.card (κ i) : ℕ) - finrank (ZMod 2) C := by
  unfold gapJ
  rw [← sum_over_parts J]
  have : ∑ B ∈ parts (n + 2) J, rankB B C ≤
      ∑ B ∈ parts (n + 2) J, ∑ i ∈ B, Fintype.card (κ i) :=
    Finset.sum_le_sum fun B _ => rankB_le_card C B
  have h : ((∑ B ∈ parts (n + 2) J, rankB B C : ℕ) : ℤ) ≤
      (∑ B ∈ parts (n + 2) J, ∑ i ∈ B, Fintype.card (κ i) : ℕ) := by exact_mod_cast this
  rw [Nat.cast_sum] at h
  linarith

omit [∀ i, DecidableEq (κ i)] in
theorem gapJ_le_uncut (ψ : Blk κ (Fin.last n).castSucc → Blk κ (Fin.last (n + 1)))
    (hd : ∀ y ∈ C, y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc))
    {J : Finset ℕ} (hJ : n + 1 ∉ J) :
    gapJ J C ≤ (∑ i, Fintype.card (κ i) : ℕ) - Fintype.card (κ (Fin.last (n + 1))) -
      finrank (ZMod 2) C := by
  have key : ∀ B ∈ parts (n + 2) J,
      rankB B C ≤ ∑ i ∈ B, if i = Fin.last (n + 1) then 0 else Fintype.card (κ i) := by
    intro B hB
    by_cases hb : Fin.last (n + 1) ∈ B
    · refine rankB_erase_le C ψ hd ?_
      rw [eq_part_of_mem_parts hB hb, mem_part_iff]
      intro j hj
      have : j ≠ n + 1 := fun h => hJ (h ▸ hj)
      simp only [Fin.val_last, Fin.val_castSucc]
      omega
    · refine (rankB_le_card C B).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      have hne : i ≠ Fin.last (n + 1) := by rintro rfl; exact hb hi
      rw [ite_eq_right hne]
  have h1 := Finset.sum_le_sum key
  rw [sum_over_parts J (fun i => if i = Fin.last (n + 1) then 0 else Fintype.card (κ i))] at h1
  have h2 : (∑ i, if i = Fin.last (n + 1) then 0 else Fintype.card (κ i)) +
      Fintype.card (κ (Fin.last (n + 1))) = ∑ i, Fintype.card (κ i) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => Fintype.card (κ i))]
    simp [Fin.castSucc_ne_last]
  unfold gapJ
  have h3 : ((∑ B ∈ parts (n + 2) J, rankB B C : ℕ) : ℤ) ≤
      (∑ i, if i = Fin.last (n + 1) then 0 else Fintype.card (κ i) : ℕ) := by exact_mod_cast h1
  rw [Nat.cast_sum] at h3
  have h4 : ((∑ i, if i = Fin.last (n + 1) then 0 else Fintype.card (κ i) : ℕ) : ℤ) +
      Fintype.card (κ (Fin.last (n + 1))) = (∑ i, Fintype.card (κ i) : ℕ) := by exact_mod_cast h2
  linarith

open Classical in
/-- The mixture `p·δ_C + (1-p)·δ_0`. -/
noncomputable def mixLaw (p : ℝ) (V : Submodule (ZMod 2) (Blocks κ)) : ℝ :=
  (if V = C then p else 0) + if V = ⊥ then 1 - p else 0

theorem sum_mixLaw (p : ℝ) (g : Submodule (ZMod 2) (Blocks κ) → ℝ) :
    ∑ V, mixLaw C p V * g V = p * g C + (1 - p) * g ⊥ := by
  classical
  simp [mixLaw, add_mul, Finset.sum_add_distrib, ite_mul]

theorem mixLaw_isLawOn {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLawOn C (mixLaw C p) := by
  refine ⟨fun V => ?_, ?_, fun V hV => ?_⟩
  · unfold mixLaw; split_ifs <;> linarith
  · have := sum_mixLaw C p (fun _ => 1)
    simpa using this
  · by_contra h
    refine hV ?_
    unfold mixLaw
    have h1 : V ≠ C := by rintro rfl; exact h le_rfl
    have h2 : V ≠ ⊥ := by rintro rfl; exact h bot_le
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]

theorem mixLaw_isLawOnN {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {N : ℕ} {z : ℤ}
    (hz : (N : ℝ) * p = z) : IsLawOnN N C (mixLaw C p) := by
  refine ⟨mixLaw_isLawOn C h0 h1, fun V => ?_⟩
  refine ⟨(if V = C then z else 0) + if V = ⊥ then N - z else 0, ?_⟩
  unfold mixLaw
  split_ifs <;> push_cast <;>
    first | ring1 | linear_combination hz | linear_combination -hz

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem gapJ_bot (J : Finset ℕ) : gapJ J (⊥ : Submodule (ZMod 2) (Blocks κ)) = 0 := by
  have h : ∀ B, rankB B (⊥ : Submodule (ZMod 2) (Blocks κ)) = 0 := fun B => by
    have := Submodule.finrank_map_le (projB κ B) (⊥ : Submodule (ZMod 2) (Blocks κ))
    rw [finrank_bot] at this
    exact Nat.le_zero.1 this
  simp [gapJ, h]

/-- `Φ` at the mixture. -/
theorem Phi_mix_le (ψ : Blk κ (Fin.last n).castSucc → Blk κ (Fin.last (n + 1)))
    (hd : ∀ y ∈ C, y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc)) (w : ℕ → ℕ)
    {t p v : ℝ} (h0 : 0 ≤ p)
    (hv1 : t * ((1 - p) * finrank (ZMod 2) C) +
      (p * ((∑ i, Fintype.card (κ i) : ℕ) - finrank (ZMod 2) C) - w (n + 1)) ≤ v)
    (hv2 : t * ((1 - p) * finrank (ZMod 2) C) +
      p * ((∑ i, Fintype.card (κ i) : ℕ) - Fintype.card (κ (Fin.last (n + 1))) -
        finrank (ZMod 2) C) ≤ v) :
    Phi t C w (mixLaw C p) ≤ v := by
  rw [Phi_le_iff]
  intro J _
  rw [sum_mixLaw C p (fun V => (finrank (ZMod 2) V : ℝ)), sum_mixLaw C p (fun V => (gapJ J V : ℝ)),
    gapJ_bot, finrank_bot]
  have hw0 : (0 : ℝ) ≤ wsum w J := Nat.cast_nonneg _
  by_cases hJ : n + 1 ∈ J
  · have h1 : (gapJ J C : ℝ) ≤ (∑ i, Fintype.card (κ i) : ℕ) - finrank (ZMod 2) C := by
      exact_mod_cast gapJ_le_total C J
    have h2 : (w (n + 1) : ℝ) ≤ wsum w J := by
      exact_mod_cast Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hJ
    have h3 := mul_le_mul_of_nonneg_left h1 h0
    push_cast at *
    linarith
  · have h1 : (gapJ J C : ℝ) ≤ (∑ i, Fintype.card (κ i) : ℕ) -
        Fintype.card (κ (Fin.last (n + 1))) - finrank (ZMod 2) C := by
      exact_mod_cast gapJ_le_uncut C ψ hd hJ
    have h3 := mul_le_mul_of_nonneg_left h1 h0
    push_cast at *
    linarith

end Mix

section Limit

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

theorem limitL_le_Phi (t : ℝ) {μ} (h : IsLawOn C μ) : limitL t C w ≤ Phi t C w μ := by
  obtain ⟨-, -, -, h2⟩ := exists_Phi_min C w t
  exact h2 μ h

theorem limitLN_le_Phi (t : ℝ) {N : ℕ} (hN : 1 ≤ N) {μ} (h : IsLawOnN N C μ) :
    limitLN N t C w ≤ Phi t C w μ := by
  obtain ⟨-, -, -, h2⟩ := exists_PhiN_min C w t hN
  exact h2 μ h

/-- A per-copy lower bound on all chain costs is a lower bound on `L`. -/
theorem le_limitL_of_costA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {v : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → (((N : ℝ) * v : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N) :
    v ≤ limitL (a / (1 - a)) C w := by
  obtain ⟨m, hm, hp⟩ := theorem2_period C w
  have h1 := h m hm
  rw [(hp a ha0 ha1 m hm dvd_rfl).1, EReal.coe_le_coe_iff] at h1
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast hm)

end Limit

end AffineMemory
