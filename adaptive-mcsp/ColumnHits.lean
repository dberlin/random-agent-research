module

public import ColumnHitsSeed

@[expose] public section
namespace AdaptiveMCSP
open Finset

abbrev ColumnSelector (G L t Y : ℕ) := Fin Y → ColumnRow G L t

variable {G L t Y d h : ℕ}

/-- The seeds on which no selected position detects its assigned word. -/
def columnMissSeeds (r : ColumnSelector G L t Y) (S : ColumnMarks G L) (w : S → ColumnLabel t) :
    Finset (Fin Y) := univ.filter fun y => r y ∈ columnMiss S w

private def columnEvent (S : ColumnMarks G L) (w : S → ColumnLabel t) (T : Finset (Fin Y)) :
    Finset (ColumnSelector G L t Y) :=
  Fintype.piFinset fun y => if y ∈ T then columnMiss S w else univ

private theorem columnEvent_card (S : ColumnMarks G L) (w : S → ColumnLabel t)
    (T : Finset (Fin Y)) (hL : 0 < L) :
    ((columnEvent S w T).card : ℝ) ≤ Fintype.card (ColumnSelector G L t Y) *
      Real.exp (-(T.card : ℝ) * S.card / (2 * L)) := by
  let a := Real.exp (-(S.card : ℝ) / (2 * L))
  rw [columnEvent, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ y : Fin Y, (Fintype.card (ColumnRow G L t) : ℝ) * (if y ∈ T then a else 1) := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro y _
      by_cases hy : y ∈ T
      · simp only [ite_eq_left hy]
        exact columnMiss_card S w hL
      · simp [hy]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter (fun y => y ∈ T) (fun _ => a)]
      have hf : univ.filter (fun y => y ∈ T) = T := by ext; simp
      have hc : Fintype.card (ColumnSelector G L t Y) =
          Fintype.card (ColumnRow G L t) ^ Fintype.card (Fin Y) := Fintype.card_fun
      rw [hf, prod_const, hc, Nat.cast_pow]
      unfold a
      rw [← Real.exp_nat_mul]
      congr 2
      ring

private theorem column_union_bound {α β : Type} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (b : ℝ) (hf : ∀ i ∈ s, ((f i).card : ℝ) ≤ b) :
    ((s.biUnion f).card : ℝ) ≤ s.card * b := by
  have hc : ((s.biUnion f).card : ℝ) ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at hc
  exact hc.trans ((sum_le_sum hf).trans_eq (by rw [sum_const, nsmul_eq_mul]))

/-- Count obstructions by a set of marks, a nonzero word at each mark and a set
of missed seeds. No independence between different obstructions is needed. -/
theorem exists_columnSelector (G L t Y d h : ℕ) (hL : 0 < L)
    (hu : ((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose h : ℝ) *
      Real.exp (-(h : ℝ) * d / (2 * L)) < 1) :
    ∃ r : ColumnSelector G L t Y, ∀ S : ColumnMarks G L, S.card = d →
      ∀ w : S → ColumnLabel t, (columnMissSeeds r S w).card < h := by
  classical
  let M := powersetCard d (univ : ColumnMarks G L)
  let H := powersetCard h (univ : Finset (Fin Y))
  let event (S : ColumnMarks G L) (w : S → ColumnLabel t) := H.biUnion (columnEvent S w)
  let bad := M.biUnion fun S => univ.biUnion (event S)
  let N : ℝ := Fintype.card (ColumnSelector G L t Y)
  let b := N * Real.exp (-(h : ℝ) * d / (2 * L))
  have hN : 0 < N := by
    simp only [N, ColumnSelector, ColumnRow, ColumnChoice, ColumnWord, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have bound : (bad.card : ℝ) ≤ M.card * ((2 : ℝ) ^ (t * d) * (H.card * b)) := by
    apply column_union_bound
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    have hw : ((univ : Finset (S → ColumnLabel t)).card : ℝ) ≤ 2 ^ (t * d) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, hs, pow_mul, Nat.cast_pow]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      have ht : Fintype.card (ColumnLabel t) ≤ Fintype.card (ColumnWord t) :=
        Fintype.card_subtype_le _
      simp only [ColumnWord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at ht
      exact_mod_cast ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
    apply column_union_bound
    intro w _
    apply column_union_bound
    intro T hT
    have ht := (mem_powersetCard.mp hT).2
    unfold b N
    rw [← ht, ← hs]
    exact columnEvent_card S w T hL
  have small : bad.card < (univ : Finset (ColumnSelector G L t Y)).card := by
    rw [card_univ, ← Nat.cast_lt (α := ℝ)]
    refine bound.trans_lt ?_
    have hm : M.card = (G * L).choose d := by simp [M]
    have hh : H.card = Y.choose h := by simp [H]
    rw [hm, hh]
    unfold b
    calc
      _ = (((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose h : ℝ) *
          Real.exp (-(h : ℝ) * d / (2 * L))) * N := by ring
      _ < N := (mul_lt_mul_of_pos_right hu hN).trans_eq (one_mul N)
  obtain ⟨r, _, hr⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨r, fun S hs w => ?_⟩
  by_contra! hmany
  obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr hmany
  obtain ⟨ht, he⟩ := mem_powersetCard.mp hT
  apply hr
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, ?_⟩
  refine mem_biUnion.mpr ⟨w, mem_univ _, ?_⟩
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, he⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro y
  by_cases hy : y ∈ T
  · rw [ite_eq_left hy]
    exact (mem_filter.mp (ht hy)).2
  · simp [hy]

/-- The integer threshold `⌈ηY⌉` gives a strict real-valued error bound. -/
theorem exists_columnSelector_rate (G L t Y d : ℕ) (η : ℝ) (hL : 0 < L)
    (hu : ((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose ⌈η * Y⌉₊ : ℝ) *
      Real.exp (-(⌈η * Y⌉₊ : ℝ) * d / (2 * L)) < 1) :
    ∃ r : ColumnSelector G L t Y, ∀ S : ColumnMarks G L, S.card = d →
      ∀ w : S → ColumnLabel t, ((columnMissSeeds r S w).card : ℝ) < η * Y := by
  obtain ⟨r, hr⟩ := exists_columnSelector G L t Y d ⌈η * Y⌉₊ hL hu
  exact ⟨r, fun S hs w => Nat.lt_ceil.mp (hr S hs w)⟩

#check exists_columnSelector_rate
#print axioms exists_columnSelector_rate
#check exists_columnSelector
#print axioms exists_columnSelector
end AdaptiveMCSP
