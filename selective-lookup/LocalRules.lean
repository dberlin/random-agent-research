module

public import Circuit

/-!
# Counting local rules

This file proves the counts of the first paragraph of the section "Counting
local rules" of the paper.

A gate has `n` input pins. On a part `X` of address space (a fiber) the pins in
a set `K` carry known functions `f j : X → Bool`, and every other pin is
constant on `X`, with an unknown value `c j`. For each choice of the constants
the gate computes the function `induced R K f c` on `X`. With `t = K.card`, the
number of functions obtained as `c` varies is at most

* `2 ^ t + 1` for a threshold rule (`threshold_count`),
* `2 ^ (t + 1)` for a symmetric rule (`symmetric_count`),
* the order of the group for a group rule (`group_count`).

For `t ≥ 1` and group order at most `q` this is at most `max 4 q ^ t`
(`induced_count_le`), so its natural logarithm is at most `K * t` with
`K = max (ln 4) (ln q)` (`log_induced_count_le`).

No finiteness of `X` is needed.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

variable {n : ℕ} {X : Type*}

/-- The function computed on the fiber `X` by a gate with rule `R`, when the
pins in `K` carry the known functions `f j` and every other pin `j` has the
constant value `c j`. -/
noncomputable def induced (R : Rule n) (K : Finset (Fin n)) (f : Fin n → X → Bool) (c : Fin n → Bool) :
    X → Bool :=
  fun x => R.val fun j => if j ∈ K then f j x else c j

/-- If `F` factors through a map to a finite type `P`, its range has at most
`|P|` elements. -/
theorem ncard_range_le_of_factor {A B P : Type*} [Finite P] (F : A → B) (φ : A → P)
    (h : ∀ a a', φ a = φ a' → F a = F a') : (Set.range F).ncard ≤ Nat.card P := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun y : Set.range F => φ y.2.choose) ?_
  intro y y' hyy
  have := h _ _ hyy
  rw [y.2.choose_spec, y'.2.choose_spec] at this
  exact Subtype.ext this

/-- A sum over all pins splits into the known pins and the constant pins. -/
theorem sum_pins_split {M : Type*} [AddCommMonoid M] (K : Finset (Fin n)) (a : Fin n → M)
    (u c : Fin n → Bool) :
    (∑ j, if (if j ∈ K then u j else c j) = true then a j else 0) =
      (∑ j ∈ K, if u j = true then a j else 0) + ∑ j ∈ Kᶜ, if c j = true then a j else 0 := by
  rw [← Finset.sum_add_sum_compl K]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_compl.1 hj]

/-- The functions induced on a fiber are finitely many. -/
theorem finite_range_induced (R : Rule n) (K : Finset (Fin n)) (f : Fin n → X → Bool) :
    (Set.range (induced R K f)).Finite :=
  Set.finite_range _

/-- **Group rule.** One outside shift: at most `|G|` functions. -/
theorem group_count (G : Type) [inst : AddCommGroup G] [fin : Fintype G] (c₀ : G)
    (a : Fin n → G) (S : Set G) (K : Finset (Fin n)) (f : Fin n → X → Bool) :
    (Set.range (induced (Rule.group G inst fin c₀ a S) K f)).ncard ≤ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]
  refine ncard_range_le_of_factor _ (fun c => ∑ j ∈ Kᶜ, if c j = true then a j else 0) ?_
  intro c c' h
  have h' : (∑ j ∈ Kᶜ, if c j = true then a j else 0) =
      ∑ j ∈ Kᶜ, if c' j = true then a j else 0 := h
  funext x
  simp only [induced, Rule.val]
  rw [sum_pins_split, sum_pins_split, h']

/-- **Symmetric rule.** Only the `t + 1` consecutive truth bits starting at the
unknown count on the other wires matter: at most `2 ^ (t + 1)` functions. -/
theorem symmetric_count (g : ℕ → Bool) (K : Finset (Fin n)) (f : Fin n → X → Bool) :
    (Set.range (induced (Rule.symmetric g : Rule n) K f)).ncard ≤ 2 ^ (K.card + 1) := by
  have hP : Nat.card (Fin (K.card + 1) → Bool) = 2 ^ (K.card + 1) := by
    simp [Nat.card_eq_fintype_card]
  rw [← hP]
  refine ncard_range_le_of_factor _
    (fun c (i : Fin (K.card + 1)) => g ((i : ℕ) + ∑ j ∈ Kᶜ, if c j = true then 1 else 0)) ?_
  intro c c' h
  funext x
  have hk : (∑ j ∈ K, if f j x = true then 1 else 0) < K.card + 1 := by
    rw [← Finset.card_filter]
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  have := congrFun h ⟨_, hk⟩
  simp only [induced, Rule.val]
  rw [Finset.card_filter, Finset.card_filter, sum_pins_split, sum_pins_split]
  exact this

/-- Two cuts of a finite set of reals with the same number of points above are
the same cut. -/
theorem cut_eq (V : Finset ℝ) (θ o o' : ℝ)
    (h : (V.filter fun v => θ ≤ v + o).card = (V.filter fun v => θ ≤ v + o').card) :
    (V.filter fun v => θ ≤ v + o) = V.filter fun v => θ ≤ v + o' := by
  rcases le_total o o' with ho | ho
  · refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) h.ge
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, by linarith⟩
  · refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) h.le).symm
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, by linarith⟩

/-- **Threshold rule.** The known sum takes at most `2 ^ t` values and the
unknown constant offset moves the cut: at most `2 ^ t + 1` functions, the
constant ones included. -/
theorem threshold_count (w : Fin n → ℝ) (θ : ℝ) (K : Finset (Fin n)) (f : Fin n → X → Bool) :
    (Set.range (induced (Rule.threshold w θ) K f)).ncard ≤ 2 ^ K.card + 1 := by
  set V : Finset ℝ := K.powerset.image fun T => ∑ j ∈ T, w j with hV
  have hVc : V.card ≤ 2 ^ K.card := by
    rw [← Finset.card_powerset]
    exact Finset.card_image_le
  have hP : Nat.card (Fin (2 ^ K.card + 1)) = 2 ^ K.card + 1 := by simp
  rw [← hP]
  refine ncard_range_le_of_factor _
    (fun c => (⟨(V.filter fun v => θ ≤ v + ∑ j ∈ Kᶜ, if c j = true then w j else 0).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hVc)⟩ : Fin (2 ^ K.card + 1))) ?_
  intro c c' h
  have hcut := cut_eq V θ _ _ (Fin.mk.inj h)
  funext x
  have hs : (∑ j ∈ K, if f j x = true then w j else 0) ∈ V := by
    rw [hV, Finset.mem_image]
    exact ⟨K.filter fun j => f j x = true, Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.sum_filter _ _⟩
  have hiff := congrArg (fun U : Finset ℝ => (∑ j ∈ K, if f j x = true then w j else 0) ∈ U) hcut
  simp only [Finset.mem_filter, hs, true_and, eq_iff_iff] at hiff
  simp only [induced, Rule.val]
  rw [sum_pins_split, sum_pins_split]
  exact decide_eq_decide.2 hiff

/-- **The unified count.** With `t ≥ 1` known pins and group order at most `q`,
a gate induces at most `max 4 q ^ t` functions on a fiber. -/
theorem induced_count_le (R : Rule n) (q : ℕ) (hq : R.OrderLe q) (K : Finset (Fin n))
    (f : Fin n → X → Bool) (ht : 1 ≤ K.card) :
    (Set.range (induced R K f)).ncard ≤ max 4 q ^ K.card := by
  have h2 : 2 ≤ 2 ^ K.card := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K.card := Nat.pow_le_pow_right (by norm_num) ht
  have h4 : (4 : ℕ) ^ K.card = 2 ^ K.card * 2 ^ K.card := by rw [← Nat.mul_pow]
  have hm : (4 : ℕ) ^ K.card ≤ max 4 q ^ K.card := Nat.pow_le_pow_left (le_max_left _ _) _
  cases R with
  | threshold w θ =>
    refine (threshold_count w θ K f).trans (le_trans ?_ hm)
    rw [h4]
    nlinarith
  | symmetric g =>
    refine (symmetric_count g K f).trans (le_trans ?_ hm)
    rw [h4, pow_succ]
    nlinarith
  | group G inst fin c₀ a S =>
    refine (group_count G c₀ a S K f).trans ?_
    have hq' : Fintype.card G ≤ q := hq
    calc Fintype.card G ≤ max 4 q ^ 1 := by rw [pow_one]; exact hq'.trans (le_max_right _ _)
      _ ≤ max 4 q ^ K.card :=
        Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) (le_max_left 4 q)) ht

/-- **The description cost.** The natural logarithm of the number of functions
is at most `K * t` with `K = max (ln 4) (ln q)`. -/
theorem log_induced_count_le (R : Rule n) (q : ℕ) (hq : R.OrderLe q) (K : Finset (Fin n))
    (f : Fin n → X → Bool) (ht : 1 ≤ K.card) :
    Real.log ((Set.range (induced R K f)).ncard : ℝ) ≤
      max (Real.log 4) (Real.log q) * K.card := by
  have hpos : 0 < (Set.range (induced R K f)).ncard :=
    (Set.ncard_pos (finite_range_induced R K f)).2 (Set.range_nonempty _)
  have hle : ((Set.range (induced R K f)).ncard : ℝ) ≤ (max (4 : ℝ) q) ^ K.card := by
    have := induced_count_le R q hq K f ht
    exact_mod_cast this
  have h4 : (0 : ℝ) < max (4 : ℝ) q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmax : Real.log (max (4 : ℝ) q) ≤ max (Real.log 4) (Real.log q) := by
    rcases le_total (q : ℝ) 4 with h | h
    · rw [max_eq_left h]; exact le_max_left _ _
    · rw [max_eq_right h]; exact le_max_right _ _
  calc Real.log ((Set.range (induced R K f)).ncard : ℝ)
      ≤ Real.log ((max (4 : ℝ) q) ^ K.card) := Real.log_le_log (by exact_mod_cast hpos) hle
    _ = K.card * Real.log (max (4 : ℝ) q) := Real.log_pow _ _
    _ ≤ max (Real.log 4) (Real.log q) * K.card := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg _)

end SelectiveLookup

end

#print axioms SelectiveLookup.threshold_count
#print axioms SelectiveLookup.symmetric_count
#print axioms SelectiveLookup.group_count
#print axioms SelectiveLookup.induced_count_le
#print axioms SelectiveLookup.log_induced_count_le
