module

public import Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The Poisson binomial mass function

Basic facts on `pbin p s c`, the probability that exactly `c` of the independent Bernoulli
bits with means `p j`, `j ∈ s`, are one: the insert recursion, total mass, mean, variance,
and the bridge to the product law `bernLaw` on bit strings. -/

namespace AdaptiveSearch

open Finset

section General

variable {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)

/-- Probability that the set of ones among the coordinates in `s` is exactly `t`. -/
noncomputable def pwt (p : ι → ℝ) (s t : Finset ι) : ℝ :=
  (∏ j ∈ t, p j) * ∏ j ∈ s \ t, (1 - p j)

/-- Expectation of `g` of the number of ones among the coordinates in `s`. -/
noncomputable def pexp (p : ι → ℝ) (s : Finset ι) (g : ℤ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, g (t.card : ℤ) * pwt p s t

theorem pexp_insert {a : ι} (ha : a ∉ s) (g : ℤ → ℝ) :
    pexp p (insert a s) g
      = (1 - p a) * pexp p s g + p a * pexp p s (fun c => g (c + 1)) := by
  unfold pexp
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have hat : a ∉ t := fun h => ha (hts h)
    have h1 : insert a s \ t = insert a (s \ t) := Finset.insert_sdiff_of_notMem s hat
    have h2 : a ∉ s \ t := fun h => ha (Finset.mem_sdiff.mp h).1
    unfold pwt
    rw [h1, Finset.prod_insert h2]
    ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have hat : a ∉ t := fun h => ha (hts h)
    have h1 : insert a s \ insert a t = s \ t := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        push Not at h2
        exact ⟨h1.resolve_left h2.1, h2.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (rfl | h)
        · exact ha h1
        · exact h2 h
    unfold pwt
    rw [h1, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    push_cast
    ring

theorem pexp_add (g h : ℤ → ℝ) :
    pexp p s (fun c => g c + h c) = pexp p s g + pexp p s h := by
  unfold pexp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem pexp_mul_left (a : ℝ) (g : ℤ → ℝ) :
    pexp p s (fun c => a * g c) = a * pexp p s g := by
  unfold pexp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem pexp_one : pexp p s (fun _ => 1) = 1 := by
  unfold pexp pwt
  simp only [one_mul]
  rw [← Finset.prod_add]
  exact Finset.prod_eq_one fun j _ => by ring

theorem pexp_id : pexp p s (fun c => (c : ℝ)) = ∑ j ∈ s, p j := by
  induction s using Finset.induction_on with
  | empty => simp [pexp, pwt]
  | insert a s ha ih =>
    rw [pexp_insert p s ha, Finset.sum_insert ha]
    have h : (fun c : ℤ => ((c + 1 : ℤ) : ℝ)) = fun c : ℤ => (c : ℝ) + 1 := by
      funext c; push_cast; ring
    rw [h, pexp_add, pexp_one, ih]
    ring

theorem pexp_sq :
    pexp p s (fun c => (c : ℝ) ^ 2) = ∑ j ∈ s, p j * (1 - p j) + (∑ j ∈ s, p j) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [pexp, pwt]
  | insert a s ha ih =>
    rw [pexp_insert p s ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h : (fun c : ℤ => (((c + 1 : ℤ) : ℝ)) ^ 2)
        = fun c : ℤ => (c : ℝ) ^ 2 + (2 * (c : ℝ) + 1) := by
      funext c; push_cast; ring
    rw [h, pexp_add, pexp_add, pexp_mul_left, pexp_one, pexp_id, ih]
    ring

theorem pbin_eq_pexp (c : ℤ) : pbin p s c = pexp p s (fun x => if x = c then 1 else 0) := by
  unfold pbin pexp pwt
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (t.card : ℤ) = c <;> simp [h]

/-- Sums against the mass function are expectations.  The index set may be any finite set
of integers containing `0, …, |s|`. -/
theorem sum_mul_pbin (F : Finset ℤ) (hF : Finset.Icc (0 : ℤ) s.card ⊆ F) (g : ℤ → ℝ) :
    ∑ c ∈ F, g c * pbin p s c = pexp p s g := by
  unfold pbin pexp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hle : t.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
  have hmem : (t.card : ℤ) ∈ F := hF (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [ite_eq_left rfl]; rfl
  · intro c _ hc
    rw [ite_eq_right (Ne.symm hc), mul_zero]

theorem pbin_nonneg (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) : 0 ≤ pbin p s c := by
  unfold pbin
  refine Finset.sum_nonneg fun t ht => ?_
  have hts : t ⊆ s := Finset.mem_powerset.mp ht
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun j hj => (hp j (hts hj)).1)
      (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hp j (Finset.mem_sdiff.mp hj).1).2)
  · exact le_rfl

theorem pbin_eq_zero (c : ℤ) (hc : c < 0 ∨ (s.card : ℤ) < c) : pbin p s c = 0 := by
  unfold pbin
  refine Finset.sum_eq_zero fun t ht => ?_
  have hle : t.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
  exact ite_eq_right (by omega)

theorem sum_pbin : ∑ c ∈ Finset.Icc (0 : ℤ) s.card, pbin p s c = 1 := by
  have h := sum_mul_pbin p s (Finset.Icc (0 : ℤ) s.card) (Finset.Subset.refl _) (fun _ => 1)
  simp only [one_mul] at h
  rw [h, pexp_one]

theorem pbin_le_one (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) : pbin p s c ≤ 1 := by
  by_cases hc : c ∈ Finset.Icc (0 : ℤ) s.card
  · rw [← sum_pbin p s]
    exact Finset.single_le_sum (f := fun c => pbin p s c) (fun i _ => pbin_nonneg p s hp i) hc
  · rw [pbin_eq_zero p s c (by rw [Finset.mem_Icc] at hc; omega)]
    exact zero_le_one

theorem pbin_insert {a : ι} (ha : a ∉ s) (c : ℤ) :
    pbin p (insert a s) c = (1 - p a) * pbin p s c + p a * pbin p s (c - 1) := by
  simp only [pbin_eq_pexp, pexp_insert p s ha, eq_sub_iff_add_eq]

theorem pbin_empty (c : ℤ) : pbin p ∅ c = if c = 0 then 1 else 0 := by
  unfold pbin
  rw [Finset.powerset_empty, Finset.sum_singleton]
  simp [eq_comm]

theorem pbin_mean :
    ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (c : ℝ) * pbin p s c = ∑ j ∈ s, p j :=
  (sum_mul_pbin p s _ (Finset.Subset.refl _) _).trans (pexp_id p s)

theorem pexp_sq_sub (m : ℝ) :
    pexp p s (fun c => ((c : ℝ) - m) ^ 2)
      = ∑ j ∈ s, p j * (1 - p j) + (∑ j ∈ s, p j - m) ^ 2 := by
  have h : (fun c : ℤ => ((c : ℝ) - m) ^ 2)
      = fun c : ℤ => (c : ℝ) ^ 2 + ((-2 * m) * (c : ℝ) + m ^ 2 * 1) := by
    funext c; ring
  rw [h, pexp_add, pexp_add, pexp_mul_left, pexp_mul_left, pexp_one, pexp_sq, pexp_id]
  ring

theorem pbin_variance :
    ∑ c ∈ Finset.Icc (0 : ℤ) s.card, ((c : ℝ) - ∑ j ∈ s, p j) ^ 2 * pbin p s c
      = ∑ j ∈ s, p j * (1 - p j) := by
  rw [sum_mul_pbin p s _ (Finset.Subset.refl _) (fun c => ((c : ℝ) - ∑ j ∈ s, p j) ^ 2),
    pexp_sq_sub]
  ring

end General

section Bits

variable {W : ℕ} (p : Fin W → ℝ)

/-- Under a product of Bernoulli bits the mass of a cylinder is the product of the
one-coordinate masses. -/
theorem cyl_bernLaw (T : Finset (Fin W)) (x : Fin W → Bool) :
    (∑ y : Fin W → Bool, if ∀ j ∈ T, y j = x j then bernLaw p y else 0)
      = ∏ j ∈ T, bern (p j) (x j) := by
  have key : ∀ y : Fin W → Bool, (if ∀ j ∈ T, y j = x j then bernLaw p y else 0)
      = ∏ j, (if j ∈ T then (if y j = x j then bern (p j) (y j) else 0)
          else bern (p j) (y j)) := by
    intro y
    split_ifs with h
    · unfold bernLaw prodLaw
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T
      · rw [ite_eq_left hj, ite_eq_left (h j hj)]
      · rw [ite_eq_right hj]
    · push Not at h
      obtain ⟨j, hj, hne⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [ite_eq_left hj, ite_eq_right hne]
  simp_rw [key]
  rw [← Fintype.prod_sum
    (fun j b => if j ∈ T then (if b = x j then bern (p j) b else 0) else bern (p j) b),
    ← Fintype.prod_ite_mem T (fun j => bern (p j) (x j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ T
  · simp [hj]
  · simp [hj, bern]

theorem isLaw_bernLaw (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) : IsLaw (bernLaw p) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold bernLaw prodLaw
    refine Finset.prod_nonneg fun j _ => ?_
    cases x j <;> simp [bern, (hp j).1, (hp j).2]
  · simpa using cyl_bernLaw p ∅ (fun _ => false)

/-- Cylinder on `S` together with the number of ones in a disjoint set `s`. -/
theorem bernLaw_cyl_count (S s : Finset (Fin W)) (hd : Disjoint S s) (x : Fin W → Bool)
    (c : ℤ) :
    (∑ y : Fin W → Bool,
        if (∀ j ∈ S, y j = x j) ∧
            ((Finset.univ.filter fun j => j ∈ s ∧ y j = true).card : ℤ) = c
        then bernLaw p y else 0)
      = (∏ j ∈ S, bern (p j) (x j)) * pbin p s c := by
  have hy : ∀ y : Fin W → Bool,
      (if (∀ j ∈ S, y j = x j) ∧
            ((Finset.univ.filter fun j => j ∈ s ∧ y j = true).card : ℤ) = c
        then bernLaw p y else 0)
      = ∑ t ∈ s.powerset,
          if (∀ j ∈ S ∪ s, y j = if j ∈ S then x j else decide (j ∈ t)) then
            (if (t.card : ℤ) = c then bernLaw p y else 0) else 0 := by
    intro y
    obtain ⟨f, hf⟩ : ∃ f : Finset (Fin W), f = Finset.univ.filter fun j => j ∈ s ∧ y j = true :=
      ⟨_, rfl⟩
    rw [← hf]
    have hfs : f ∈ s.powerset := by
      rw [Finset.mem_powerset, hf]
      intro j hj
      exact (Finset.mem_filter.mp hj).2.1
    have hiff : ∀ t ∈ s.powerset,
        (∀ j ∈ S ∪ s, y j = if j ∈ S then x j else decide (j ∈ t)) ↔
          ((∀ j ∈ S, y j = x j) ∧ f = t) := by
      intro t ht
      have hts : t ⊆ s := Finset.mem_powerset.mp ht
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have := h j (Finset.mem_union_left _ hj)
          rwa [ite_eq_left hj] at this
        · ext j
          rw [hf, Finset.mem_filter]
          constructor
          · rintro ⟨-, hjs, hyj⟩
            have hjS : j ∉ S := fun hjS => (Finset.disjoint_left.mp hd hjS) hjs
            have := h j (Finset.mem_union_right _ hjs)
            rw [ite_eq_right hjS, hyj] at this
            exact of_decide_eq_true this.symm
          · intro hjt
            have hjs : j ∈ s := hts hjt
            have hjS : j ∉ S := fun hjS => (Finset.disjoint_left.mp hd hjS) hjs
            have := h j (Finset.mem_union_right _ hjs)
            rw [ite_eq_right hjS, decide_eq_true hjt] at this
            exact ⟨Finset.mem_univ _, hjs, this⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjS : j ∈ S
        · rw [ite_eq_left hjS]; exact h1 j hjS
        · rw [ite_eq_right hjS, ← h2, hf]
          have hjs : j ∈ s := (Finset.mem_union.mp hj).resolve_left hjS
          cases hyj : y j <;> simp [hjs, hyj]
    rw [Finset.sum_eq_single_of_mem f hfs]
    · by_cases h1 : ∀ j ∈ S, y j = x j
      · rw [ite_eq_left ((hiff f hfs).mpr ⟨h1, rfl⟩)]
        by_cases h2 : (f.card : ℤ) = c
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
      · rw [ite_eq_right (fun h => h1 ((hiff f hfs).mp h).1), ite_eq_right (fun h => h1 h.1)]
    · intro t ht hne
      rw [ite_eq_right (fun h => hne ((hiff t ht).mp h).2.symm)]
  simp_rw [hy]
  rw [Finset.sum_comm]
  unfold pbin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hts : t ⊆ s := Finset.mem_powerset.mp ht
  by_cases hc : (t.card : ℤ) = c
  · simp only [ite_eq_left hc]
    refine (cyl_bernLaw p (S ∪ s) (fun j => if j ∈ S then x j else decide (j ∈ t))).trans ?_
    rw [Finset.prod_union hd]
    have hS : ∏ j ∈ S, bern (p j) (if j ∈ S then x j else decide (j ∈ t))
        = ∏ j ∈ S, bern (p j) (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [ite_eq_left hj]
    have hs : ∏ j ∈ s, bern (p j) (if j ∈ S then x j else decide (j ∈ t))
        = (∏ j ∈ t, p j) * ∏ j ∈ s \ t, (1 - p j) := by
      rw [← Finset.prod_sdiff hts, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjS : j ∉ S := fun hjS => (Finset.disjoint_left.mp hd hjS) (hts hj)
        simp [bern, hjS, hj]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjS : j ∉ S :=
          fun hjS => (Finset.disjoint_left.mp hd hjS) (Finset.mem_sdiff.mp hj).1
        simp [bern, hjS, (Finset.mem_sdiff.mp hj).2]
    exact congrArg₂ (· * ·) hS hs
  · simp only [ite_eq_right hc, ite_self, Finset.sum_const_zero, mul_zero]

theorem bernLaw_count (s : Finset (Fin W)) (c : ℤ) :
    (∑ x : Fin W → Bool,
        if (((Finset.univ.filter fun j => j ∈ s ∧ x j = true).card : ℤ) = c)
        then bernLaw p x else 0) = pbin p s c := by
  have h := bernLaw_cyl_count p ∅ s (Finset.disjoint_empty_left _) (fun _ => false) c
  simpa using h

theorem bernLaw_wt (K : ℕ) :
    (∑ x : Fin W → Bool, if wt x = K then bernLaw p x else 0)
      = pbin p Finset.univ (K : ℤ) := by
  rw [← bernLaw_count p Finset.univ (K : ℤ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (wt x = K) ↔
      (((Finset.univ.filter fun j => j ∈ (Finset.univ : Finset (Fin W)) ∧ x j = true).card : ℤ)
        = (K : ℤ)) := by
    unfold wt
    simp only [Finset.mem_univ, true_and, Nat.cast_inj]
  by_cases hK : wt x = K
  · rw [ite_eq_left hK, ite_eq_left (h.mp hK)]
  · rw [ite_eq_right hK, ite_eq_right (fun hh => hK (h.mpr hh))]

/-- Hamming weight split along a set of coordinates. -/
theorem wt_split (S : Finset (Fin W)) (y : Fin W → Bool) :
    wt y = (S.filter fun j => y j = true).card
      + (Finset.univ.filter fun j => j ∈ Sᶜ ∧ y j = true).card := by
  have hd : Disjoint (S.filter fun j => y j = true)
      (Finset.univ.filter fun j => j ∈ Sᶜ ∧ y j = true) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).1
  unfold wt
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
  by_cases hj : j ∈ S <;> simp [hj]

/-- Conditioning on revealed bits: the mass of the cylinder on `S` times the probability
that the unseen sum equals `K` minus the observed count. -/
theorem bernLaw_cyl_wt (S : Finset (Fin W)) (x : Fin W → Bool) (K : ℕ) :
    (∑ y : Fin W → Bool, if (∀ j ∈ S, y j = x j) ∧ wt y = K then bernLaw p y else 0)
      = (∏ j ∈ S, bern (p j) (x j))
        * pbin p Sᶜ ((K : ℤ) - ((S.filter fun j => x j = true).card : ℤ)) := by
  rw [← bernLaw_cyl_count p S Sᶜ disjoint_compl_right x]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ j ∈ S, y j = x j
  · have h1 : (S.filter fun j => y j = true) = S.filter fun j => x j = true :=
      Finset.filter_congr fun j hj => by rw [h j hj]
    have h2 := wt_split S y
    rw [h1] at h2
    have h3 : (wt y = K) ↔
        (((Finset.univ.filter fun j => j ∈ Sᶜ ∧ y j = true).card : ℤ)
          = (K : ℤ) - ((S.filter fun j => x j = true).card : ℤ)) := by
      omega
    by_cases hK : wt y = K
    · rw [ite_eq_left ⟨h, hK⟩, ite_eq_left ⟨h, h3.mp hK⟩]
    · rw [ite_eq_right (fun hh => hK hh.2), ite_eq_right (fun hh => hK (h3.mpr hh.2))]
  · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right (fun hh => h hh.1)]

end Bits

end AdaptiveSearch
