import LocalProgram
import LocalPrimes

namespace LocalAcceptance
open Finset
open scoped symmDiff Classical
noncomputable section
variable {m d L H : ℕ} {G : Program m} {plan : List (Segment G)} {F x A B : Cube m}

theorem card_indicator {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ a ∈ S, if P a then 1 else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]

def load (d : ℕ) (x : Cube m) := ∑ p ∈ divisors d x, p

def balanced (d : ℕ) (x : Cube m) (U : Finset (Cube m)) :=
  U.card * (bin (2^(d-1))).card ≤ 2 * ∑ t ∈ U, load d (x ∆ t)

theorem load_cap (hd : 2 ≤ d) (x : Cube m) : load d x ≤ m * 2^d := by
  have hc : (divisors d x).card ≤ m :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d-1)).trans (divisor_cap x d)
  calc
    _ ≤ ∑ _ ∈ divisors d x, 2^d := by
      refine sum_le_sum fun p hp => ?_
      have h := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      rwa [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

/-- A binomial generating function bounds the number of short displacements.
This avoids analytic estimates for binary entropy. -/
theorem near_bound (A : Cube m) (L : ℕ) :
    (A.powerset.filter fun t => t.card < L).card * 2^A.card ≤ 2^L * 3^A.card := by
  let V := A.powerset.filter fun t => t.card < L
  calc
    _ = ∑ _ ∈ V, 2^A.card := by simp [V]
    _ ≤ ∑ t ∈ V, 2^L * (1^t.card * 2^(A.card - t.card)) := by
      apply sum_le_sum
      intro t ht
      rw [one_pow, one_mul, ← pow_add]
      have := (mem_filter.mp ht).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ t ∈ A.powerset, 2^L * (1^t.card * 2^(A.card - t.card)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow]

/-- Distinct errors cannot all lie in the discarded ball. -/
theorem far_row {U : Finset (Cube m)} (hd : 2 ≤ d) (hu : U ⊆ A.powerset)
    (hr : balanced d x U)
    (gap : 2*(m*2^d)*(2^L*3^A.card) < U.card * (bin (2^(d-1))).card * 2^A.card) :
    ∃ t ∈ U, L ≤ t.card ∧ x ∆ t ∈ negatives m d := by
  by_contra! hn
  let V := A.powerset.filter fun t => t.card < L
  have hv : (∑ t ∈ U, load d (x ∆ t)) ≤ V.card * (m * 2^d) := by
    calc
      _ ≤ ∑ t ∈ U, if t ∈ V then m * 2^d else 0 := by
        refine sum_le_sum fun t ht => ?_
        by_cases h : t.card < L
        · rw [ite_eq_left (show t ∈ V from mem_filter.mpr ⟨hu ht, h⟩)]
          exact load_cap hd _
        · have h0 := hn t ht (le_of_not_gt h)
          simp [negatives] at h0
          simp [load, h0]
      _ = ∑ _ ∈ U ∩ V, m * 2^d := sum_ite_mem U V _
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  apply gap.not_ge
  calc
    _ ≤ 2 * (V.card * (m * 2^d)) * 2^A.card :=
      Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left _ hv))
    _ = 2*(m*2^d)*(V.card * 2^A.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (near_bound A L)

/-- Sizes used in a restriction. `v` retained variations; `u` is the
red support cap including A; `r` is the minimum usable row count. -/
structure Scale where
  M : ℕ
  a : ℕ
  b : ℕ
  v : ℕ
  u : ℕ
  r : ℕ
  z : ℕ
  e : ℕ

def feasible (s : Scale) (m d L H : ℕ) :=
  s.M ≤ 2*H*L ∧ 0 < s.z ∧
  s.M.choose s.b * s.r + s.z * s.v < s.v * (s.M-s.u).choose s.b ∧
  2*(m*2^d)*(2^L*3^s.a) < s.r * (bin (2^(d-1))).card * 2^s.a

/-- The chosen path on a variation can use arbitrary frozen positions. -/
def variation (s : Scale) (G : Program m) (plan : List (Segment G)) (x F A t : Cube m) :=
  t ⊆ A ∧ ∃ R ⊆ F, A ⊆ R ∧ R.card ≤ s.u ∧ part G plan true (x ∆ t) (F \ R)

def rich (s : Scale) (G : Program m) (plans : Finset (List (Segment G))) (x F : Cube m) :=
  ∃ plan ∈ plans, valid G plan ∧ ∃ A ⊆ F, A.card = s.a ∧ part G plan false x A ∧
  ∃ V : Finset (Cube m), V.card = s.v ∧ ∀ t ∈ V, variation s G plan x F A t

/-- Bad columns quantify over *all* eligible red families and row sets,
not just the variations chosen for the anchor. -/
def spoiled (s : Scale) (G : Program m) (plans : Finset (List (Segment G)))
    (d : ℕ) (x F B : Cube m) :=
  ∃ plan ∈ plans, ∃ A ⊆ F, A.card = s.a ∧ Disjoint A B ∧
    s.r ≤ (rows G plan x A B).card ∧ ¬balanced d x (rows G plan x A B)

def badColumns (s : Scale) (G : Program m) (plans : Finset (List (Segment G)))
    (d : ℕ) (x F : Cube m) := (powersetCard s.b F).filter (spoiled s G plans d x F)

variable {s : Scale} {plans : Finset (List (Segment G))}

theorem avoidance {t : Cube m} (hf : F.card = s.M)
    (ht : variation s G plan x F A t) :
    (s.M-s.u).choose s.b ≤ ((powersetCard s.b F).filter fun B =>
      Disjoint A B ∧ t ∈ rows G plan x A B).card := by
  obtain ⟨htA, R, hR, hAR, hu, hp⟩ := ht
  have he : s.M - s.u ≤ (F \ R).card := by rw [card_sdiff_of_subset hR, hf]; omega
  refine (Nat.choose_le_choose s.b he).trans ?_
  rw [← card_powersetCard]
  apply card_le_card
  intro B hb
  have hs := (mem_powersetCard.mp hb).1
  refine mem_filter.mpr ⟨powersetCard_mono sdiff_subset hb, ?_, mem_filter.mpr
    ⟨mem_powerset.mpr htA, fun w hw hred => (hp w hw hred).transfer _ _ hs (fun _ _ => Iff.rfl)⟩⟩
  exact disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (hs h)).2 (hAR ha)

/-- Average over B *after* selecting the variations. An exceptional B
can account for at most v of the variation/column incidences. -/
theorem usable_column (hf : F.card = s.M) (hplan : plan ∈ plans) (ha : A ⊆ F)
    (hc : A.card = s.a) {V : Finset (Cube m)} (hv : V.card = s.v)
    (ht : ∀ t ∈ V, variation s G plan x F A t)
    (hgap : s.M.choose s.b * s.r + s.z * s.v < s.v * (s.M-s.u).choose s.b)
    (hbad : (badColumns s G plans d x F).card ≤ s.z) :
    ∃ B, s.r ≤ (rows G plan x A B).card ∧ balanced d x (rows G plan x A B) := by
  by_contra! hn
  let W := powersetCard s.b F
  let C (t B : Cube m) := Disjoint A B ∧ t ∈ rows G plan x A B
  have hupper (B) (_ : B ∈ W) : (V.filter fun t => C t B).card ≤
      s.r + if spoiled s G plans d x F B then s.v else 0 := by
    by_cases hsp : spoiled s G plans d x F B
    · rw [ite_eq_left hsp]
      exact (card_le_card (filter_subset _ _)).trans (by omega)
    rw [ite_eq_right hsp, add_zero]
    by_cases hab : Disjoint A B
    · have hr : (rows G plan x A B).card < s.r := by
        by_contra! h
        exact hsp ⟨plan, hplan, A, ha, hc, hab, h, hn B h⟩
      exact (card_le_card (show (V.filter fun t => C t B) ⊆ rows G plan x A B from
        fun _ h => (mem_filter.mp h).2.2)).trans hr.le
    · simp [C, hab]
  apply hgap.not_ge
  calc
    _ = ∑ _ ∈ V, (s.M-s.u).choose s.b := by simp [hv]
    _ ≤ ∑ t ∈ V, (W.filter (C t)).card := sum_le_sum fun t h => avoidance hf (ht t h)
    _ = ∑ B ∈ W, (V.filter fun t => C t B).card := by
      simp only [card_indicator]; rw [sum_comm]
    _ ≤ ∑ B ∈ W, (s.r + if spoiled s G plans d x F B then s.v else 0) := sum_le_sum hupper
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      have hw : W.card = s.M.choose s.b := by rw [card_powersetCard, hf]
      rw [hw]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbad) _

theorem rich_encounter (hd : 2 ≤ d) (hf : F.card = s.M) (hs : feasible s m d L H)
    (hr : rich s G plans x F) (hbad : (badColumns s G plans d x F).card ≤ s.z) :
    encounter L H x (accepted G (negatives m d)) F := by
  obtain ⟨p, hp, hvalid, A, ha, hc, hw, V, hv, ht⟩ := hr
  obtain ⟨B, hsize, hb⟩ := usable_column hf hp ha hc hv ht hs.2.2.1 hbad
  have hgap : 2*(m*2^d)*(2^L*3^A.card) < (rows G p x A B).card * (bin (2^(d-1))).card * 2^A.card := by
    rw [hc]; exact hs.2.2.2.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize))
  obtain ⟨t, hrow, hdist, hneg⟩ := far_row hd (filter_subset _ _) hb hgap
  have htf := (mem_powerset.mp (mem_filter.mp hrow).1).trans ha
  refine ⟨x ∆ t, mem_filter.mpr ⟨hneg, splice hvalid hw hrow⟩, ?_⟩
  rw [symmDiff_symmDiff_cancel_left]
  exact ⟨htf, mem_Icc.mpr ⟨hdist, (card_le_card htf).trans (hf.le.trans hs.1)⟩⟩

#print axioms rich_encounter
end
end LocalAcceptance
