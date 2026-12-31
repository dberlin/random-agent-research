module

public import DenseHCVariance

@[expose] public section

namespace DenseHC.Factor.Sample
open Finset
open scoped Classical

variable {X I A : Type} [Fintype X] [Fintype I] [Fintype A] [Nonempty A]

noncomputable def weight (C : ℝ) (P : X → I → A → Prop) (s : Finset I) (t : I → A) (x : X) :=
  C ^ (s.filter fun i => P x i (t i)).card

omit [Fintype I] in
/-- At each output coordinate, fix the entire tape to keep the exponential
potential below twice its previous value. No enumeration of subsets or
independence between input entries is required. -/
theorem potential {C : ℝ} (pos : 0 < C) (P : X → I → A → Prop)
    (tail : ∀ x i, C * mass (P x i) ≤ 1) (s : Finset I) :
    ∃ t, (∑ x, weight C P s t x) ≤ Nat.card X * (2 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨fun _ => a,by simp [weight,Nat.card_eq_fintype_card]⟩
  | @insert i s hi ih =>
    obtain ⟨t,h⟩ := ih
    let W := weight C P s t
    let U := fun a x => W x * (1 + C * ind (P x i a))
    have avg (x : X) : mean (fun a => U a x) ≤ 2 * W x := by
      have nn : 0 ≤ W x := pow_nonneg pos.le _
      unfold U
      rw [mean_mul,mean_add,mean_const,mean_mul]
      change W x * (1 + C * mass (P x i)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (tail x i) nn]
    obtain ⟨a,ha⟩ := some_le (fun a => ∑ x, U a x)
    rw [mean_sum] at ha
    have bound := ha.trans (sum_le_sum (s := univ) fun x _ => avg x)
    rw [← mul_sum] at bound
    let t' : I → A := fun j => if j = i then a else t j
    refine ⟨t',?_⟩
    have compare (x : X) : weight C P (insert i s) t' x ≤ U a x := by
      have same : s.filter (fun j => P x j (t' j)) = s.filter (fun j => P x j (t j)) := by
        apply filter_congr
        intro j hj
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simp [t',ne]
      have tn : t' i = a := by simp [t']
      have miss : i ∉ s.filter (fun j => P x j (t j)) := fun mem => hi (mem_filter.mp mem).1
      have nn : 0 ≤ W x := pow_nonneg pos.le _
      rw [weight,filter_insert,same,tn]
      by_cases hit : P x i a
      · rw [ite_eq_left hit,card_insert_of_notMem miss,pow_succ]
        change W x * C ≤ W x * (1 + C * ind (P x i a))
        rw [ind,ite_eq_left hit]; linarith only [nn]
      · rw [ite_eq_right hit]
        change W x ≤ W x * (1 + C * ind (P x i a))
        simp [ind,hit]
    rw [card_insert_of_notMem hi,pow_succ]
    refine (sum_le_sum (s := univ) (fun x _ => compare x)).trans (bound.trans ?_)
    unfold W
    linarith only [h]

theorem universal {D h : ℕ} {δ : ℝ} (width : Nat.card X ≤ 2 ^ (D * Nat.card I))
    (scale : D + (1 : ℝ) ≤ h * δ) (hp : 0 < h) (P : X → I → A → Prop)
    (tail : ∀ x i, (2 : ℝ) ^ h * mass (P x i) ≤ 1) :
    ∃ t : I → A, ∀ x, size (fun i => P x i (t i)) ≤ δ * Nat.card I := by
  obtain ⟨t,ht⟩ := potential (by positivity : (0 : ℝ) < 2 ^ h) P tail univ
  refine ⟨t,fun x => ?_⟩
  have w : (Nat.card X : ℝ) ≤ 2 ^ (D * Nat.card I) := by exact_mod_cast width
  have le := (single_le_sum (f := weight ((2 : ℝ) ^ h) P univ t)
    (fun _ _ => pow_nonneg (by positivity) _) (mem_univ x)).trans ht
  rw [weight,card_univ,← Nat.card_eq_fintype_card,← pow_mul] at le
  have count := le.trans (mul_le_mul_of_nonneg_right w (by positivity))
  rw [← pow_add] at count
  have powers := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp count
  have real : (h : ℝ) * size (fun i => P x i (t i)) ≤ D * (Nat.card I : ℝ) + Nat.card I := by
    rw [size_nat,Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact_mod_cast powers
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < h by exact_mod_cast hp)
  linarith only [real,mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (Nat.card I))]

/-- For every given finite family of at most exponentially many tests per
output array, choose constant-length tapes once, simultaneously for all tests.
The tape at one position may be reused over all inputs, not redrawn per input. -/
theorem fixed {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) (D : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (X I A : Type) [Fintype X] [Fintype I] [Fintype A] [Nonempty A],
      Nat.card X ≤ 2 ^ (D * Nat.card I) → ∀ P : X → I → A → Prop,
      ∃ t : I → Fin r → A, ∀ x,
        size (fun i => ε ≤ |mass (fun j => P x i (t i j)) - mass (P x i)|) ≤ δ * Nat.card I := by
  obtain ⟨h,hh⟩ := exists_nat_gt (((D : ℝ) + 1) / δ)
  have hp : 0 < h := by exact_mod_cast lt_trans (by positivity : 0 < ((D : ℝ) + 1) / δ) hh
  obtain ⟨r,rp,tail⟩ := enough_trials ep (by positivity : (0 : ℝ) < 2 ^ h)
  refine ⟨r,rp,?_⟩
  intro Y J U _ _ _ _ width P
  let Q : Y → J → (Fin r → U) → Prop :=
    fun x i t => ε ≤ |mass (fun j => P x i (t j)) - mass (P x i)|
  have rare : ∀ x i, (2 : ℝ) ^ h * mass (Q x i) ≤ 1 := fun x i => tail U (P x i)
  exact universal (X := Y) (I := J) (A := Fin r → U) (D := D) (h := h) (δ := δ)
    width ((div_lt_iff₀ dp).mp hh).le hp Q rare

end DenseHC.Factor.Sample
