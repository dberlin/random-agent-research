module

public import Frozen
public import Alignment
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {t b : ℝ} {k l j : ℕ}

/-- Drop every selected mask meeting D, with its exact probability cost. -/
lemma toss_avoid {s D : Finset I} (sub : D ⊆ s) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f : Finset I → ℝ} (hf : ∀ R, 0 ≤ f R) :
    (1-t)^D.card * toss (s \ D) t f ≤ toss s t f := by
  induction D using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i D hi ih =>
    have mem := sub (mem_insert_self i D)
    have sm : D ⊆ s.erase i := fun x hx => mem_erase.mpr
      ⟨fun e => hi (e ▸ hx),sub (mem_insert_of_mem hx)⟩
    have eq : s \ insert i D = s.erase i \ D := by ext; simp; tauto
    have nonneg : 0 ≤ toss (s.erase i) t (fun R => f (insert i R)) := by
      have h := toss_mono (s := s.erase i) (f := fun _ => 0) (g := fun R => f (insert i R)) ht
        (fun R _ => hf _)
      rwa [toss_const] at h
    rw [eq,card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih sm) (sub_nonneg.mpr ht.2)).trans ?_
    have e := toss_insert (notMem_erase i s) t f
    rw [insert_erase mem] at e
    rw [e]; exact le_add_of_nonneg_right (mul_nonneg ht.1 nonneg)

variable [Fintype I] {S D : Finset I} {L : Set (Word I)}

/-- The signing on the signature itself is pinned. Require no proposal on the
other frozen sites; outside them this is exactly the modified law. -/
lemma freeze_more (ht : t ∈ Set.Icc (0:ℝ) 1) (sub : S ⊆ D) (x : Word I) (E : Set (Word I)) :
    (1-t)^(D.card-S.card) * frozen t D x E ≤ frozen t S x E := by
  let f := fun A R : Finset I => toss R (1/2) fun Z => bit (pin A x (resample x R Z) ∈ E)
  have eq (A : Finset I) (hA : S ⊆ A) (hD : A ⊆ D) :
      toss (univ \ (D \ S)) t (f A) = toss (univ \ (D \ S)) t (f D) := by
    apply toss_congr; intro R hr; apply toss_congr; intro Z _
    have same : pin A x (resample x R Z) = pin D x (resample x R Z) := by
      funext i
      by_cases ha : i ∈ A
      · simp [pin,ha,hD ha]
      by_cases hd : i ∈ D
      · have ne : i ∉ R := fun g => (mem_sdiff.mp (hr g)).2 (mem_sdiff.mpr ⟨hd,fun e => ha (hA e)⟩)
        simp [pin,ha,hd,resample,ne]
      · simp [pin,ha,hd]
    rw [same]
  have reduced : frozen t D x E = toss (univ \ (D \ S)) t (f D) := by
    rw [← toss_restrict]
    apply toss_congr; intro R _
    unfold f
    rw [← toss_restrict]
    apply toss_congr; intro Z _
    have e : pin D x (resample x R Z) = pin D x (resample x (R \ (D \ S)) (Z \ (D \ S))) := by
      funext i; by_cases g : i ∈ D <;> simp [pin,g,resample]
    rw [e]
  rw [reduced,← eq S (Subset.refl _) sub,← card_sdiff_of_subset sub]
  exact toss_avoid (subset_univ _) ht (fun R => toss_positive fun _ => bit_nonneg _)

/-- Freeze D before restricting the input. Its value here is always computed
in the original live chart, not in the pinned chart. -/
def signature (L : Set (Word I)) (D : Word I → Finset I) (n : ℕ) (S : Finset I) : Set (Word I) :=
  {x | x ∈ L ∧ S ⊆ D x ∧ (D x).card ≤ n}

variable {flags : Word I → Finset I}

lemma overlap_bound (flags : Word I → Finset I) (L : Set (Word I)) (n k : ℕ) :
    ∑ S ∈ powersetCard k (univ : Finset I), density (signature L flags n S) ≤
      (n.choose k : ℝ)*density L := by
  unfold density
  rw [fair_sum _ (fun S x => bit (x ∈ signature L flags n S)),← fair_mul]
  apply fair_mono
  intro x
  by_cases g : x ∈ L
  · rw [bit_true g,mul_one,bits_sum]
    have subset : ((powersetCard k univ).filter fun S => x ∈ signature L flags n S) ⊆ powersetCard k (flags x) := by
      intro S h
      obtain ⟨hk,hx⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨hx.2.1,(mem_powersetCard.mp hk).2⟩
    by_cases size : (flags x).card ≤ n
    · have h := card_le_card subset
      rw [card_powersetCard] at h
      exact_mod_cast h.trans (Nat.choose_le_choose k size)
    · have e : ((powersetCard k univ).filter fun S => x ∈ signature L flags n S) = ∅ := by
        ext; simp [signature,size]
      rw [e,card_empty,Nat.cast_zero]; positivity
  · simp [signature,g,bit]

/-- Upper bound on the full sum, with no postselection of the signature. -/
theorem signature_upper (ht : t ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (flags : Word I → Finset I) (n : ℕ)
    (cap : ∀ S : Finset I, S.card = k → ∀ a, density (cylinder L S a) ≤ b) :
    ∑ S ∈ powersetCard k (univ : Finset I), fair (fun x =>
      bit (x ∈ signature L flags n S) * frozen t S x (signature L flags n S)) ≤
        b^(t/2)*((n.choose k : ℝ)*density L) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (overlap_bound flags L n k) (Real.rpow_nonneg hb.1 _))
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  exact frozen_bound ht hb (fun _ hx => hx.1) (cap S (mem_powersetCard.mp hS).2)

end
end GeodesicConsensus
