module

public import SpliceBound
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A X V G : Type} [Fintype X] [Fintype V] [Fintype G] {q : ℕ}

/-- The power-mean inequality on natural loads, by summing pairwise covariance. -/
private theorem load_power (a : G → ℕ) (k : ℕ) :
    (∑ g, a g)^(k+1) ≤ Fintype.card G ^ k * ∑ g, a g^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pair (i j : G) : a i * a j^(k+1) + a j * a i^(k+1) ≤
        a i * a i^(k+1) + a j * a j^(k+1) := by
      rcases le_total (a i) (a j) with h | h
      · nlinarith only [mul_le_mul_of_nonneg_right h (Nat.zero_le (a i^(k+1))),
          Nat.pow_le_pow_left h (k+1), h]
      · nlinarith only [mul_le_mul_of_nonneg_right h (Nat.zero_le (a j^(k+1))),
          Nat.pow_le_pow_left h (k+1), h]
    have cov : (∑ g, a g) * (∑ g, a g^(k+1)) ≤ Fintype.card G * ∑ g, a g^(k+1+1) := by
      have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at h
      simp only [Nat.cast_id, mul_left_comm _ (Fintype.card G), ← mul_sum] at h
      simp only [pow_succ' _ (k+1)]
      omega
    rw [pow_succ', pow_succ (Fintype.card G)]
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [mul_left_comm, mul_assoc]
    exact Nat.mul_le_mul_left _ cov

/-- A tuple with a common label determines that label as soon as there is a part. -/
private theorem box_runs (lab : A → G) (t : Finset A) (hv : 0 < Fintype.card V) :
    ∃ runs : Finset (V → A), t.card ^ Fintype.card V ≤
      Fintype.card G ^ (Fintype.card V - 1) * runs.card ∧
      ∀ w ∈ runs, ∃ g, ∀ v, w v ∈ t ∧ lab (w v) = g := by
  let fibre := fun g => t.filter (fun a => lab a = g)
  let run := fun p : Σ g, V → ↥(fibre g) => fun v => (p.2 v).val
  have inj : Function.Injective run := by
    rintro ⟨g,w⟩ ⟨g',w'⟩ eq
    have same (v) : (w v).val = (w' v).val := congrFun eq v
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hv
    have he : g = g' := (mem_filter.mp (w v).property).2.symm.trans
      ((congrArg lab (same v)).trans (mem_filter.mp (w' v).property).2)
    subst g'
    have hw : w = w' := funext fun i => Subtype.ext (same i)
    rw [hw]
  refine ⟨univ.image run, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_coe]
    have count : t.card = ∑ g, (fibre g).card :=
      card_eq_sum_card_fiberwise (f := lab) (t := univ) (fun _ _ => mem_univ _)
    have h := load_power (fun g => (fibre g).card) (Fintype.card V - 1)
    rw [Nat.sub_add_cancel hv, ← count] at h
    exact h
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact ⟨p.1, fun v => mem_filter.mp (p.2 v).property⟩

/-- Overlapping boxes may partition the coordinates differently. Each witness is
charged to one box; all crossings are counted against a single allowed set. -/
theorem box_bound [Nonempty X] (lab : A → G) (part : G → V → Finset X)
    (f : A → X → Bool) (s : Finset A) (allowed : Finset (X → Bool))
    (hv : 2 ≤ Fintype.card V) (hq : 1 ≤ q)
    (coh : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (q : ℤ)^2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (disj : ∀ g, Pairwise (fun i j => Disjoint (part g i) (part g j)))
    (cover : ∀ g, univ.biUnion (part g) = univ)
    (large : ∀ g v, (2 * Fintype.card V + 2) * Fintype.card X < q * (part g v).card)
    (cross : ∀ g (w : V → A), (∀ v, w v ∈ s ∧ lab (w v) = g) →
      ∃ h ∈ allowed, ∀ v, ∀ x ∈ part g v, h x = f (w v) x) :
    s.card ^ Fintype.card V ≤ (2 * (Fintype.card V * (2*q^2)) + 1) ^ Fintype.card V *
      Fintype.card G ^ (Fintype.card V - 1) * allowed.card * Fintype.card V ^ Fintype.card V := by
  let mask := fun v a => part (lab a) v
  obtain ⟨t,ts,price,clean⟩ := clean_subset f mask s hq hq coh
    (fun a _ v => Nat.mul_le_mul_left _ (card_le_univ (mask v a)))
  obtain ⟨runs,count,hr⟩ := box_runs lab t (V := V) (by omega)
  have fill (w) (hw : w ∈ runs) : ∃ h ∈ allowed, MaskSplice f mask q t w h := by
    obtain ⟨g,hg⟩ := hr w hw
    obtain ⟨h,ha,agree⟩ := cross g w (fun v => ⟨ts (hg v).1,(hg v).2⟩)
    have same (v) : mask v (w v) = part g v := by simp only [mask, (hg v).2]
    refine ⟨h,ha,fun v => (hg v).1, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [same, same]
      exact disj g hij
    · intro v
      rw [same]
      exact agree v
    · simp [same, cover]
    · intro v
      rw [same]
      exact large g v
  have bound := splice_count t runs allowed hq clean fill
  apply (Nat.pow_le_pow_left price _).trans
  rw [mul_pow]
  simp only [mul_assoc]
  exact Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ bound))

#check box_bound
#print axioms box_bound
end
end AdaptiveMCSP
