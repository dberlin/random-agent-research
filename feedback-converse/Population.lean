module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Adversarial Z-channel. Histories are stored newest bit first. -/
namespace Feedback
open Finset

abbrev Word := List Bool
abbrev Strategy := Word → Bool

def legal (f : Strategy) : Word → Bool
  | [] => true
  | y :: w => legal f w && (!y || f w)

def misses (f : Strategy) : Word → ℕ
  | [] => 0
  | y :: w => misses f w + if f w && !y then 1 else 0

theorem misses_le (f : Strategy) (w : Word) : misses f w ≤ w.length := by
  induction w with
  | nil => simp [misses]
  | cons y w ih => simp only [misses, List.length_cons]; split <;> omega

def after (f : Strategy) (w : Word) : Strategy := fun v => f (v ++ w)

theorem legal_append (f : Strategy) (v w : Word) :
    legal f (v ++ w) = (legal f w && legal (after f w) v) := by
  induction v with
  | nil => simp [legal]
  | cons y v ih => simp only [List.cons_append, legal, ih, after, Bool.and_assoc]

theorem misses_append (f : Strategy) (v w : Word) :
    misses f (v ++ w) = misses f w + misses (after f w) v := by
  induction v with
  | nil => simp [misses]
  | cons y v ih =>
    simp only [List.cons_append, misses, ih, after, Nat.add_assoc]
    rfl

variable {X : Type} (S : Finset X) (F : X → Strategy)

/-- A list can contain every compatible message at every received word. -/
def Decodes (h e L : ℕ) : Prop := ∀ w : Word, w.length = h →
  (S.filter fun x => legal (F x) w = true ∧ misses (F x) w ≤ e).card ≤ L

def bucket (w : Word) (j : ℕ) :=
  S.filter fun x => legal (F x) w = true ∧ misses (F x) w = j

theorem residual {h e L b j : ℕ} (code : Decodes S F h e L) (w : Word)
    (len : w.length = b) (bh : b ≤ h) (je : j ≤ e) :
    Decodes (bucket S F w j) (fun x => after (F x) w) (h-b) (e-j) L := by
  intro v hv
  refine le_trans (card_le_card ?_) (code (v ++ w) (by rw [List.length_append, hv, len]; omega))
  intro x hx
  simp only [bucket, mem_filter] at hx
  obtain ⟨⟨hs, hw, hj⟩, hv', hm⟩ := hx
  rw [mem_filter, legal_append, misses_append, hw, hv', hj]
  exact ⟨hs, rfl, by omega⟩

def mass (a : ℚ) (f : Strategy) (w : Word) : ℚ :=
  if legal f w then a ^ misses f w else 0

theorem split_mass (a : ℚ) (f : Strategy) (w : Word) :
    mass a f (false :: w) + (1-a) * mass a f (true :: w) = mass a f w := by
  cases hw : legal f w <;> cases hf : f w <;> simp [mass, legal, misses, hw, hf, pow_succ]
  ring

/-- Pick the heavier child, without knowing a common error count yet. -/
theorem heavy (b : ℕ) (a : ℚ) (ha : a ≤ 1) :
    ∃ w : Word, w.length = b ∧ (S.card : ℚ) ≤ (2-a)^b * ∑ x ∈ S, mass a (F x) w := by
  induction b with
  | zero => exact ⟨[], rfl, by simp [mass, legal, misses]⟩
  | succ b ih =>
    obtain ⟨w, hw, h⟩ := ih
    let m := fun v => ∑ x ∈ S, mass a (F x) v
    have eq : m (false :: w) + (1-a) * m (true :: w) = m w := by
      unfold m
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun x _ => split_mass a (F x) w)
    have grow : ∃ y : Bool, m w ≤ (2-a) * m (y :: w) := by
      rcases le_total (m (true :: w)) (m (false :: w)) with hle | hle
      · exact ⟨false, by linarith only [eq, mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha)]⟩
      · exact ⟨true, by linarith only [eq, hle]⟩
    obtain ⟨y, hy⟩ := grow
    refine ⟨y :: w, by simp [hw], h.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (pow_nonneg (by linarith) _)

theorem partition_mass (w : Word) (a : ℚ) :
    (∑ x ∈ S, mass a (F x) w) =
      ∑ j ∈ range (w.length+1), a^j * ((bucket S F w j).card : ℚ) := by
  have term (j : ℕ) : a^j * ((bucket S F w j).card : ℚ) =
      ∑ x ∈ S, if legal (F x) w = true ∧ misses (F x) w = j then a^j else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single_of_mem (misses (F x) w) (mem_range.mpr (Nat.lt_succ_of_le (misses_le _ _)))]
  · simp [mass]
  · intro j _ hj; simp [Ne.symm hj]

theorem noiseless_bound {h e L : ℕ} (code : Decodes S F h e L) :
    (S.card : ℚ) ≤ 2^h * (L : ℚ) := by
  obtain ⟨w, hw, hm⟩ := heavy S F h 0 (by decide)
  rw [sub_zero] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let good := fun x => legal (F x) w = true ∧ misses (F x) w ≤ e
  calc
    _ ≤ ∑ x ∈ S, if good x then (1 : ℚ) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases h0 : misses (F x) w = 0
      · simp [mass, good, h0]
      · simp only [mass, zero_pow h0, ite_self]; split <;> norm_num
    _ ≤ (L : ℚ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast code w hw

theorem saturation {h e L : ℕ} (code : Decodes S F h e L) (he : h ≤ e) : S.card ≤ L := by
  have allZero (n : ℕ) (f : Strategy) : legal f (List.replicate n false) = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, legal, ih]
  refine le_trans (card_le_card ?_) (code (List.replicate h false) (List.length_replicate ..))
  intro x hx
  exact mem_filter.mpr ⟨hx, allZero _ _, (misses_le _ _).trans (by simpa using he)⟩

#print axioms residual
#print axioms heavy
#print axioms partition_mass
#print axioms noiseless_bound
#print axioms saturation
end Feedback
