module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

noncomputable section
open Finset
namespace Overlap

/-- A finite factorization with squared row norms on both sides at most `w`. -/
def Factor {X Y : Type} (M : X → Y → ℝ) (w : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
    (∀ x y, M x y = ∑ i, a x i * b y i) ∧
    (∀ x, ∑ i, (a x i)^2 ≤ w) ∧ (∀ y, ∑ i, (b y i)^2 ≤ w)

namespace Factor
variable {X Y : Type} {M N : X → Y → ℝ} {w v : ℝ}

theorem mono (h : Factor M w) (hw : w ≤ v) : Factor M v := by
  obtain ⟨I, f, a, b, eq, ha, hb⟩ := h
  exact ⟨I, f, a, b, eq, fun x => (ha x).trans hw, fun y => (hb y).trans hw⟩

theorem zero : Factor (fun (_ : X) (_ : Y) => 0) 0 := by
  refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩ <;> simp

theorem one : Factor (fun (_ : X) (_ : Y) => 1) 1 := by
  refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1, ?_, ?_, ?_⟩ <;> simp

theorem rectangle (L : X → Prop) (R : Y → Prop) [DecidablePred L] [DecidablePred R] :
    Factor (fun x y => if L x ∧ R y then 1 else 0) 1 := by
  refine ⟨Unit, inferInstance, fun x _ => if L x then 1 else 0,
    fun y _ => if R y then 1 else 0, ?_, ?_, ?_⟩
  · intro x y; by_cases h : L x <;> simp [h]
  · intro x; by_cases h : L x <;> simp [h]
  · intro y; by_cases h : R y <;> simp [h]

theorem add (h : Factor M w) (g : Factor N v) :
    Factor (fun x y => M x y + N x y) (w + v) := by
  obtain ⟨I, _, a, b, e, p, q⟩ := h
  obtain ⟨J, _, c, d, f, r, s⟩ := g
  refine ⟨I ⊕ J, inferInstance, fun x => Sum.elim (a x) (c x),
    fun y => Sum.elim (b y) (d y), ?_, ?_, ?_⟩
  · intro x y; simp only [Fintype.sum_sum_type, e, f, Sum.elim_inl, Sum.elim_inr]
  · intro x; rw [Fintype.sum_sum_type]; exact add_le_add (p x) (r x)
  · intro y; rw [Fintype.sum_sum_type]; exact add_le_add (q y) (s y)

private lemma tensor {I J : Type} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ)
    (ha : ∑ i, (a i)^2 ≤ w) (hb : ∑ j, (b j)^2 ≤ v) :
    ∑ ij : I × J, (a ij.1 * b ij.2)^2 ≤ w * v := by
  rw [Fintype.sum_prod_type]
  simp only [mul_pow, ← mul_sum, ← sum_mul]
  exact mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans ha)

theorem mul (h : Factor M w) (g : Factor N v) :
    Factor (fun x y => M x y * N x y) (w * v) := by
  obtain ⟨I, _, a, b, e, p, q⟩ := h
  obtain ⟨J, _, c, d, f, r, s⟩ := g
  refine ⟨I × J, inferInstance, fun x ij => a x ij.1 * c x ij.2,
    fun y ij => b y ij.1 * d y ij.2, ?_, fun x => tensor _ _ (p x) (r x),
    fun y => tensor _ _ (q y) (s y)⟩
  intro x y
  simp only [Fintype.sum_prod_type, e, f, sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem neg (h : Factor M w) : Factor (fun x y => -(M x y)) w := by
  obtain ⟨I, t, a, b, e, p, q⟩ := h
  refine ⟨I, t, fun x i => -(a x i), b, ?_, ?_, q⟩
  · simp only [e, neg_mul, sum_neg_distrib, implies_true]
  · simpa only [neg_sq] using p

theorem scale (h : Factor M w) {t : ℝ} (ht : 0 ≤ t) :
    Factor (fun x y => t * M x y) (t * w) := by
  obtain ⟨I, _, a, b, e, p, q⟩ := h
  refine ⟨I, inferInstance, fun x i => √t * a x i, fun y i => √t * b y i, ?_, ?_, ?_⟩
  · intro x y; simp only [e, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt ht]
  · intro x; simp only [mul_pow, Real.sq_sqrt ht, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (p x) ht
  · intro y; simp only [mul_pow, Real.sq_sqrt ht, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (q y) ht

theorem sum {I : Type} {s : Finset I} {A : I → X → Y → ℝ} {r : I → ℝ}
    (h : ∀ i ∈ s, Factor (A i) (r i)) :
    Factor (fun x y => ∑ i ∈ s, A i x y) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Factor

/-- Double-angle recurrence and normalized Fejér product, of order `2^l`. -/
def wave : ℕ → ℝ → ℝ
  | 0, t => 1 + -(2 * t)
  | l+1, t => 2 * (wave l t * wave l t) + -1

def fejer : ℕ → ℝ → ℝ
  | 0, _ => 1
  | l+1, t => fejer l t * ((1/2) * (1 + wave l t))

lemma wave_range (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    -1 ≤ wave l t ∧ wave l t ≤ 1 := by
  induction l with
  | zero => simp only [wave]; constructor <;> linarith
  | succ l ih =>
    rw [wave]; constructor <;> nlinarith [sq_nonneg (wave l t)]

lemma fejer_zero (l : ℕ) : fejer l 0 = 1 := by
  have h : wave l 0 = 1 ∧ fejer l 0 = 1 := by
    induction l with
    | zero => norm_num [wave, fejer]
    | succ l ih => norm_num [wave, fejer, ih.1, ih.2]
  exact h.2

lemma fejer_identity (l : ℕ) (t : ℝ) :
    2 * ((2:ℝ)^l)^2 * t * fejer l t = 1 - wave l t := by
  induction l with
  | zero => simp only [wave, fejer]; ring
  | succ l ih =>
    rw [fejer, wave, pow_succ]
    linear_combination 2 * (1 + wave l t) * ih

/-- Both costs grow at most by a constant times the square at each doubling. -/
theorem kernel_factor {X Y : Type} {M : X → Y → ℝ} {r : ℝ}
    (h : Factor M r) (hr : 1 ≤ r) (l : ℕ) :
    Factor (fun x y => wave l (M x y)) ((16*r)^(2^l : ℕ) / 4) ∧
    Factor (fun x y => fejer l (M x y)) ((16*r)^(2^l : ℕ) / 4) := by
  induction l with
  | zero =>
    simp only [wave, fejer, pow_zero, pow_one]
    exact ⟨(Factor.one.add (h.scale (by norm_num : (0:ℝ) ≤ 2)).neg).mono (by linarith),
      Factor.one.mono (by linarith)⟩
  | succ l ih =>
    have hp : 1 ≤ (16*r)^(2^l : ℕ) / 4 := by
      have h1 : (16*r)^1 ≤ (16*r)^(2^l : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by exact Nat.one_le_pow l 2 (by decide))
      rw [pow_one] at h1; linarith
    rw [pow_succ, pow_mul]
    constructor
    · exact (((ih.1.mul ih.1).scale (by norm_num : (0:ℝ) ≤ 2)).add Factor.one.neg).mono
        (by nlinarith)
    · exact (ih.2.mul ((Factor.one.add ih.1).scale (by norm_num : (0:ℝ) ≤ 1/2))).mono
        (by nlinarith)

/-- Rank `j+1` is charged against a telescoping difference. -/
lemma loser_bound {B C : ℝ} {l j : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hu : C * B ≤ ((2:ℝ)^l)^2) (hj : (j:ℝ) + 1 ≤ B) :
    fejer l (((j:ℝ)+1)/B)^2 ≤
      2/C^2 * (1/((j:ℝ)+1) - 1/((j:ℝ)+2)) := by
  have hq : 0 < (j:ℝ)+1 := by positivity
  have hw := wave_range l (div_nonneg hq.le hb.le) ((div_le_one hb).mpr hj)
  have hi := fejer_identity l (((j:ℝ)+1)/B)
  have hf : 0 ≤ fejer l (((j:ℝ)+1)/B) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * ((2:ℝ)^l)^2 * (((j:ℝ)+1)/B) by positivity)
    linarith
  have hs : C * ((j:ℝ)+1) * fejer l (((j:ℝ)+1)/B) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hu (mul_nonneg (div_nonneg hq.le hb.le) hf)
    have he : C * B * ((((j:ℝ)+1)/B) * fejer l (((j:ℝ)+1)/B)) =
        C * ((j:ℝ)+1) * fejer l (((j:ℝ)+1)/B) := by field_simp
    rw [he] at hm; linarith
  calc
    _ ≤ (1/(C*((j:ℝ)+1)))^2 := by
      apply pow_le_pow_left₀ hf
      exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    _ ≤ _ := by field_simp; linarith

theorem total_bound {B : ℕ} {C : ℝ} {l : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hu : C * B ≤ ((2:ℝ)^l)^2) :
    ∑ j ∈ range (B+1), fejer l ((j:ℝ)/B)^2 ≤ 1 + 2/C^2 := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_div, fejer_zero, one_pow, Nat.cast_add, Nat.cast_one]
  let f (j : ℕ) := 1/((j:ℝ)+1)
  have h : ∑ j ∈ range B, fejer l (((j:ℝ)+1)/B)^2 ≤
      ∑ j ∈ range B, 2/C^2 * (f j - f (j+1)) := by
    apply sum_le_sum; intro j hj
    have hle : (j:ℝ)+1 ≤ B := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    have h' := loser_bound (by positivity) hc hu hle
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h'
  rw [← mul_sum, sum_range_sub'] at h
  have hz : f 0 = 1 := by norm_num [f]
  have hp : 0 ≤ f B := by unfold f; positivity
  rw [hz] at h
  linarith [mul_nonneg (show 0 ≤ 2/C^2 by positivity) hp]

end Overlap
