module

public import InfBlocks

/-! Refinement and the equal-count pigeonhole argument. We descend from the
single root block. The variables not yet charged have a strictly larger
number of occupied blocks at each descent. -/

@[expose] public section
namespace LevelOne.Inf.Frag
noncomputable section
open Finset Real
variable {n : ℕ} {u : Frag n} {s C M : ℝ} {L K : List (Frag n)} {V : Finset (Fin n)}

/-- The list of children of each old block must be a partition of *that*
block, not just any partition with matching variable counts. -/
inductive Refines (s : ℝ) : List (Frag n) → List (Frag n) → Prop where
  | nil : Refines s [] []
  | cons {u L P K} : Partition s u P → Refines s L K → Refines s (u :: L) (P ++ K)

theorem refine_at (hs : 1 ≤ s) (h : ∀ u ∈ L, u.ports ≤ 1) :
    ∃ K, Refines s L K ∧ (K.length : ℝ) * s ≤ L.length * s + 4 * mass size L := by
  induction L with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons u L ih =>
    obtain ⟨P, hp, p⟩ := decompose hs u (h u (by simp))
    obtain ⟨K, hk, k⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨P ++ K, .cons hp hk, ?_⟩
    simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one, mass_cons]
    linarith

theorem Refines.valid (h : Refines s L K) : ∀ u ∈ K, 0 < u.size ∧ (u.size : ℝ) ≤ s ∧ u.ports ≤ 1 := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro v hv; rcases List.mem_append.mp hv with e | e
    · exact hp.valid v e
    · exact ih v e

theorem Refines.size_eq (h : Refines s L K) : mass size K = mass size L := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [hp.size_eq, ih]

theorem Refines.occ_eq (h : Refines s L K) (i : Fin n) : mass (occ i) K = mass (occ i) L := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [hp.occ_eq, ih]

theorem Refines.increase (h : Refines s L K) (i : Fin n) : mass (used i) L ≤ mass (used i) K := by
  induction h with
  | nil => exact le_rfl
  | cons hp _ ih => rw [mass_cons, mass_append]; exact Nat.add_le_add (hp.increase i) ih

def Covers (f : Fn n) (L : List (Frag n)) :=
  ∀ x y, f x ≠ f y → ∃ u ∈ L, ∃ b, u.run x b ≠ u.run y b

theorem Refines.covers {f : Fn n} (h : Refines s L K) (cov : Covers f L) : Covers f K := by
  intro x y e
  obtain ⟨u, hm, b, hb⟩ := cov x y e
  clear cov
  induction h with
  | nil => simp at hm
  | cons hp _ ih =>
    rcases List.mem_cons.mp hm with rfl | hh
    · obtain ⟨v, hv, h'⟩ := hp.detect x y b hb
      exact ⟨v, List.mem_append_left _ hv, h'⟩
    obtain ⟨v, hv, h'⟩ := ih hh
    exact ⟨v, List.mem_append_right _ hv, h'⟩

def cost (V : Finset (Fin n)) (u : Frag n) :=
  (∑ i ∈ V, influence (fun x => u.run x false) i) + ∑ i ∈ V, influence (fun x => u.run x true) i

private theorem covered_sum {f : Fn n} (cov : Covers f L) (V : Finset (Fin n)) :
    ∑ i ∈ V, influence f i ≤ mass (cost V) L := by
  let w (i : Fin n) (x : Cube n) (u : Frag n) :=
    diff (fun y => u.run y false) i x + diff (fun y => u.run y true) i x
  have wn (i : Fin n) (x : Cube n) (u : Frag n) : 0 ≤ w i x u :=
    add_nonneg (diff_nonneg ..) (diff_nonneg ..)
  have nn (i : Fin n) (x : Cube n) (P : List (Frag n)) : 0 ≤ mass (w i x) P := by
    induction P with
    | nil => exact le_rfl
    | cons a P ih => rw [mass_cons]; exact add_nonneg (wn ..) ih
  have le (i : Fin n) (x : Cube n) (u : Frag n) (P : List (Frag n)) (h : u ∈ P) :
      w i x u ≤ mass (w i x) P := by
    induction P with
    | nil => simp at h
    | cons a P ih =>
      rw [mass_cons]; rcases List.mem_cons.mp h with rfl | h
      · exact le_add_of_nonneg_right (nn ..)
      · exact le_add_of_nonneg_of_le (wn ..) (ih h)
  have pt (i : Fin n) (x : Cube n) : diff f i x ≤ mass (w i x) L := by
    unfold diff; split
    · exact nn ..
    next h =>
      obtain ⟨u, hm, b, hb⟩ := cov x (toggle i x) h
      refine le_trans ?_ (le i x u L hm)
      cases b <;> simp [w, diff, hb] <;> split <;> norm_num
  refine (sum_le_sum (s := V) fun i _ => expect_le_expect fun x _ => pt i x).trans_eq ?_
  clear cov pt
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [mass_cons, expect_add_distrib, sum_add_distrib, ih]
    simp only [w, cost, influence, expect_add_distrib, sum_add_distrib]

/-- The total child budget is the number of fine blocks; the variance term
is charged once per coarse block. Equality of the occupancy counts forces
separation locally, even when different coarse blocks reuse variables. -/
theorem Refines.estimate (h : Refines s L K) (hs : 1 ≤ s) (hc : 0 < C) (H : VarianceBound C)
    (same : ∀ i ∈ V, mass (used i) L = mass (used i) K) {z : ℝ} (hz : 0 < z) :
    z^2 * mass (cost V) L ≤ 2 * C * sqrt s * (z^3 * L.length + 4 * K.length) := by
  induction h with
  | nil => simp
  | @cons u L P K hp hk ih =>
    have e (i) (hi : i ∈ V) := same i hi
    simp only [mass_cons, mass_append] at e
    have sep : Separate V P := by
      intro i hi
      have := e i hi
      have := hk.increase i
      have hu : used i u ≤ 1 := by unfold used; split <;> omega
      omega
    have tail := ih fun i hi => by have := e i hi; have := hp.increase i; have := hk.increase i; omega
    simp only [mass_cons, cost, List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one] at tail ⊢
    linarith only [tail, hp.local_bound hs hc H sep false hz, hp.local_bound hs hc H sep true hz]

/-- State of a genuine level of the nested decomposition. -/
structure Layer (f : Formula n) (s : ℝ) (L : List (Frag n)) : Prop where
  size_eq : mass size L = f.leaves
  occ_eq : ∀ i, mass (occ i) L = f.reads i
  valid : ∀ u ∈ L, 0 < u.size ∧ (u.size : ℝ) ≤ s ∧ u.ports ≤ 1
  count : (L.length : ℝ) * s ≤ 10 * f.leaves
  covers : Covers f.eval L

theorem root (f : Formula n) : Layer f f.leaves [tree f] := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · simpa using leaves_pos f
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one];
    linarith [Nat.cast_nonneg (α := ℝ) f.leaves]
  · intro x y e; exact ⟨tree f, by simp, false, by simpa⟩

theorem Layer.descend {f : Formula n} {t : ℝ} (h : Layer f t L) (hs : 1 ≤ s) (ht : 2*s ≤ t) :
    ∃ K, Refines s L K ∧ Layer f s K := by
  obtain ⟨K, hk, e⟩ := refine_at hs fun u hu => (h.valid u hu).2.2
  refine ⟨K, hk, hk.size_eq.trans h.size_eq, fun i => (hk.occ_eq i).trans (h.occ_eq i),
    hk.valid, ?_, hk.covers h.covers⟩
  rw [h.size_eq] at e
  linarith [h.count, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L.length),
    Nat.cast_nonneg (α := ℝ) f.leaves]

/-- A full nested decomposition is generated by successive uses of `descend`;
this recursive statement also records every refinement, independently of
the analytic estimate. -/
inductive Nested (f : Formula n) (scale : ℕ → ℝ) : ℕ → List (Frag n) → Prop where
  | base {L : List (Frag n)} : Layer f (scale 0) L → Nested f scale 0 L
  | step {j : ℕ} {L K : List (Frag n)} : Layer f (scale (j+1)) L → Refines (scale j) L K →
      Nested f scale j K → Nested f scale (j+1) L

theorem nested {f : Formula n} {scale : ℕ → ℝ} {r : ℕ} (h : Layer f (scale r) L)
    (sp : ∀ j < r, 1 ≤ scale j ∧ 2 * scale j ≤ scale (j+1)) : Nested f scale r L := by
  induction r generalizing L with
  | zero => exact .base h
  | succ j ih =>
    obtain ⟨hs, ht⟩ := sp j (by omega)
    obtain ⟨K, hk, hK⟩ := h.descend hs ht
    exact .step h hk (ih hK (fun i hi => sp i (by omega)))

theorem Nested.layer {f : Formula n} {scale : ℕ → ℝ} {r : ℕ} (h : Nested f scale r L) :
    Layer f (scale r) L := by cases h with | base h => exact h | step h _ _ => exact h

/-- A one-step scalar budget for the chosen scales. -/
def ScaleBound (scale : ℕ → ℝ) (M B : ℝ) (j : ℕ) :=
  1 ≤ scale j ∧ ∃ z : ℝ, 0 < z ∧ ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p * scale (j+1) ≤ 10*M →
    q * scale j ≤ 10*M → 2 * sqrt (scale j) * (z^3*p + 4*q) ≤ z^2 * B

theorem Nested.charge {f : Formula n} {scale : ℕ → ℝ} {r : ℕ} {B : ℝ}
    (h : Nested f scale r L) (hc : 0 < C) (H : VarianceBound C)
    (bounds : ∀ j < r, ScaleBound scale f.leaves B j)
    (reads : ∀ i ∈ V, f.reads i < mass (used i) L + r) :
    ∑ i ∈ V, influence f.eval i ≤ r * (C*B) := by
  induction h generalizing V with
  | @base L h =>
    have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have t := (count_range i L).1
      rw [h.occ_eq] at t
      have := reads i hi; omega
    simp [e]
  | @step j L K layer ref below ih =>
    obtain ⟨hs, z, hz, gz⟩ := bounds j (by omega)
    let eqv (i : Fin n) := mass (used i) L = mass (used i) K
    have rest := ih (V := V.filter fun i => ¬eqv i) (fun i hi => bounds i (by omega)) (by
      intro i hi
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      unfold eqv at e
      have := ref.increase i; have := reads i hi; omega)
    have now : ∑ i ∈ V with eqv i, influence f.eval i ≤ C*B := by
      refine (covered_sum layer.covers _).trans ?_
      apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
      refine (ref.estimate hs hc H (fun i hi => (mem_filter.mp hi).2) hz).trans ?_
      have e := gz L.length K.length (by positivity) (by positivity) layer.count below.layer.count
      linarith only [mul_le_mul_of_nonneg_left e hc.le]
    rw [← sum_filter_add_sum_filter_not V eqv]
    push_cast; linarith

end
end LevelOne.Inf.Frag
