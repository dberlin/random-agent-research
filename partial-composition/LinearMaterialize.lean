module
public import LinearRadix
public import LinearPlan

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N n : ℕ} {l : List ℕ} {P : Printed n}

/-- Store each intermediate vector once. Charge one write per new literal,
    excluding the initial seed. Repeated occurrences keep separate positions. -/
def materialize (v : Valid N) : (l : List ℕ) → Choices N l →
    Vector ℕ (groups N ^ l.length) × ℕ
  | [], c => (Vector.ofFn fun _ => Bool.toNat c, 0)
  | t :: l, c =>
    let old := materialize v l c.1
    let next := Vector.ofFn fun j : Fin (groups N ^ (t :: l).length) =>
      let p := position N (t :: l) j
      let i := old.1[((position N l).symm p.1).val]
      let a := c.2 p.1
      (flatten N t (weight (bits N) l) ((a.1,()),p.2,symbol v t i a.2 p.2)).val
    (next, old.2 + next.size)

theorem materialize_spec (v : Valid N) (l : List ℕ) (c : Choices N l) :
    (materialize v l c).2 = lookups N l ∧
    ∀ j : Fin (groups N ^ l.length),
      (materialize v l c).1[j.val] = keyAt v l c (position N l j) := by
  induction l with
  | nil => simp [materialize, lookups, keyAt]
  | cons t l ih =>
    obtain ⟨writes, keys⟩ := ih c.1
    constructor
    · simp only [materialize, Vector.size, writes, lookups, List.length_cons]
    · intro j
      simp only [materialize, Vector.getElem_ofFn, Fin.eta, keyAt]
      rw [keys, Equiv.apply_symm_apply]

private theorem weight_pos (a : ℕ) (l : List ℕ) : 0 < weight a l := by
  cases l <;> simp only [weight, alphabet, degree] <;> positivity

private theorem radix_lower (N t : ℕ) (l : List ℕ) :
    (2^(2*t+23))^groups N ≤ radix N t l := by
  have half : alphabet t / 2 = 2^(2*t+23) := by
    rw [alphabet, show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [radix, half]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_mul_of_pos_left _ (weight_pos _ _))

private theorem count_pos (N : ℕ) (l : List ℕ) : 0 < termCount N l := by
  induction l with
  | nil => simp [termCount]
  | cons t l ih =>
    have r : 0 < radix N t l := lt_of_lt_of_le (by positivity) (radix_lower N t l)
    rw [termCount]; positivity

/-- The last stage alone allows 31 independent bits per final occurrence. -/
theorem count_lower (N : ℕ) (head : l.head? = some 4) :
    2^(31 * groups N ^ l.length) ≤ termCount N l := by
  cases l with
  | nil => contradiction
  | cons t l =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst t
    rw [List.length_cons, pow_succ', ← mul_assoc, pow_mul, pow_mul, termCount]
    exact (Nat.pow_le_pow_left (radix_lower N 4 l) _).trans
      (Nat.le_mul_of_pos_left _ (count_pos N l))

theorem Access.resources (a : Access N l P) (large : 16 ≤ depth N)
    (head : l.head? = some 4) (fit : Fits N l) (size : P.size ≤ 2^(80 * P.width)) :
    P.width = groups N ^ l.length ∧ P.terms.card = termCount N l ∧
    2^(31 * P.width) ≤ termCount N l ∧ termCount N l ≤ 2^(80 * P.width) ∧
    lookups N l ≤ 2 * P.width ∧ P.width ≤ N := by
  have w : P.width = groups N ^ l.length := by
    exact (Fintype.card_congr ((position N l).trans a.place)).symm.trans (Fintype.card_fin _)
  have upper : P.terms.card ≤ P.size :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  obtain ⟨writes, bound⟩ := lookup_bound large fit
  refine ⟨w, a.count, ?_, a.count.symm.le.trans (upper.trans size), ?_, ?_⟩
  · rw [w]; exact count_lower N head
  · rw [w]; exact writes
  · rw [w]; omega

/-- One integer produces the complete vector in the same order as `entry`. -/
theorem materialize_entry (v : Valid N) (l : List ℕ) (i : Fin (termCount N l)) :
    materialize v l (unpack N l i) = (Vector.ofFn (entry v l i).2, lookups N l) := by
  obtain ⟨writes, keys⟩ := materialize_spec v l (unpack N l i)
  refine Prod.ext ?_ writes
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  exact keys ⟨j,hj⟩

/-- Apply the bounds directly to the schedule and witness in `linear_degree`. -/
theorem Access.scheduled (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (size : P.size ≤ 2^(80 * P.width)) (v : Valid N) :
    P.terms.card = termCount N (plan N) ∧
    2^(31 * P.width) ≤ P.terms.card ∧ P.terms.card ≤ 2^(80 * P.width) ∧
    ∀ i : Fin (termCount N (plan N)),
      (materialize v (plan N) (unpack N (plan N) i)).2 ≤ 2 * P.width := by
  obtain ⟨_, _, head, _, _, total, _⟩ := plan_spec large
  obtain ⟨_, count, low, high, writes, _⟩ := a.resources large head total.le size
  refine ⟨count, low.trans_eq count.symm, count.le.trans high, fun i => ?_⟩
  exact (materialize_spec v _ _).1.le.trans writes

#check Access.scheduled
#print axioms Access.scheduled

#check materialize_entry
#print axioms materialize_entry
#check count_lower
#print axioms count_lower
#check Access.resources
#print axioms Access.resources
end PartialComposition.Secret.Linear
