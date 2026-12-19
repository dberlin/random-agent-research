module
public import Packing

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

namespace Family
variable {n : ℕ}

private abbrev Row (n : ℕ) := Bits n → Bool
private abbrev Seed (n : ℕ) := Fin n → Row n

/-- Each vertex of the binary prefix tree gets a single flip, shared by its
outgoing edges. The mask does not enter the encoder. -/
private def encode (q : Seed n) (x : Bits n) : Bits n :=
  fun i => q i (stamp i.castSucc x) ^^ x i

private lemma transmits (q : Seed n) : Transmits (encode q) := by
  intro i x y h
  simp [encode, (stamp_eq _ _ _).mpr h]

private def toggle (x : Bits n) (r : Row n) : Row n :=
  fun z => if z = x then !(r z) else r z

private lemma toggle_twice (x : Bits n) : Function.Involutive (toggle x) := by
  intro r
  funext z
  by_cases hz : z = x <;> simp [toggle, hz]

/-- Toggling one of two distinct entries pairs successes with failures. -/
private lemma half {x y : Bits n} (h : x ≠ y) (a b : Bool) :
    2 * (∑ r : Row n, if (r x ^^ a) = (r y ^^ b) then (1 : ℝ) else 0) =
      Fintype.card (Row n) := by
  let f (r : Row n) : ℝ := if (r x ^^ a) = (r y ^^ b) then 1 else 0
  have he : (∑ r, f (toggle x r)) = ∑ r, f r :=
    Equiv.sum_comp ((toggle_twice x).toPerm _) f
  have hp (r : Row n) : f r + f (toggle x r) = 1 := by
    simp only [f, toggle, ite_true, ite_eq_right h.symm]
    cases r x <;> cases r y <;> cases a <;> cases b <;> simp
  change 2 * (∑ r, f r) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  simp [hp]

private def out (m : Mask n) (x : Bits n) (i : Fin n) (r : Row n) : Bool :=
  if i ∈ m then r (stamp i.castSucc x) ^^ x i else false

private def hit (m : Mask n) (x y : Bits n) (i : Fin n) (r : Row n) : ℝ :=
  if out m x i r = out m y i r then 1 else 0

private lemma count (m : Mask n) (x y : Bits n) :
    (∑ q : Seed n, if observe m (encode q) x = observe m (encode q) y then (1 : ℝ) else 0) =
      ∏ i, ∑ r, hit m x y i r := by
  rw [Fintype.prod_sum (hit m x y)]
  apply sum_congr rfl
  intro q _
  simp only [hit, Fintype.prod_boole, funext_iff (f := observe m (encode q) x)]
  congr 1

private def scale (m : Mask n) (i : Fin n) : ℝ := if i ∈ m then 2 else 1

private lemma scale_prod (m : Mask n) : ∏ i, scale m i = (2 : ℝ) ^ m.card := by
  unfold scale
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

/-- At and after the longest common prefix, a revealed bit costs at least a
factor of two in the count. At the very first disagreement the count is zero. -/
private lemma row_bound (m : Mask n) (x y : Bits n) (t : Time n)
    (ht : ∀ u, Agrees u x y → u ≤ t) (i : Fin n) :
    scale m i * (∑ r, hit m x y i r) ≤
      (Fintype.card (Row n) : ℝ) * scale (m.filter fun j => j.val < t.val) i := by
  by_cases hi : i ∈ m
  case neg => simp [scale, hit, out, hi]
  by_cases hlt : i.val < t.val
  · have hcount : (∑ r, hit m x y i r) ≤ (Fintype.card (Row n) : ℝ) := by
      calc
        _ ≤ ∑ _ : Row n, (1 : ℝ) := sum_le_sum fun r _ => by unfold hit; split <;> norm_num
        _ = _ := by simp
    simp only [scale, mem_filter, hi, hlt, and_self, ite_true]
    linarith
  simp only [scale, mem_filter, hi, hlt, and_false, ite_false, ite_true, mul_one, hit, out]
  by_cases he : stamp i.castSucc x = stamp i.castSucc y
  · have hxy : x i ≠ y i := by
      intro hbit
      have ha : Agrees i.succ x y := by
        intro j hj
        change j.val < i.val + 1 at hj
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with hj' | hj'
        · exact (Fin.ext hj' : j = i) ▸ hbit
        · exact (stamp_eq _ _ _).mp he j hj'
      exact hlt (lt_of_lt_of_le Fin.castSucc_lt_succ (ht i.succ ha))
    simp [he, hxy]
  · exact (half he (x i) (y i)).le

private lemma prefix_bound (m : Mask n) (x y : Bits n) (t : Time n)
    (ht : ∀ u, Agrees u x y → u ≤ t) :
    (2 : ℝ)^m.card * (∑ q : Seed n, if observe m (encode q) x = observe m (encode q) y
      then (1 : ℝ) else 0) ≤ (Fintype.card (Seed n) : ℝ) * factor m t := by
  have hc : (Fintype.card (Seed n) : ℝ) = ∏ _ : Fin n, (Fintype.card (Row n) : ℝ) := by
    simp [Seed]
  rw [count, hc, factor, ← scale_prod, ← scale_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => row_bound m x y t ht i)
  exact mul_nonneg (by unfold scale; split <;> norm_num)
    (sum_nonneg fun r _ => by unfold hit; split <;> norm_num)

end Family

open Family in
/-- One finite family works simultaneously for every mask and word pair. -/
theorem family (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → Bits n → Bits n),
      (∀ i, Transmits (f i)) ∧ ∀ (m : Mask n) (x y : Bits n),
      (2 : ℝ)^m.card * (∑ i : I, if observe m (f i) x = observe m (f i) y then (1 : ℝ) else 0) ≤
        (Fintype.card I : ℝ) * ∑ t : Time n, if stamp t x = stamp t y then factor m t else 0 := by
  refine ⟨Seed n, inferInstance, inferInstance, encode, transmits, ?_⟩
  intro m x y
  let s := univ.filter fun t : Time n => Agrees t x y
  have hs : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, fun i hi => by simp at hi⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image s id hs
  have he := (stamp_eq t x y).mpr (mem_filter.mp ht).2
  apply (prefix_bound m x y t (fun u hu => hmax u (mem_filter.mpr ⟨mem_univ _, hu⟩))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := single_le_sum (f := fun u : Time n =>
    if stamp u x = stamp u y then factor m u else 0)
    (fun u _ => by unfold factor; split <;> positivity) (mem_univ t)
  rwa [ite_eq_left he] at h

end
end CriticalOverlap
