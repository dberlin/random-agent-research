module
public import CriticalRates

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Finset
open scoped Classical

variable (s : CriticalSource)

private lemma prefix_score (a b : ℕ) (m : Mask (a+b)) (x : Bits a) (y : Bits b)
    (t : Time (a+b)) (u : Time a) (htu : t.val = u.val) :
    score (s.law (a+b)) m (Fin.append x y) t =
      score (s.law a) (m.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn) x u := by
  apply neg_injective
  rw [← prefix_steps, ← prefix_steps, sum_filter, Fin.sum_univ_add, sum_filter]
  have hs (i : Fin b) : ¬ a + i.val < u.val := by omega
  simp [hs, letters, htu, mem_preimage]

private lemma prefix_record (a b : ℕ) (m : Mask (a+b)) (x : Bits a) (y : Bits b) :
    Record (s.law (a+b)) m ⟨a, by omega⟩ (Fin.append x y) ↔
      Record (s.law a) (m.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn)
        (Fin.last a) x := by
  have last := s.prefix_score a b m x y ⟨a, by omega⟩ (Fin.last a) rfl
  constructor
  · intro h t ht
    change t.val < a at ht
    have h' := h ⟨t.val, by omega⟩ (show t.val < a from ht)
    rwa [s.prefix_score a b m x y _ t rfl, last] at h'
  · intro h t ht
    change t.val < a at ht
    rw [s.prefix_score a b m x y t ⟨t.val, by omega⟩ rfl, last]
    exact h _ ht

/-- A record at the split only depends on the prefix mask. The unused input suffix
integrates to one, including when either side of the split is empty. -/
theorem prefix_prob (a b : ℕ) (m : Mask (a+b)) :
    prob (s.law (a+b)) (Record (s.law (a+b)) m ⟨a, by omega⟩) =
      prob (s.law a) (Record (s.law a)
        (m.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn) (Fin.last a)) := by
  have hm (x : Bits a) (y : Bits b) : mass (s.law (a+b)) (Fin.append x y) =
      mass (s.law a) x * mass (s.law b) y := by
    rw [mass, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, mass, law]
  rw [prob, prob, ← Equiv.sum_comp (Fin.appendEquiv (α := Bool) a b), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y : Bits b, if Record (s.law (a+b)) m ⟨a, by omega⟩ (Fin.append x y) then
    mass (s.law (a+b)) (Fin.append x y) else 0) = _
  simp only [prefix_record, hm, sum_ite_irrel, ← mul_sum, mass_sum, mul_one, sum_const_zero]

private lemma reverse_avg {α : Type} [Fintype α] (p : Walk α) (n : ℕ)
    (f : (Fin n → α) → ℝ) : p.avg n f = p.avg n (fun x => f (fun i => x i.rev)) := by
  let e : Equiv.Perm (Fin n → α) :=
    ⟨fun x i => x i.rev, fun x i => x i.rev, by intro x; funext i; simp,
      by intro x; funext i; simp⟩
  rw [Walk.avg, ← Equiv.sum_comp e, Walk.avg]
  refine sum_congr rfl fun x _ => ?_
  exact congrArg (· * f (e x)) (Equiv.prod_comp Fin.revPerm (fun i => p.w (x i)))

private lemma reverse_sum (a : ℕ) (t : Time a) (f : Fin a → ℝ) :
    (∑ i : Fin a with i.val < t.val, f i.rev) +
      (∑ i : Fin a with i.val < t.rev.val, f i) = ∑ i, f i := by
  rw [sum_filter, ← Equiv.sum_comp Fin.revPerm, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (if i.rev.val < t.val then f i.rev.rev else 0) + _ = _
  rw [Fin.rev_rev]
  have h : i.rev.val < t.val ↔ ¬ i.val < t.rev.val := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  by_cases hi : i.val < t.rev.val <;> simp [-Fin.val_rev, h, hi]

private lemma record_above (a : ℕ) (m : Mask a) (x : Bits a)
    (hr : Record (s.law a) m (Fin.last a) x) :
    s.walk.reversedSign.above a 0 (fun i => letters a m x i.rev) := by
  intro t
  have hle : score (s.law a) m x t.rev ≤ score (s.law a) m x (Fin.last a) := by
    rcases (Fin.le_last t.rev).eq_or_lt with he | ht
    · rw [he]
    · exact (hr _ ht).le
  have he := reverse_sum a t (fun i => s.walk.z (letters a m x i))
  have last := s.prefix_steps a m x (Fin.last a)
  simp only [Fin.val_last, Fin.isLt, filter_true] at last
  rw [prefix_steps, last] at he
  simp only [Walk.reversedSign, sum_neg_distrib, zero_add]
  linarith only [hle, he]

/-- Reversing the letters turns a strict terminal record into survival of the
sign-reversed walk. The inequality allows ties in the survival event. -/
theorem prefix_bound (a : ℕ) :
    average (s.mask a) (fun m => prob (s.law a) (Record (s.law a) m (Fin.last a))) ≤
      s.walk.reversedSign.survive a 0 := by
  rw [Walk.survive, reverse_avg]
  change _ ≤ s.walk.avg a (fun x => s.walk.reversedSign.alive a 0 (fun i => x i.rev))
  rw [← average_letters]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (s.mask_nonneg a m)
  refine sum_le_sum fun x _ => ?_
  by_cases hr : Record (s.law a) m (Fin.last a) x
  · simp [hr, Walk.alive, s.record_above a m x hr]
  · rw [ite_eq_right hr]
    exact mul_nonneg (mass_pos _ _).le (by dsimp only [Walk.alive]; split <;> norm_num)

end
end CriticalOverlap.CriticalSource
