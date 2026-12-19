module
public import DensityTransfer

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Finset
open scoped Classical

variable (s : CriticalSource) (a b : ℕ) (m : Mask (a+b))

/-- The score gain after the split depends on precisely the last `b` mask bits. -/
lemma suffix_score (x : Bits a) (y : Bits b) (t : Time b) :
    score (s.law (a+b)) m (Fin.append x y) (Fin.natAdd a t) -
      score (s.law (a+b)) m (Fin.append x y) ⟨a, by omega⟩ =
    score (s.law b) (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) y t := by
  have split (u : Time b) :
      -score (s.law (a+b)) m (Fin.append x y) (Fin.natAdd a u) =
        (∑ i : Fin a, s.walk.z (letters (a+b) m (Fin.append x y) (Fin.castAdd b i))) -
          score (s.law b) (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) y u := by
    rw [← prefix_steps, sub_eq_add_neg, ← prefix_steps, sum_filter, Fin.sum_univ_add, sum_filter]
    congr 1
    · refine sum_congr rfl fun i _ => ite_eq_left ?_
      simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    · refine sum_congr rfl fun i _ => ?_
      simp [letters]
  have hzero : score (s.law b) (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) y 0 = 0 := by
    simp [score, prefixMass]
  have h := split 0
  rw [hzero, sub_zero] at h
  change score _ _ _ _ - score (s.law (a+b)) m (Fin.append x y) (Fin.natAdd a (0 : Time b)) = _
  linarith only [split t, h]

lemma suffix_survives_iff (x : Bits a) (y : Bits b) :
    Survives (s.law (a+b)) m ⟨a, by omega⟩ (Fin.append x y) ↔
      peak (s.law b) (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) y ≤ 0 := by
  let d := m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn
  constructor
  · intro h
    let t := tau (s.law b) d y
    change score (s.law b) d y t ≤ 0
    rw [← suffix_score]
    exact h _ (by simp [Fin.le_def])
  · intro h u hu
    have ha : a ≤ u.val := hu
    let t : Time b := ⟨u.val - a, by omega⟩
    have he : u = Fin.natAdd a t := Fin.ext (Nat.add_sub_of_le ha).symm
    rw [he, suffix_score]
    exact (score_le_peak (s.law b) d y t).trans h

/-- Marginalizing the arbitrary prefix leaves the zero-barrier probability on the
fresh suffix. Both blocks may be empty. -/
theorem suffix_prob :
    survival (s.law (a+b)) m ⟨a, by omega⟩ =
      s.zeroProb b (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) := by
  let d := m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn
  rw [survival, prob, ← Equiv.sum_comp (Fin.appendEquiv a b), Fintype.sum_prod_type]
  calc
    _ = ∑ x, mass (s.law a) x * s.zeroProb b d := by
      refine sum_congr rfl fun x _ => ?_
      rw [zeroProb, prob, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hw : mass (s.law (a+b)) (Fin.append x y) = mass (s.law a) x * mass (s.law b) y := by
        rw [mass, Fin.prod_univ_add]; simp [law, mass]
      change (if Survives (s.law (a+b)) m ⟨a, by omega⟩ (Fin.append x y) then
        mass (s.law (a+b)) (Fin.append x y) else 0) = _
      simp [suffix_survives_iff, hw, d]
    _ = _ := by rw [← sum_mul, mass_sum, one_mul]

end
end CriticalOverlap.CriticalSource
