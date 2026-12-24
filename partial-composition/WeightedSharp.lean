module
public import WeightedProjection

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

namespace SharpCut
variable {n k j : ℕ}

def weights (n k : ℕ) (i : Fin n) : ℕ := if i.val < 3 then k+1 else 1

private theorem sorted (n k : ℕ) : Antitone (weights n k) := by
  intro i j h
  have : i.val ≤ j.val := h
  unfold weights; split_ifs <;> omega

private theorem constant_segment (w : Fin n → ℕ) {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n)
    (c : ℕ) (eq : ∀ i : Fin n, a ≤ i.val → i.val < b → w i = c) :
    segment w a b = ↑(b-a) * (c:ℝ) := by
  exact le_antisymm (segment_le w ab bn (fun i l h => (congrArg Nat.cast (eq i l h)).le))
    (le_segment w ab bn (fun i l h => (congrArg Nat.cast (eq i l h)).ge))

private theorem cost (hn : n = 4 + k^2) (hj : j < 4) :
    deletionCost (weights n k) 0 4 j =
      (↑(3-j) * ((k:ℝ)+1) + 1 + Real.sqrt ↑(4-j) * k) / ↑(4-j) := by
  have h4 : 4 ≤ n := by omega
  have h3 : j ≤ 3 := by omega
  have first := constant_segment (weights n k) h3 (by omega) (k+1)
    (fun i _ hi => ite_eq_left hi)
  have last := constant_segment (weights n k) (show 3 ≤ 4 by decide) h4 1
    (fun i hi _ => ite_eq_right (not_lt.mpr hi))
  have tail : outside (weights n k) 4 = (k:ℝ)^2 := by
    calc
      _ = segment (weights n k) 4 n := by
        unfold outside segment
        refine sum_congr ?_ ?_
        · ext i; simp
        · intro i hi
          have a := (mem_filter.mp hi).2
          simp [weights, show ¬ i.val < 3 by omega]
      _ = _ := by
        rw [constant_segment (weights n k) h4 le_rfl 1 (fun i hi _ => ite_eq_right (by omega)),
          show n-4 = k^2 by omega, Nat.cast_pow, Nat.cast_one, mul_one]
  rw [deletionCost, Nat.sub_zero, Nat.sub_zero, min_eq_left h4, suffix_gauge _ hj.le,
    ← segment_add _ h3 (by decide), first, last, tail, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg k)]
  push_cast
  ring

private theorem pair_cost (hn : n = 4 + k^2) : layerCost (weights n k) 0 4 = (k:ℝ)+1 := by
  rw [layerCost, dite_eq_left (by decide : 0 < 4)]
  apply le_antisymm
  · apply (inf'_le _ (mem_range.mpr (by decide : 3 < 4-0))).trans
    rw [cost hn (by decide)]
    norm_num [add_comm]
  · apply le_inf'
    intro j hj
    have hj' : j < 4 := mem_range.mp hj
    rw [cost hn hj', le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    have root : 1 ≤ Real.sqrt ↑(4-j) := by
      simpa using Real.sqrt_le_sqrt (Nat.cast_le.mpr (show 1 ≤ 4-j by omega) : (↑(1:ℕ):ℝ) ≤ ↑(4-j))
    have step : (↑(4-j):ℝ) = ↑(3-j) + (1:ℝ) := by exact_mod_cast (show 4-j = 3-j+1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right root (Nat.cast_nonneg k)]

private theorem only_pair (hn : 4 ≤ n) :
    formula (twoLayers n 0 4 false) (weights n k) = layerCost (weights n k) 0 4 := by
  have pair : Opposite (twoLayers n 0 4 false) 0 4 false := by
    exact ⟨by decide, hn, fun s hs => by simp [twoLayers,hs], fun s hs => by simp [twoLayers,hs]⟩
  apply formula_boundary (sorted n k) pair
  intro a c b h
  have valid (z : ℕ) (le : z ≤ n) (t : Bool)
      (hz : ∀ s, (sites s).card = z → twoLayers n 0 4 false s = some t) : z = 0 ∨ z = 4 := by
    obtain ⟨s,hs⟩ := layer_exists le
    by_contra! bad
    have e := hz s hs
    simp [twoLayers, hs, bad.1, bad.2] at e
  have ac := h.1
  have := valid a (ac.le.trans h.2.1) b h.2.2.1
  have := valid c h.2.1 (!b) h.2.2.2
  omega

/-- Only the strict threshold rule is being tested, not an optimal common cut.
All weights survive, while the minimizing individual cut deletes three. -/
theorem family (k : ℕ) :
    let n := 4+k^2
    let w := weights n k
    let f := twoLayers n 0 4 false
    Antitone w ∧ (∀ i, 0 < w i ∧ (w i:ℝ) ≤ formula f w) ∧
      formula f w = (k:ℝ)+1 ∧ deletionCost w 0 4 0 = (5*formula f w-1)/4 := by
  intro n w f
  have val : formula f w = (k:ℝ)+1 := (only_pair (by unfold n; omega)).trans (pair_cost rfl)
  refine ⟨sorted n k, ?_, val, ?_⟩
  · intro i
    rw [val]
    have hi : 0 < w i ∧ w i ≤ k+1 := by unfold w weights; split <;> omega
    exact ⟨hi.1, by exact_mod_cast hi.2⟩
  · rw [val, cost (n:=n) (k:=k) rfl (by decide)]
    norm_num [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring

theorem sharp {C : ℝ} (hc : C < 5/4) :
    ∃ (n : ℕ) (w : Fin n → ℕ), Antitone w ∧ 4 ≤ n ∧
      (∀ i, 0 < w i ∧ (w i:ℝ) ≤ formula (twoLayers n 0 4 false) w) ∧
      C * formula (twoLayers n 0 4 false) w < deletionCost w 0 4 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(5-4*C))
  have big := (div_lt_iff₀ (by linarith : 0 < 5-4*C)).mp hk
  obtain ⟨order,keep,val,price⟩ := family k
  refine ⟨4+k^2, weights _ k, order, Nat.le_add_right _ _, keep, ?_⟩
  rw [price,val]
  nlinarith

#check family
#print axioms family
#check sharp
#print axioms sharp
end SharpCut
end PartialComposition.Weighted
