module

public import QueryMultiplier

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I : Type} {L t : ℕ}

lemma twist_subset (i : I) (s : Finset I) : twist i s ⊆ insert i s := by
  intro j hj
  change j ∈ symmDiff s {i} at hj
  rcases mem_symmDiff.mp hj with h|h
  · exact mem_insert_of_mem h.1
  · exact mem_insert.mpr (.inl (mem_singleton.mp h.1))

lemma twist_size (i : I) (s : Finset I) : (twist i s).card ≤ s.card+1 :=
  (card_le_card (twist_subset i s)).trans (card_insert_le ..)

lemma twist_local (i : I) (s u : Finset I) : ((twist i s) ∩ u).card ≤ (s ∩ u).card+1 := by
  refine (card_le_card ?_).trans (card_insert_le i (s ∩ u))
  intro j hj
  obtain ⟨hs,hu⟩ := mem_inter.mp hj
  exact mem_insert.mpr ((mem_insert.mp (twist_subset i s hs)).imp_right fun e => mem_inter.mpr ⟨e,hu⟩)

def ramp (L a : ℕ) := ((L-a:ℕ):ℝ)/L

def cutoff (L t : ℕ) (u s : Finset I) := if (s ∩ u).card ≤ t then ramp L s.card else 0

lemma cutoff_bounds (u s : Finset I) : 0 ≤ cutoff L t u s ∧ cutoff L t u s ≤ 1 := by
  unfold cutoff ramp
  split
  · by_cases h : L = 0
    · simp [h]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le L s.card)⟩
  · norm_num

lemma cutoff_active {u s : Finset I} (h : cutoff L t u s ≠ 0) :
    (s ∩ u).card ≤ t ∧ s.card < L := by
  unfold cutoff ramp at h
  split at h
  · refine ⟨by assumption,?_⟩
    by_contra! e
    simp [Nat.sub_eq_zero_of_le e] at h
  · contradiction

lemma nearby (i : I) {s u : Finset I}
    (e : cutoff L t u s - cutoff L t u (twist i s) ≠ 0) :
    ((twist i s) ∩ u).card ≤ t+1 ∧ s.card ≤ L := by
  by_cases h : cutoff L t u s = 0
  · have g := cutoff_active (show cutoff L t u (twist i s) ≠ 0 by intro a; simp [a,h] at e)
    have b := twist_size i (twist i s)
    rw [show twist i (twist i s) = s from toggle_twice i s] at b
    omega
  · have a := twist_local i s u
    have g := cutoff_active h
    omega

lemma cutoff_change (hL : 0 < L) (i : I) (s u : Finset I) :
    (cutoff L t u s - cutoff L t u (twist i s))^2 ≤
      1/(L:ℝ)^2 + if t ≤ (s ∩ u).card then 1 else 0 := by
  have p : (0:ℝ) < L := by exact_mod_cast hL
  split
  · have a := cutoff_bounds (L:=L) (t:=t) u s
    have b := cutoff_bounds (L:=L) (t:=t) u (twist i s)
    have c : |cutoff L t u s - cutoff L t u (twist i s)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith only [c,abs_nonneg (cutoff L t u s - cutoff L t u (twist i s)),
      sq_abs (cutoff L t u s - cutoff L t u (twist i s)),show (0:ℝ) ≤ 1/(L:ℝ)^2 by positivity]
  · rename_i h
    have a := twist_local i s u
    have b := twist_size i s
    have c := twist_size i (twist i s)
    rw [show twist i (twist i s) = s from toggle_twice i s] at c
    rw [cutoff,cutoff,ite_eq_left (by omega),ite_eq_left (by omega),ramp,ramp,← sub_div,div_pow,add_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have m : ((L-s.card:ℕ):ℝ) ≤ ((L-(twist i s).card:ℕ):ℝ)+1 := by
      exact_mod_cast (show L-s.card ≤ L-(twist i s).card+1 by omega)
    have n : ((L-(twist i s).card:ℕ):ℝ) ≤ ((L-s.card:ℕ):ℝ)+1 := by
      exact_mod_cast (show L-(twist i s).card ≤ L-s.card+1 by omega)
    nlinarith

end PartialComposition.Quantum.Comparison
