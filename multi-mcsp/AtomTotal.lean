module

public import AtomTrace

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Branch Exec Schedule Classical

lemma tail_sum (H v : ℕ) (pos : 0 < H) :
    (∑ i ∈ range H, (v/H + if i < v%H then 1 else 0)) = v := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have e : (range H).filter (fun i => i < v%H) = range (v%H) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans (Nat.mod_lt v pos)
  rw [e,card_range,Nat.div_add_mod]

lemma layer_sum (s B : ℕ) (pos : 0 < tail s) :
    (∑ i ∈ range (height s), layer s B (i+1)) = reserved s + (s-B-reserved s) := by
  rw [height,sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp only [layer,show i+1 ≤ early s from mem_range.mp hi,ite_true]
  · rw [← tail_sum (tail s) (s-B-reserved s) pos]
    refine sum_congr rfl fun i _ => ?_
    unfold layer
    simp only [show ¬ early s+i+1 ≤ early s by omega,ite_false,show early s+i+1-(early s+1) = i by omega]

/-- The levels of an arbitrary full path, in order, not a family of all
    possible paths. Layer zero is exactly the initial atom block. -/
def levels (s : ℕ) := List.replicate (atoms s) 0 ++
  ((List.range (height s)).flatMap fun i => List.replicate (layer s (dictionary s).card (i+1)) (i+1))

lemma levels_length (s : ℕ) (pos : 0 < tail s) :
    (levels s).length = atoms s + (reserved s + (s-(dictionary s).card-reserved s)) := by
  rw [levels,List.length_append,List.length_replicate]
  congr 1
  rw [← layer_sum _ _ pos]
  have sums (n : ℕ) :
      ((List.range n).flatMap fun i => List.replicate (layer s (dictionary s).card (i+1)) (i+1)).length =
        ∑ i ∈ range n, layer s (dictionary s).card (i+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,sum_range_succ]
      simp
  exact sums _

lemma levels_high (s : ℕ) (i : ℕ) (h : i ∈ levels s) : i ≤ height s := by
  rcases List.mem_append.mp h with x|x
  · rw [(List.mem_replicate.mp x).2]; exact Nat.zero_le _
  obtain ⟨j,hj,e⟩ := List.mem_flatMap.mp x
  rw [(List.mem_replicate.mp e).2]
  exact List.mem_range.mp hj

theorem full_path {s : ℕ} {w : Writer} {L : List Entry} (ok : Correct w)
    (pos : 0 < tail s) (fit : (dictionary s).card + reserved s ≤ s)
    (ac : Accepted w (atoms s) (cap s) L) (order : L.map Entry.level = levels s) :
    ∃ f : Fin L.length → Table (Data s), Follows s L f ∧ AllGatesSet (result s L f) s ∧
      ∀ g ∈ result s L f, MonotoneTable g := by
  have high (e : Entry) (he : e ∈ L) : e.level ≤ height s :=
    levels_high s _ (order ▸ List.mem_map_of_mem he)
  obtain ⟨f,hf,cert⟩ := accepted_program ok ac high
  have len := congrArg List.length order
  rw [List.length_map,levels_length _ pos] at len
  rw [show (dictionary s).card + (L.length - atoms s) = s by omega] at cert
  exact ⟨f,hf,cert⟩

end Multi.UnorderedGap.Atoms
