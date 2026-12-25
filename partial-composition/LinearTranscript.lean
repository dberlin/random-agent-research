module
public import LinearProjection
public import LinearRecover
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical

variable {N : ℕ}

abbrev Index (N : ℕ) := Fin (termCount N (plan N))
abbrev Position (N : ℕ) := Fin (groups N ^ (plan N).length)

/-- Inspecting fewer than this many addresses does not predict the color
    of a uniform term. Positions count occurrences, not distinct inputs. -/
def threshold (N : ℕ) := (groups N / 4) ^ (plan N).length

theorem threshold_width (large : 16 ≤ depth N) :
    threshold N * 4^(plan N).length = groups N ^ (plan N).length := by
  have dv := dvd_trans (by decide : 4 ∣ 8) (group_bound large).2.2
  rw [threshold, ← mul_pow, Nat.div_mul_cancel dv]

theorem indexed_swap (large : 16 ≤ depth N) (S : Finset (Position N))
    (thin : Thin N (plan N) (S.map (position N (plan N)).toEmbedding)) :
    ∃ e : Equiv.Perm (Index N), ∀ i,
      (emitTerm N large (e i)).1 = Bool.not (emitTerm N large i).1 ∧
      ∀ j ∈ S, (emitTerm N large (e i)).2.1[j.val] = (emitTerm N large i).2.1[j.val] := by
  let u := unpack N (plan N)
  obtain ⟨e,he⟩ := projection_swap large (valid large) thin
  refine ⟨u.trans (e.trans u.symm), fun i => ?_⟩
  have tr : u ((u.trans (e.trans u.symm)) i) = e (u i) := u.apply_symm_apply _
  have move : unpack N (plan N) ((u.trans (e.trans u.symm)) i) = e (u i) := tr
  simp only [emitTerm, move]
  refine ⟨(he (u i)).1, ?_⟩
  intro j hj
  rw [(materialize_spec _ _ _).2 j, (materialize_spec _ _ _).2 j]
  exact (he (u i)).2.1 _ (mem_map.mpr ⟨j,hj,rfl⟩)

/-- Every fixed transcript of address inspections has the same number of
    compatible indices of each color, including impossible transcripts. -/
theorem transcript_balance (large : 16 ≤ depth N) (S : Finset (Position N))
    (small : S.card < threshold N) (z : Position N → ℕ) :
    Nat.card {i : Index N // (emitTerm N large i).1 = false ∧
      ∀ j ∈ S, (emitTerm N large i).2.1[j.val] = z j} =
    Nat.card {i : Index N // (emitTerm N large i).1 = true ∧
      ∀ j ∈ S, (emitTerm N large i).2.1[j.val] = z j} := by
  obtain ⟨e,he⟩ := indexed_swap large S (thin_of_card _ (by rw [card_map]; exact small))
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e fun i => and_congr ?_ ?_
  · rw [(he i).1]; cases (emitTerm N large i).1 <;> decide
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [(he i).2 j hj]

/-- The actual generator uses exactly this many independent bits. The color
    is the leading bit and is determined by the full ordered address vector. -/
theorem index_length (large : 16 ≤ depth N) :
    31 * groups N ^ (plan N).length ≤ indexBits N (plan N) ∧
    indexBits N (plan N) ≤ 80 * groups N ^ (plan N).length := by
  obtain ⟨_,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  exact a.indexBits_bounds large size

#check index_length
#print axioms index_length
#check threshold_width
#print axioms threshold_width
#check indexed_swap
#print axioms indexed_swap
#check transcript_balance
#print axioms transcript_balance
end PartialComposition.Secret.Linear
