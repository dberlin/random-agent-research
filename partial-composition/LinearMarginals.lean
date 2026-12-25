module
public import LinearSlot

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

/-- Restricting a product to a cylinder leaves a zero factor in its sum whenever
there are more balanced coordinates than prescribed coordinates. -/
private theorem restricted_sum_zero {T : Type} [Fintype T] [DecidableEq T]
    (J : Finset T) (z : T → Bool) (w : T → Bool → ℝ)
    (h : J.card < #{i | ∑ a, w i a = 0}) :
    ∑ b ∈ univ.filter (fun b : T → Bool => ∀ j ∈ J, b j = z j), (∏ i, w i (b i)) = 0 := by
  obtain ⟨i, hi, outside⟩ := exists_mem_notMem_of_card_lt_card h
  let f (j : T) (a : Bool) := if j ∈ J → a = z j then w j a else 0
  rw [sum_filter]
  trans ∏ j, ∑ a, f j a
  · rw [Fintype.prod_sum (κ := fun _ => Bool)]
    apply sum_congr rfl
    intro b _
    split
    · rename_i hb
      exact prod_congr rfl fun j _ => (ite_eq_left (hb j)).symm
    · rename_i hb
      push Not at hb
      obtain ⟨j, hj, ne⟩ := hb
      exact (prod_eq_zero (mem_univ j) (by simp [f, hj, ne])).symm
  · apply prod_eq_zero (mem_univ i)
    simpa [f, outside] using (mem_filter.mp hi).2

private theorem restricted_count {T M S : Type} [Fintype T] [DecidableEq T] [Fintype M]
    [Fintype S] (l : S ≃ (M → Bool)) (H : T → M → Bool)
    (distance : ∀ v : Finset M, v.Nonempty →
      Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (H i j)) = -1})
    (J : Finset T) (small : J.card < Fintype.card T / 4) (z : T → Bool) (t : S) :
    Nat.card {b : T → Bool // readBits l H b = t ∧ ∀ j ∈ J, b j = z j} * Fintype.card S =
      #{b : T → Bool | ∀ j ∈ J, b j = z j} := by
  have : Subsingleton (Fin (Fintype.card Bool / 2)) := by
    rw [Fintype.card_bool]
    exact inferInstanceAs (Subsingleton (Fin 1))
  let e : Bool ≃ Bool × Fin (Fintype.card Bool / 2) :=
    ⟨fun a => (a, ⟨0, by simp⟩), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨w, c, _, _, balanced, expansion⟩ := encoder_expansion e l H distance
  let B := univ.filter (fun b : T → Bool => ∀ j ∈ J, b j = z j)
  have zero : ∑ b ∈ B, ((if readBits l H b = t then (Fintype.card S : ℝ) else 0) - 1) = 0 := by
    have expand (b : T → Bool) :
        (if readBits l H b = t then (Fintype.card S : ℝ) else 0) - 1 =
          ∑ v ∈ (univ : Finset M).powerset.erase ∅, c t v * ∏ i, w v i (b i) := expansion t b
    simp_rw [expand]
    rw [sum_comm]
    apply sum_eq_zero
    intro v hv
    have hv' := nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (restricted_sum_zero J z (w v) (small.trans_le (balanced v hv')))
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, sub_eq_zero] at zero
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sets : univ.filter (fun b : T → Bool => readBits l H b = t ∧ ∀ j ∈ J, b j = z j) =
      B.filter (fun b => readBits l H b = t) := by
    ext b; simp [B, and_comm]
  rw [sets]
  exact_mod_cast zero

/-- After fixing fewer than a quarter of the groups, each label occurs equally often. -/
theorem reader_marginals {N : ℕ} (large : 16 ≤ depth N) (J : Finset (Group N))
    (small : J.card < groups N / 4) (s u : Label N) (z : Group N → Bool) :
    Nat.card {b : Group N → Bool // reader N b = s ∧ ∀ j ∈ J, b j = z j} =
      Nat.card {b : Group N → Bool // reader N b = u ∧ ∀ j ∈ J, b j = z j} := by
  obtain ⟨k, big, dv⟩ := group_bound large
  have distance := greedyColumns_distance (Equiv.refl (Fin (labels N))) (k := groups N)
    (by simpa using k) (dvd_trans (by decide : 4 ∣ 8) dv) (by omega)
  have count := restricted_count (T := Group N) (signs (labels N))
    (greedyColumns (Equiv.refl _) (groups N)) (by simpa [Group] using distance)
    J (by simpa [Group] using small) z
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨s⟩) ((count s).trans (count u).symm)

#check reader_marginals
#print axioms reader_marginals
end
end PartialComposition.Secret.Linear
