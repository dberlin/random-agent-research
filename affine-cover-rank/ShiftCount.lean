import Strong
import FlatGeometry

namespace AffineCoverRank.Flats
open Finset
variable {d : ℕ}

/-- Each unmatched frequency and its translate both contribute to the error. -/
private lemma shift_error (h : Cube d → ℝ) (v : Cube d) (c : ZMod 2) :
    2 * sp h ≤ 2 * ((wsupp h).filter fun u => u + v ∈ wsupp h).card +
      sp (h * (1 - sch v c)) := by
  classical
  let S := wsupp h
  let A := S.filter fun u => u + v ∉ S
  let B := A.image fun u => u + v
  have basic (u : Cube d) (hu : u ∈ A) : walsh h u ≠ 0 ∧ walsh h (u + v) = 0 := by
    simpa [A, S, wsupp] using hu
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact (basic _ hx).1 (basic _ hu).2
  have sz : B.card = A.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have sub : A ∪ B ⊆ wsupp (h * (1 - sch v c)) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mul_sub, mul_one, mul_comm h, show walsh (h - sch v c * h) x =
      walsh h x - walsh (sch v c * h) x by simp [walsh, sub_mul, sum_sub_distrib], walsh_sch_mul]
    rcases mem_union.mp hx with ha | hb
    · rw [(basic x ha).2, mul_zero, sub_zero]; exact (basic x ha).1
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
      rw [(basic u hu).2, add_assoc, add_self_cube, add_zero, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (by unfold sgn; split <;> norm_num) (basic u hu).1)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis, sz] at bound
  have split : (S.filter fun u => u + v ∈ S).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  unfold sp
  unfold S at split
  omega

/-- For each first frequency, the second determines the shift uniquely. -/
private lemma shift_pairs (S : Finset (Cube d)) (W : Space d) [Fintype W] :
    (∑ v : W, (S.filter fun u => u + v.val ∈ S).card) ≤ S.card * S.card := by
  classical
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
    rw [← sum_filter]; simp
  simp_rw [count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ S, S.card := by
      refine sum_le_sum fun u _ => ?_
      rw [← count]
      apply card_le_card_of_injOn (fun v : W => u + v.val)
      · exact fun _ hv => (mem_filter.mp hv).2
      · exact fun _ _ _ _ e => Subtype.ext (add_left_cancel e)
    _ = _ := by simp

theorem long_stop (h : Cube d → ℝ) (W : Space d) (E : ℕ)
    (err : ∀ v ∈ W, ∃ c, sp (h * (1 - sch v c)) ≤ E)
    (wide : 2 * sp h ≤ 2 ^ dim W) : sp h ≤ E := by
  classical
  have total := sum_le_sum (s := (univ : Finset W)) (f := fun _ => 2 * sp h)
    (g := fun v => 2 * ((wsupp h).filter fun u => u + v.val ∈ wsupp h).card + E)
    (fun v _ => by
      obtain ⟨c, hc⟩ := err v v.property
      exact (shift_error h v c).trans (Nat.add_le_add_left hc _))
  rw [sum_add_distrib, sum_const, sum_const, ← Finset.mul_sum, card_univ, dim_card,
    smul_eq_mul, smul_eq_mul] at total
  have pairs := shift_pairs (wsupp h) W
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ dim W by positivity)
  unfold sp at *
  nlinarith [Nat.mul_le_mul_right (wsupp h).card wide]

end AffineCoverRank.Flats
