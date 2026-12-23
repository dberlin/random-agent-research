import Blocks

/-! Approximate cover arithmetic, scale decisions and binary search. -/
namespace IntersectionProtocol.Blocks
open Finset Layer
variable {α : Type*} [DecidableEq α]

/-- A list of at most `w` contained public blocks, with allowed uncovered tail. -/
def covers (B : Finset (Finset α)) (g w q : ℕ) (Z : Finset α) :=
  ∃ R ⊆ B, R.card ≤ w ∧ (∀ S ∈ R, S ⊆ Z) ∧ 16*q*(Z \ R.biUnion id).card ≤ g+Z.card

def above (B : Finset (Finset α)) (s t : ℕ) := B.filter (fun S => s ≤ t*S.card)

/-- Points lost by a size cutoff are charged to the discarded cover blocks. -/
theorem tail (B : Finset (Finset α)) (g w q a s : ℕ) (hw : 0 < w) (Z : Finset α)
    (cov : covers B g w q Z) :
    ∃ m, 16*q*m ≤ g+Z.card ∧ a*(Z \ inside (above B s (a*w)) Z).card ≤ a*m+s := by
  obtain ⟨R, hr, size, sub, lost⟩ := cov
  let T := inside (above B s (a*w)) Z
  let D := R.filter (fun C => (a*w)*C.card < s)
  have h : Z \ T ⊆ (Z \ R.biUnion id) ∪ D.biUnion id := by
    intro e he
    obtain ⟨hz, hn⟩ := mem_sdiff.mp he
    by_cases hm : e ∈ R.biUnion id
    · obtain ⟨C, hc, hce⟩ := mem_biUnion.mp hm
      have sm : (a*w)*C.card < s := by
        by_contra! hbig
        exact hn (mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_filter.mpr ⟨hr hc, hbig⟩, sub C hc⟩, hce⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hc, sm⟩, hce⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hm⟩)
  have discarded : a*(D.biUnion id).card ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hw
    rw [← mul_assoc, mul_comm w a]
    calc _ ≤ a*w * ∑ C ∈ D, C.card := Nat.mul_le_mul_left _ (card_biUnion_le (t := id))
      _ ≤ ∑ _C ∈ D, s := by rw [mul_sum]; exact sum_le_sum fun C hC => (mem_filter.mp hC).2.le
      _ ≤ w*s := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans size)
  refine ⟨_, lost, ?_⟩
  refine (Nat.mul_le_mul_left a ((card_le_card h).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left discarded _

theorem coarse (B : Finset (Finset α)) (g w q s : ℕ) (hw : 0 < w) (hq : 0 < q) (Z : Finset α)
    (cov : covers B g w q Z) (big : s ≤ g+Z.card) :
    s ≤ 2*(g+(inside (above B s (4*w)) Z).card) := by
  obtain ⟨m, loss, bound⟩ := tail B g w q 4 s hw Z cov
  have ht := card_sdiff_add_card_eq_card (inside_sub (above B s (4*w)) Z)
  have hm : 16*m ≤ 16*q*m := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)
  omega

theorem fine (B : Finset (Finset α)) (g w q s : ℕ) (hw : 0 < w) (hq : 0 < q) (Z : Finset α)
    (cov : covers B g w q Z) (bd : s ≤ 2*(g+Z.card)) :
    let T := inside (above B s (16*q*w)) Z
    2*q*(Z \ T).card ≤ g+T.card := by
  intro T
  obtain ⟨m, loss, bound⟩ := tail B g w q (16*q) s hw Z cov
  have ht : (Z \ T).card + T.card = Z.card := card_sdiff_add_card_eq_card (inside_sub _ _)
  have h : (Z \ T).card ≤ q*(Z \ T).card := Nat.le_mul_of_pos_left _ hq
  rw [mul_assoc 16 q] at bound
  rw [mul_assoc 2 q]
  change 16 * (q*(Z \ T).card) ≤ _ at bound
  omega

/-- A cutoff `s/t` bounds the missing load by `th` whenever the total number
of missing points is at most `s`. -/
theorem missing (B : Finset (Finset α)) (s t h : ℕ) (hs : 0 < s) (U : Finset α)
    (hu : U.card ≤ s) (freq : ∀ x, (B.filter (x ∈ ·)).card ≤ h) :
    ∑ C ∈ above B s t, mass (uniform id C) U ≤ ((t*h : ℕ) : ℝ) := by
  have sr : (0 : ℝ) < s := by exact_mod_cast hs
  unfold mass
  rw [sum_comm]
  calc _ ≤ ∑ _x ∈ U, (h : ℝ) * (t/(s : ℝ)) := by
          refine sum_le_sum fun x _ => ?_
          simp only [uniform, id_eq]
          rw [← sum_filter]
          refine le_trans (sum_le_card_nsmul _ _ ((t : ℝ)/s) ?_) ?_
          · intro C hc
            obtain ⟨hi, hx⟩ := mem_filter.mp hc
            have hp : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
            rw [div_le_div_iff₀ hp sr, one_mul]
            exact_mod_cast (mem_filter.mp hi).2
          · rw [nsmul_eq_mul]
            have hf := (card_le_card (filter_subset_filter (fun S => x ∈ S)
              (show above B s t ⊆ B from filter_subset _ _))).trans (freq x)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (show (U.card : ℝ) ≤ s by exact_mod_cast hu)
        (by positivity : 0 ≤ (h : ℝ) * (t/(s : ℝ)))).trans ?_
      push_cast
      field_simp
      exact le_rfl
end IntersectionProtocol.Blocks
