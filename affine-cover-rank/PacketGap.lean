import PacketSurvival

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem fired_count (f V : Cube n → ℝ) (H W : Space n) (T : Finset (Cube n))
    (rep : ∀ y ∈ wsupp f, ∃ t ∈ T, y+t ∈ H)
    (depends : ∀ x y, x+y ∈ perp W → V x = V y)
    (boolean : ∀ x, V x = 0 ∨ V x = 1)
    (x : Cube n → Cube n) (point : ∀ u ∈ T, packet f H u (x u) ≠ 0) :
    ∑ u ∈ T, V (x u) ≤ sp (f * V) + bits T (H ⊔ W) := by
  classical
  let J := H ⊔ W
  let F := T.filter fun u => V (x u) = 1
  let A := F.filter fun u => Isolated T J u
  have count : ∑ u ∈ T, V (x u) = (F.card : ℝ) := by
    unfold F
    rw [← sum_boole]
    exact sum_congr rfl fun u _ => by rcases boolean (x u) with h|h <;> simp [h]
  have hit (u) (hu : u ∈ A) : ∃ v ∈ wsupp (f*V), v+u ∈ J := by
    obtain ⟨hf,iso⟩ := mem_filter.mp hu
    obtain ⟨ht,yes⟩ := mem_filter.mp hf
    exact packet_survival f V H W T rep depends u (x u) iso (point u ht) yes
  choose! v hv he using hit
  have bound : A.card ≤ sp (f*V) := by
    apply card_le_card_of_injOn v (fun u hu => hv u hu)
    intro u hu z hz eq
    refine (mem_filter.mp hz).2 u (mem_filter.mp (mem_filter.mp hu).1).1 ?_
    apply plus_mem (y := v u) (by rw [add_comm]; exact he u hu)
    rw [show v u = v z from eq]; exact he z hz
  have sub : F ⊆ A ∪ bad T J := by
    intro u hu
    by_cases h : Isolated T J u
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · exact mem_union_right _ (mem_bad.mpr ⟨(mem_filter.mp hu).1,h⟩)
  rw [count]
  have c := (card_le_card sub).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr c : (F.card : ℝ) ≤ _).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr bound) (bad_bits T J)

/-- The pointwise gap is used separately on a nonvanishing point of each packet. -/
theorem packet_gap (f : Cube n → ℝ) (H : Space n) (T : Finset (Cube n))
    (sub : T ⊆ wsupp f) (rep : ∀ y ∈ wsupp f, ∃ t ∈ T, y+t ∈ H)
    (W : ι → Space n) (V : ι → Cube n → ℝ) (p : ι → ℝ) {γ M : ℝ}
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (boolean : ∀ i x, V i x = 0 ∨ V i x = 1)
    (depends : ∀ i x y, x+y ∈ perp (W i) → V i x = V i y)
    (gap : ∀ x, γ ≤ ∑ i, p i * V i x)
    (sparse : ∀ i, 0 < p i → (sp (f * V i) : ℝ) ≤ M) :
    γ * T.card ≤ M + ∑ i, p i * bits T (H ⊔ W i) := by
  choose! x hx using fun u hu => packet_point f H u (sub hu)
  calc
    _ = ∑ _u ∈ T, γ := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ u ∈ T, ∑ i, p i * V i (x u) := sum_le_sum fun u _ => gap _
    _ ≤ ∑ i, p i * (M + bits T (H ⊔ W i)) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      rcases (hp i).eq_or_lt with zero|pos
      · rw [← zero,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left ((fired_count f _ H (W i) T rep (depends i)
        (boolean i) x hx).trans (add_le_add_left (sparse i pos) _)) pos.le
    _ = _ := by simp_rw [mul_add,sum_add_distrib,← sum_mul,mass,one_mul]

end
end AffineCoverRank.Flats
