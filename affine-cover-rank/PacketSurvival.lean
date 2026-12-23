import ShiftMultiplier
import FlatMatching

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ}

/-- Keep only the Fourier coefficients in `u + H`. -/
def packet (f : Cube n → ℝ) (H : Space n) (u : Cube n) :=
  shiftFilter (inc (perp H)) (fun p => if p = tr (inc (perp H)) u then 1 else 0) f

lemma walsh_packet (f : Cube n → ℝ) (H : Space n) (u v : Cube n) :
    walsh (packet f H u) v = if v ∈ cell (wsupp f) H u then walsh f v else 0 := by
  classical
  have iff : tr (inc (perp H)) v = tr (inc (perp H)) u ↔ v + u ∈ H := by
    rw [← add_eq_zero_iff_eq', ← map_add, ← LinearMap.mem_ker,
      show LinearMap.ker (tr (inc (perp H))) = H from perp_perp H]
  rw [packet, walsh_shiftFilter]
  by_cases h : walsh f v = 0 <;> simp [mem_cell,wsupp,h,iff]

/-- Choose the witness before sampling a test. -/
theorem packet_point (f : Cube n → ℝ) (H : Space n) (u : Cube n) (hu : u ∈ wsupp f) :
    ∃ x, packet f H u x ≠ 0 := by
  by_contra! allzero
  have h := walsh_packet f H u u
  rw [ite_eq_left (self_cell H hu),walsh] at h
  apply (mem_filter.mp hu).2
  simpa [allzero] using h.symm

private lemma packet_enlarge (f : Cube n → ℝ) (H J : Space n) (h : H ≤ J)
    (T : Finset (Cube n)) (rep : ∀ y ∈ wsupp f, ∃ t ∈ T, y+t ∈ H)
    (u : Cube n) (iso : Isolated T J u) : packet f J u = packet f H u := by
  have eq : cell (wsupp f) J u = cell (wsupp f) H u := by
    apply Subset.antisymm _ (cell_mono _ h _)
    intro y hy
    obtain ⟨hy,rel⟩ := mem_cell.mp hy
    obtain ⟨t,ht,hit⟩ := rep y hy
    have e := iso t ht (plus_mem (h (by rwa [add_comm] : t+y ∈ H)) rel)
    exact mem_cell.mpr ⟨hy,e ▸ hit⟩
  funext x
  apply mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
  rw [← walsh_inversion, ← walsh_inversion]
  exact sum_congr rfl fun v _ => by rw [walsh_packet,walsh_packet,eq]

/-- Enlarging an isolated core packet introduces no further frequencies. The
larger projection sees only points of the test's accepting affine fiber. -/
theorem packet_survival (f V : Cube n → ℝ) (H W : Space n) (T : Finset (Cube n))
    (rep : ∀ y ∈ wsupp f, ∃ t ∈ T, y+t ∈ H)
    (depends : ∀ x y, x+y ∈ perp W → V x = V y)
    (u x : Cube n) (iso : Isolated T (H ⊔ W) u) (point : packet f H u x ≠ 0)
    (fire : V x = 1) : ∃ v ∈ wsupp (f*V), v+u ∈ H ⊔ W := by
  let J := H ⊔ W
  have atPoint : packet (f*V) J u x = packet f J u x := by
    apply sum_congr rfl
    intro t _
    have mem : inc (perp J) t + x + x ∈ perp W := by
      rw [add_assoc, add_self_cube, add_zero]
      exact perp_anti (show W ≤ J from le_sup_right) (inc_mem _ _)
    rw [Pi.mul_apply,depends _ x mem,fire,mul_one]
  rw [packet_enlarge f H J le_sup_left T rep u iso] at atPoint
  by_contra! hn
  apply point
  rw [← atPoint]
  apply mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
  rw [← walsh_inversion, mul_zero]
  refine sum_eq_zero fun v _ => ?_
  have no : v ∉ cell (wsupp (f*V)) J u := fun hv =>
    hn v (mem_cell.mp hv).1 (mem_cell.mp hv).2
  rw [walsh_packet,ite_eq_right no,zero_mul]

end
end AffineCoverRank.Flats
