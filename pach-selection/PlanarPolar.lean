module

public import PlanarMenu

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set

lemma direction_turn (u : ℝ) : direction (u+2*π) = direction u := by
  ext i; fin_cases i <;> simp [direction]

lemma direction_period (u : ℝ) (k : ℤ) : direction (u+k*(2*π)) = direction u := by
  have hs (j : ℤ) : direction (u+((j+1:ℤ):ℝ)*(2*π)) = direction (u+j*(2*π)) := by
    rw [show u+((j+1:ℤ):ℝ)*(2*π) = u+j*(2*π)+2*π by push_cast; ring,direction_turn]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => exact (hs n).trans ih
  | pred n ih =>
    have h := hs (-↑n-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

lemma sector_period (p : Plane) (a b : ℝ) (k : ℤ) :
    sector p (a+k*(2*π)) (b+k*(2*π)) = sector p a b := by
  ext x; constructor
  · rintro ⟨u,hu,r,hr,hx⟩
    refine ⟨u-k*(2*π),⟨by linarith only [hu.1],by linarith only [hu.2]⟩,r,hr,?_⟩
    rw [← direction_period (u-k*(2*π)) k,sub_add_cancel]; exact hx
  · rintro ⟨u,hu,r,hr,hx⟩
    refine ⟨u+k*(2*π),⟨by linarith only [hu.1],by linarith only [hu.2]⟩,r,hr,?_⟩
    rw [direction_period]; exact hx

lemma sector_turn (p : Plane) (a b : ℝ) : sector p (a+2*π) (b+2*π) = sector p a b := by
  simpa using sector_period p a b 1

lemma lift_level (a u : ℝ) : ∃ k : ℤ, u+k*(2*π) ∈ Ioc a (a+2*π) := by
  let z := (a-u)/(2*π)
  have hp : 0 < 2*π := by positivity
  have hlo : (⌊z⌋:ℝ)*(2*π) ≤ a-u := (le_div_iff₀ hp).mp (Int.floor_le z)
  have hhi : a-u < ((⌊z⌋:ℝ)+1)*(2*π) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one z)
  refine ⟨⌊z⌋+1,?_⟩
  push_cast
  constructor <;> linarith only [hlo,hhi]

/-- The left-horizontal convention is used throughout; the zero vector
is allowed and needs no exceptional direction. -/
theorem polar_cover (p : Plane) (a : ℝ) (x : Plane) :
    ∃ u ∈ Ioc a (a+2*π), ∃ r : ℝ, 0 ≤ r ∧ x = p + r • direction u := by
  let z : ℂ := ⟨p 0-x 0,x 1-p 1⟩
  obtain ⟨k,hk⟩ := lift_level a z.arg
  refine ⟨_,hk,‖z‖,norm_nonneg _,?_⟩
  rw [direction_period]
  have hr : ‖z‖ * cos z.arg = p 0-x 0 := Complex.norm_mul_cos_arg z
  have hi : ‖z‖ * sin z.arg = x 1-p 1 := Complex.norm_mul_sin_arg z
  ext i; fin_cases i <;> simp [direction] <;> linarith only [hr,hi]

lemma sector_mono {p : Plane} {a b c d : ℝ} (ha : a ≤ b) (hd : c ≤ d) :
    sector p b c ⊆ sector p a d := by
  rintro _ ⟨u,hu,r,hr,hx⟩
  exact ⟨u,⟨ha.trans hu.1,hu.2.trans hd⟩,r,hr,hx⟩

lemma sector_split (p : Plane) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    sector p a c = sector p a b ∪ sector p b c := by
  refine Subset.antisymm ?_ (union_subset (sector_mono le_rfl hbc) (sector_mono hab le_rfl))
  rintro x ⟨u,hu,r,hr,hx⟩
  rcases le_total u b with h | h
  · exact Or.inl ⟨u,⟨hu.1,h⟩,r,hr,hx⟩
  · exact Or.inr ⟨u,⟨h,hu.2⟩,r,hr,hx⟩

end PachSelection.OppositeThirds
