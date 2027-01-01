module

public import PromiseBernsteinSlope

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Unbounded
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω}
  {T : ℝ} {row : ℝ → V Ω}

private lemma mean_lower (h : Bridge B g T row) (t : ℝ) {p : V Ω} {c : ℝ}
    (good : ∀ x, row t x ≠ 0 → c ≤ p x) : c ≤ mean (row t) p := by
  calc
    c = ∑ x, row t x*c := by rw [← sum_mul,h.mass,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      by_cases z : row t x = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (good x z) (h.nonneg t x)

private lemma mean_upper (h : Bridge B g T row) (t : ℝ) {p : V Ω} {c : ℝ}
    (good : ∀ x, row t x ≠ 0 → p x ≤ c) : mean (row t) p ≤ c := by
  calc
    _ ≤ ∑ x, row t x*c := by
      apply sum_le_sum
      intro x _
      by_cases z : row t x = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (good x z) (h.nonneg t x)
    _ = c := by rw [← sum_mul,h.mass,one_mul]

/-- Every all-time legal bridge with the physical polynomial bandwidth
property needs at least reciprocal promise-only approximate degree. -/
theorem Bridge.converse [Fintype I] (h : Bridge B g T row) :
    1 ≤ T * (udeg B g (1/3):ℝ) := by
  obtain ⟨p,deg,hit⟩ := udeg_spec B g (by norm_num : (0:ℝ) ≤ 1/3)
  have left : mean (row 0) p ≤ -(2/3) := by
    apply mean_upper h 0
    intro x nz
    have e : g x = some false := by by_contra bad; exact nz (h.start x bad)
    have s := (abs_le.mp (hit x false e)).2
    norm_num [sgn] at s
    linarith only [s]
  have right : 2/3 ≤ mean (row T) p := by
    apply mean_lower h T
    intro x nz
    have e : g x = some true := by by_contra bad; exact nz (h.finish x bad)
    have s := (abs_le.mp (hit x true e)).1
    norm_num [sgn] at s
    linarith only [s]
  have bounds (t : ℝ) (x : Ω) (nz : row t x ≠ 0) : |p x| ≤ 4/3 := by
    cases eq : g x with
    | none => exact (nz (h.legal t x eq)).elim
    | some b =>
      have s := abs_le.mp (hit x b eq)
      have q := abs_le.mp (abs_sgn b).le
      rw [abs_le]; constructor <;> linarith only [s,q]
  have unit (t : ℝ) : |mean (row t) p*(3/4)| ≤ 1 := by
    have hi : mean (row t) p ≤ 4/3 := mean_upper h t fun x nz => (abs_le.mp (bounds t x nz)).2
    have lo : -(4/3) ≤ mean (row t) p := mean_lower h t fun x nz => (abs_le.mp (bounds t x nz)).1
    rw [abs_le]; constructor <;> linarith only [hi,lo]
  have chord := Bernstein.chord ((h.band deg).scale (3/4)) unit h.positive
  rw [mul_comm T]
  linarith only [chord,left,right]

end PartialComposition.Endpoint
