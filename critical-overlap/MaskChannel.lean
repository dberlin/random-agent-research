module
public import ScoreLaw
public import CriticalSource

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory PaperLib.Probability.Concentration
open scoped Classical

abbrev VectorLaw (n : ℕ) := Measure (Fin n → ℝ)

def jointGrid (n : ℕ) (a b h : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {z | ∀ j : Fin (n+1), a * prefixSum n j.val z.1 + b * prefixSum n j.val z.2 ≤ h}

lemma measurableSet_jointGrid (n : ℕ) (a b h : ℝ) : MeasurableSet (jointGrid n a b h) := by
  simp only [jointGrid, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    ((measurable_const.mul ((measurable_prefixSum n j.val).comp measurable_fst)).add
      (measurable_const.mul ((measurable_prefixSum n j.val).comp measurable_snd))) measurable_const

def chance {X Y : Type} [MeasurableSpace Y] (ν : Measure Y) (E : Set (X × Y)) (x : X) : ℝ :=
  ν.real {y | (x,y) ∈ E}

def cost (q : ℝ) := q * -log q

def channelCost {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (E : Set (X × Y)) := ∫ x, cost (chance ν E x) ∂μ

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)
abbrev scores (n : ℕ) : VectorLaw n := Measure.pi fun _ : Fin n => p.scoreLaw
end Walk

namespace CriticalSource
variable (s : CriticalSource)

def maskWalk : Walk Bool where
  w := s.reveal
  z b := s.r * log 2 - (if b then log 2 else 0)
  nonneg b := (s.reveal_pos b).le
  norm := by simp [reveal]
  centered := by simp [reveal]; ring
  spread := by
    refine sum_pos' (fun b _ => mul_nonneg (s.reveal_pos _).le (sq_nonneg _))
      ⟨false, mem_univ _, mul_pos (s.reveal_pos _) (sq_pos_of_pos ?_)⟩
    simpa using mul_pos s.hr (log_pos (by norm_num : (1:ℝ) < 2))

def inputWalk (ha : 1/2 < s.a) : Walk Bool where
  w := s.bit
  z b := -log (s.bit b) - s.r * log 2
  nonneg b := (s.bit_pos b).le
  norm := by simp [bit]
  centered := by simp [bit]; linarith only [s.critical]
  spread := by
    have hlt := log_lt_log (sub_pos.mpr s.ha') (by linarith : 1-s.a < s.a)
    have he : -log (1-s.a) - s.r * log 2 ≠ 0 := by
      rw [s.critical]
      linarith only [mul_pos s.ha (sub_pos.mpr hlt)]
    exact sum_pos' (fun b _ => mul_nonneg (s.bit_pos _).le (sq_nonneg _))
      ⟨true, mem_univ _, mul_pos (s.bit_pos _) (sq_pos_of_ne_zero he)⟩

def maskGrid (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) :=
  jointGrid n s.maskWalk.sigma (s.inputWalk ha).sigma h

def gaussianCost (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) :=
  channelCost (stdGaussPi n) (stdGaussPi n) (s.maskGrid ha n h)

end CriticalSource
end
end CriticalOverlap
