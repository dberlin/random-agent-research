module

public import LawIdentical
public import LawInterval

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Identical
open Filter Topology Real

/-- The T-scale correction cannot be replaced by o(T), even at unit
    costs and a single fixed bias. Any prescribed multiple z of T is
    necessary at some fixed error independent of the bias and convention. -/
theorem necessary_scale {z : ℝ} (hz : 0 ≤ z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ b : ℝ, 0 < b → b < 1 → ∀ c : Convention,
      ∀ᶠ n in atTop, ∃ d : ℝ, IsLeast (Finite.costs c (weight n) (mean b n) ε) d ∧
        totalS (weight n) (mean b n) + z*(√((n:ℝ)+1)*b) < d ∧
        d ≤ totalS (weight n) (mean b n) + √(4/ε^2-1)*(√((n:ℝ)+1)*b) := by
  have p : 0 < stdGaussianCDF (-z) := lt_of_lt_of_le (by positivity) (stdGaussianCDF_neg_ge hz)
  obtain ⟨ε,lo,hi⟩ := exists_between (lt_min (show (0:ℝ) < 1 from zero_lt_one) p)
  have h := lt_min_iff.mp hi
  refine ⟨ε,lo,h.1,?_⟩
  intro b hb ha c
  have factor : 1 ≤ limitFactor c := by cases c <;> norm_num [limitFactor]
  have cut : ε < limitFactor c * stdGaussianCDF (-z) :=
    h.2.trans_le (le_mul_of_one_le_left p.le factor)
  filter_upwards [(curve hb ha c z).eventually (lt_mem_nhds cut)] with n greater
  obtain ⟨d,least,_,up⟩ := Finite.lawbound (w:=weight n) (b:=mean b n)
    (fun _ => zero_lt_one) (fun _ => (abs_of_pos hb).le.trans ha.le) lo h.1 c
  rw [← size hb]
  refine ⟨d,least,?_,up⟩
  obtain ⟨hd,f,hf,fit⟩ := least.1
  refine lt_of_not_ge fun le => ?_
  have small := (approxError_mono_deg (conv:=c) (w:=weight n) (b:=mean b n) hd le).trans
    ((approxError_le_of_feasible hf).trans fit)
  exact not_lt_of_ge small greater

end PartialComposition.ProductLaw.Identical
