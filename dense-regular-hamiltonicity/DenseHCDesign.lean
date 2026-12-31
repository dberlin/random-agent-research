module

public import DenseHCActive
public import DenseHCTrueGrouping
public import DenseHCPortfolio

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

/-- All constants here precede LPY35, in particular the enumeration bound. -/
structure Design (α : ℝ) where
  K : ℕ
  H : ℕ
  c : ℝ
  τ : ℝ
  density : 0 < α
  parts : 2 / α ≤ K
  kpos : 1 ≤ K
  heavy : 1 < H
  small : 0 < c
  below : c < 1
  degree : 4 * c * K ≤ α
  tau : 0 < τ
  tiny : τ < 1
  margin : τ ≤ c / 100
  install : ∀ u : ℝ, 0 < u → u ≤ τ → ∃ m : ℕ, ∀ n ≥ m, Installable c τ u n
  repairable : ∀ η : ℝ, 0 < η → ∃ σ, 0 < σ ∧ Repair K H (1 / α) (1 / K) η σ

variable {α : ℝ}

theorem design (lp : LPY42) (ha : 0 < α) : Nonempty (Design α) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (2 / α) 1)
  obtain ⟨parts,one⟩ := max_lt_iff.mp hK
  have kp : 1 ≤ K := by exact_mod_cast one.le
  have κ : 0 < 1 / (K : ℝ) := by positivity
  have kup : 1 / (K : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨H,hh,rep⟩ := repair K (1 / α) _ (by positivity) κ kup
  let c := min (1/2) (α / (4 * K))
  have cp : 0 < c := lt_min (by norm_num) (by positivity)
  have c1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have deg : 4 * c * K ≤ α := by
    have e := (le_div_iff₀ (show 0 < (4 : ℝ) * K by positivity)).mp (show c ≤ _ from min_le_right _ _)
    linarith
  obtain ⟨t,ht,inst⟩ := installable lp cp c1
  let τ := min (c / 100) (t / 8)
  have τp : 0 < τ := lt_min (by positivity) (by positivity)
  have low : τ ≤ c / 100 := min_le_left _ _
  have high : τ ≤ t / 8 := min_le_right _ _
  exact ⟨⟨K,H,c,τ,ha,parts.le,kp,hh,cp,c1,deg,τp,by linarith,low,
    inst τ τp (by linarith),rep⟩⟩

namespace Design
variable (d : Design α)

def imbalanceCap := d.K ^ 2 * d.H ^ (d.K ^ 2)

def thinCap := budget d.K (d.K ^ 2) * d.H ^ (d.K ^ 2)

noncomputable def coeffOff := 2 / α + 2 * (d.K : ℝ) ^ 2

theorem coeffOff_pos : 0 < d.coeffOff := by
  have hp := d.density
  unfold coeffOff; positivity

/-- Order-specific scale requirements. The lower bound on ν is used only to
truncate the portfolio, never to define any small input tolerance. -/
structure Window (j n : ℕ) (σ : ℝ) : Prop where
  positive : 0 < σ
  repair : Repair d.K d.H (1 / α) (1 / d.K) (min d.c (d.c * scale j / 2)) σ
  fit : ((d.H ^ (d.K ^ 2) : ℕ) : ℝ) ≤ σ * n
  thin : d.thinCap < n
  install : Installable d.c d.τ (d.c * scale j) n

theorem window (j : ℕ) (hj : scale j ≤ d.τ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ m : ℕ, ∀ n ≥ m, d.Window j n σ := by
  have pos := mul_pos d.small (scale_pos j)
  obtain ⟨σ,sp,rep⟩ := d.repairable _ (lt_min d.small (half_pos pos))
  have ut := (mul_le_of_le_one_left (scale_pos j).le d.below.le).trans hj
  obtain ⟨m,install⟩ := d.install _ pos ut
  obtain ⟨M,bM⟩ := exists_nat_gt (((d.H ^ (d.K ^ 2) : ℕ) : ℝ) / σ)
  refine ⟨σ,sp,max m (max M (d.thinCap + 1)),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact ⟨sp,rep,by linarith [(div_lt_iff₀ sp).mp (bM.trans_le (Nat.cast_le.mpr h₃))],
    h₄,install n h₁⟩

/-- One scale, independent of n, supplies a tolerance for the LPY exceptions.
It covers the empty branches j where the expansion scale exceeds τ. -/
theorem tune (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ f : ℝ, 0 < f ∧ 4 * f ≤ α ∧ 2 * f ≤ ε ∧ d.coeffOff * f ≤ ε ∧
      ∃ m : ℕ, ∀ n ≥ m, scale j ≤ d.τ → ∃ σ, d.Window j n σ ∧ d.coeffOff * f ≤ σ := by
  have win : ∃ σ : ℝ, 0 < σ ∧ ∃ m : ℕ, ∀ n ≥ m, scale j ≤ d.τ → d.Window j n σ := by
    by_cases low : scale j ≤ d.τ
    · obtain ⟨σ,sp,m,w⟩ := d.window j low
      exact ⟨σ,sp,m,fun n h _ => w n h⟩
    · exact ⟨1,zero_lt_one,0,fun _ _ h => (low h).elim⟩
  obtain ⟨σ,hσ,m,w⟩ := win
  let f := min (α / 4) (min (ε / 2) (min ε σ / d.coeffOff))
  have hp : 0 < f := lt_min (div_pos d.density (by norm_num))
    (lt_min (half_pos he) (div_pos (lt_min he hσ) d.coeffOff_pos))
  have h1 : f ≤ α / 4 := min_le_left _ _
  have h2 : f ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : f ≤ min ε σ / d.coeffOff := (min_le_right _ _).trans (min_le_right _ _)
  have le : d.coeffOff * f ≤ min ε σ := by rw [mul_comm]; exact (le_div_iff₀ d.coeffOff_pos).mp h3
  exact ⟨f,hp,by linarith,by linarith,le.trans (min_le_left _ _),m,
    fun n h low => ⟨σ,w n h low,le.trans (min_le_right _ _)⟩⟩

end Design
end DenseHC.Factor
