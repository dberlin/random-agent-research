module

public import FaceRoundMix

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {p : ι → ℝ}

def Outcome (m : ℕ) (p z : ι → ℝ) := Feasible m z ∧ (∀ k, z k = 0 ∨ z k = 1) ∧
  ∀ k ∉ fractional p, z k = p k

abbrev Expect (ι : Type) := ((ι → ℝ) → ℝ) →ₗ[ℝ] ℝ

structure Law (m : ℕ) (p : ι → ℝ) (E : Expect ι) : Prop where
  upper : ∀ (f : (ι → ℝ) → ℝ) (b : ℝ), (∀ z, Outcome m p z → f z ≤ b) → E f ≤ b
  mean : ∀ k, E (fun z => z k) = p k
  pair : ∀ k l, k ≠ l → E (fun z => z k*z l) ≤ p k*p l

lemma Outcome.lift {i j : ι} (hi : i ∈ fractional p) (hj : j ∈ fractional p) {d : ℝ}
    {z : ι → ℝ} (hz : Outcome m (slide p i j d) z) : Outcome m p z := by
  refine ⟨hz.1,hz.2.1,fun k hk => ?_⟩
  obtain ⟨hn,he⟩ := slide_fixed hi hj hk d
  exact (hz.2.2 k hn).trans he

lemma combine {i j : ι} (hi : i ∈ fractional p) (hj : j ∈ fractional p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {E G : Expect ι}
    (he : Law m (slide p i j a) E) (hg : Law m (slide p j i b) G) :
    Law m p ((b/(a+b)) • E + (a/(a+b)) • G) := by
  have hl : 0 ≤ b/(a+b) := by positivity
  have hr : 0 ≤ a/(a+b) := by positivity
  constructor
  · intro f c h
    change b/(a+b)*E f+a/(a+b)*G f ≤ c
    have h₁ := he.upper f c (fun z hz => h z (hz.lift hi hj))
    have h₂ := hg.upper f c (fun z hz => h z (hz.lift hj hi))
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hl) (mul_le_mul_of_nonneg_left h₂ hr)).trans_eq ?_
    rw [← add_mul,← add_div,add_comm b a,div_self (add_pos ha hb).ne',one_mul]
  · intro k
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he.mean,hg.mean]
    exact slide_mean ha hb p i j k
  intro k l h
  change b/(a+b)*E (fun z => z k*z l)+a/(a+b)*G (fun z => z k*z l) ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left (he.pair _ _ h) hl)
    (mul_le_mul_of_nonneg_left (hg.pair _ _ h) hr)).trans (slide_product ha hb h p i j)

/-- Preserves all means and the fixed cardinality, leaves integral entries
untouched, and never increases the expectation of a distinct pair product. -/
theorem dependent_round (hp : Feasible m p) : ∃ E : Expect ι, Law m p E := by
  suffices h : ∀ N : ℕ, ∀ p : ι → ℝ, Feasible m p → (fractional p).card ≤ N → ∃ E : Expect ι, Law m p E from
    h _ p hp le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p hf hn
    rcases eq_empty_or_nonempty (fractional p) with h₀|h₀
    · have ho : Outcome m p p := ⟨hf,fun i => hf.boundary (by simp [h₀]),fun _ _ => rfl⟩
      exact ⟨LinearMap.proj p,fun f b h => h p ho,fun _ => rfl,fun _ _ _ => le_rfl⟩
    obtain ⟨i,hi⟩ := h₀
    obtain ⟨j,hj,hij⟩ := hf.partner hi
    obtain ⟨E,he⟩ := ih _ ((slide_lt hi hj hij).trans_le hn) _ (hf.slide hij) le_rfl
    obtain ⟨G,hg⟩ := ih _ ((slide_lt hj hi hij.symm).trans_le hn) _ (hf.slide hij.symm) le_rfl
    exact ⟨_,combine hi hj (reach_pos hi hj) (reach_pos hj hi) he hg⟩

end PachSelection.GramLift.Rounding
