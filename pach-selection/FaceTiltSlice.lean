module

public import FaceTiltPrecision

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Finset Real MeasureTheory
variable {κ τ : Type} [Fintype κ] [Fintype τ] {P : Matrix κ κ ℝ}

def halfBell (s : ℝ) := gate true s * exp (-(1/2)*s^2)

lemma halfBell_integral : (∫ s, halfBell s) = √(2*π)/2 := by
  rw [show 2*π = π/(1/2) by ring,← integral_gaussian_Ioi (1/2),← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (.of_forall fun z => by simp [halfBell,gate,Set.indicator])

lemma halfBell_int : Integrable halfBell := by
  by_contra hi
  have h := integral_undef hi
  rw [halfBell_integral] at h
  exact (show 0 < √(2*π)/2 by positivity).ne' h

lemma halfBell_pair (c : ℝ) : (∫ p : ℝ × ℝ, c*(halfBell p.1*halfBell p.2)) = π/2*c := by
  rw [Measure.volume_eq_prod,integral_const_mul,integral_prod_mul,halfBell_integral]
  have h := Real.sq_sqrt (show 0 ≤ 2*π by positivity)
  linarith only [congrArg (c * ·) h]

lemma mask_cases (w : τ → ℝ) : mask true w = 0 ∨ (∀ k, 0 ≤ w k) ∧ mask true w = 1 := by
  by_cases h : ∀ k, 0 < w k
  · exact .inr ⟨fun k => (h k).le,by simp [mask,positiveMask,h]⟩
  push Not at h
  obtain ⟨k,hk⟩ := h
  left
  exact prod_eq_zero (mem_univ k) (by simp [not_lt.mpr hk])

variable [DecidableEq κ]

omit [Fintype κ] in
lemma line_nonnegative {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) (i j : κ) :
    0 ≤ line x i s j := by
  by_cases e : j = i
  · subst j; simpa [line] using add_nonneg (hx i) hs
  simpa [line,e] using hx j

lemma line_upper (hp : P.PosDef) (hn : ∀ i j, 0 ≤ P i j) (hd : ∀ i, 1 ≤ P i i)
    {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) (i : κ) :
    bell P (line x i s) ≤ bell P x*exp (-(1/2)*s^2) := by
  have he : 0 ≤ (P *ᵥ x) i := sum_nonneg fun j _ => mul_nonneg (hn i j) (hx j)
  rw [bell,bell,line_quad hp,← exp_add,exp_le_exp]
  linarith only [mul_nonneg hs he,mul_le_mul_of_nonneg_left (hd i) (sq_nonneg s)]

lemma slice_upper (hp : P.PosDef) (hn : ∀ i j, 0 ≤ P i j) (hd : ∀ i, 1 ≤ P i i)
    (e : Fin 2 ⊕ τ ≃ κ) (w : τ → ℝ) (p : ℝ × ℝ) :
    let x := splitPair e (MeasurableEquiv.finTwoArrow.symm p,w)
    mask true x*bell P x ≤ (mask true w*bell P (splitPair e (0,w)))*(halfBell p.1*halfBell p.2) := by
  dsimp only
  let z := splitPair e (0,w)
  let i := e (.inl 0)
  let j := e (.inl 1)
  rw [mask_split,two_lines]
  change mask true w*gate true p.1*gate true p.2*bell P (line (line z i p.1) j p.2) ≤ _
  rcases mask_cases w with h|⟨hw,h⟩
  · simp [h]
  have hz (k : κ) : 0 ≤ z k := by
    obtain ⟨a,rfl⟩ := e.surjective k
    cases a with
    | inl a => simp [z,read_left]
    | inr a => simpa only [z,read_right] using hw a
  by_cases hs : 0 < p.1
  · by_cases ht : 0 < p.2
    · have hb := line_upper hp hn hd (line_nonnegative hz hs.le i) ht.le j
      have hc := line_upper hp hn hd hz hs.le i
      simp only [h,halfBell,gate,ite_true,hs,ht,one_mul]
      exact hb.trans ((mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq (mul_assoc _ _ _))
    simp [halfBell,gate,ht]
  simp [halfBell,gate,hs]

end PachSelection.Orthant.Flux
