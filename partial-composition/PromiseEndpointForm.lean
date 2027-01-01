module

public import PromiseEndpointMatch
public import PromiseEndpointInertia

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral QuadraticMap
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ} {α β p q : V Ω}

/-- Fill undefined labels by +1 for the ambient space only. Encoded
vectors vanish there, so neither the legal law nor its moments change. -/
def sign (g : Promise Ω) (x : Ω) : ℝ := if g x = some false then -1 else 1

def form (g : Promise Ω) := weightedSumSquares ℝ (sign g)
def graph (g : Promise Ω) (R : Op Ω) := form g + (form g).comp R

lemma form_eval (g : Promise Ω) (p : V Ω) : form g p = ∑ x, sign g x * (p x*p x) :=
  weightedSumSquares_apply (sign g) p

lemma graph_eval (g : Promise Ω) (R : Op Ω) (p : V Ω) : graph g R p = form g p + form g (R p) := rfl

omit [Fintype Ω] in
lemma sign_cases (g : Promise Ω) (x : Ω) : sign g x = -1 ∨ sign g x = 1 := by
  unfold sign; split <;> simp

lemma form_encode {μ : V Ω} (off : ∀ x, g x = none → μ x = 0) (s : V Ω) :
    form g (encode μ s) = ∑ x, encode μ s x * encode μ s x * label g x := by
  rw [form_eval]
  apply sum_congr rfl
  intro x _
  cases hx : g x with
  | none => simp [sign,label,hx,encode,amp,off x hx]
  | some b => cases b <;> simp [sign,label,hx,sgn]

lemma oriented_form (law : Oriented B g r α β) (matchPQ : Matched B α β r p q) :
    form g q ≤ form g p + 1/5 * dot p p := by
  have h := match_orientation law matchPQ
  obtain ⟨s,_,rfl,rfl⟩ := matchPQ
  rw [form_encode (fun x hx => (law.off x hx).2),form_encode (fun x hx => (law.off x hx).1)]
  exact h

lemma amp_unit (μ : V Ω) (nn : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1) : dot (amp μ) (amp μ) = 1 := by
  unfold dot
  exact (sum_congr rfl (fun x _ => show amp μ x * amp μ x = μ x by
    rw [← _root_.sq,amp,Real.sq_sqrt (nn x)])).trans mass

lemma amp_mean {μ : V Ω} (nn : ∀ x, 0 ≤ μ x) (off : ∀ x, g x = none → μ x = 0) :
    form g (amp μ) = mean μ (label g) := by
  have e := form_encode (g:=g) off (fun _ => 1)
  rw [encode_mean μ nn] at e
  rw [show encode μ (fun _ => 1) = amp μ from funext fun _ => mul_one _] at e
  simpa only [one_mul] using e

lemma endpoints (law : Oriented B g r α β) :
    dot (amp α) (amp α) = 1 ∧ dot (amp β) (amp β) = 1 ∧
    2*(1-1/10000) ≤ form g (amp α) - form g (amp β) := by
  have a := fun x => (law.nonneg x).1
  have b := fun x => (law.nonneg x).2
  refine ⟨amp_unit _ a law.mass,amp_unit _ b law.other,?_⟩
  rw [amp_mean a (fun x hx => (law.off x hx).1),amp_mean b (fun x hx => (law.off x hx).2)]
  exact law.corr

/-- All moving amplitudes have cost-free zero mass at illegal points. -/
lemma matched_off (law : Oriented B g r α β) (h : Matched B α β r p q) (x : Ω) (hx : g x = none) :
    p x = 0 ∧ q x = 0 := by
  obtain ⟨s,_,rfl,rfl⟩ := h
  simp [encode,amp,(law.off x hx).1,(law.off x hx).2]

end PartialComposition.Endpoint
