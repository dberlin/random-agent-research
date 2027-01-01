module

public import PromiseEndpointSeparation

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Round Unbounded
open scoped Classical
variable {I Ω : Type} {B : Bits I Ω} {g : Promise Ω} {d : ℕ}

/-- The multiplier cone is enlarged to *all* nonnegative degree-d
polynomials. This gives the required square inequalities at half degree
without having to close a projected SOS cone. -/
def payoff (g : Promise Ω) (q H : Ω → ℝ) (z : Ω × Bool) :=
  sgn z.2 * (label g z.1 * (1+H z.1) - q z.1) + H z.1/10

def game (B : Bits I Ω) (g : Promise Ω) (d : ℕ) :=
  {u : Ω × Bool → ℝ | ∃ q H, Deg B.coord d q ∧ Deg B.coord d H ∧ (∀ x, 0 ≤ H x) ∧ u = payoff g q H}

lemma convex_game (B : Bits I Ω) (g : Promise Ω) (d : ℕ) : Convex ℝ (game B g d) := by
  rintro _ ⟨p,F,dp,dF,nF,rfl⟩ _ ⟨q,H,dq,dH,nH,rfl⟩ a b ha hb hab
  refine ⟨_,_,(dp.smul a).add (dq.smul b),(dF.smul a).add (dH.smul b),
    fun x => add_nonneg (mul_nonneg ha (nF x)) (mul_nonneg hb (nH x)),?_⟩
  funext z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,payoff]
  rw [show b = 1-a by linarith only [hab]]
  ring

lemma boost_legal {t : ℝ} (low : 1/240000 ≤ t) (high : t ≤ 1) :
    2/3 ≤ iter 36 t ∧ iter 36 t ≤ 1 := by
  have nn : 0 ≤ t := by linarith
  obtain ⟨x,y⟩ := bounded nn high 36
  have u := convergence nn high 36
  have a := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr y)
  have b := mul_nonneg nn (nn.trans x)
  exact ⟨by nlinarith only [u,a,b,y],y⟩

lemma legal_close {q H : Ω → ℝ} (dq : Deg B.coord d q) (nn : ∀ x, 0 ≤ H x)
    (gap : ∀ z : Ω × Bool, (g z.1).isSome → payoff g q H z < 1-1/20000) :
    udeg B g (1/3) ≤ 3^36*d := by
  apply udeg_le (p:=fun x => iter 36 (q x/12))
  refine ⟨iter_deg (dq.div 12) 36,?_⟩
  intro x b hx
  have u := gap (x,true) (by simp [hx])
  have v := gap (x,false) (by simp [hx])
  have bounds : 1/240000 ≤ sgn b * (q x/12) ∧ sgn b * (q x/12) ≤ 1 := by
    cases b <;> norm_num [payoff,label,hx,sgn] at u v ⊢ <;> constructor <;> linarith only [u,v,nn x]
  have c := boost_legal bounds.1 bounds.2
  rw [abs_le]
  cases b <;> norm_num [sgn,Round.odd] at c ⊢ <;> constructor <;> linarith only [c]

variable [Fintype Ω]

theorem game_law (large : 3^36*d < udeg B g (1/3)) :
    ∃ μ : Ω × Bool → ℝ, (∀ z, 0 ≤ μ z) ∧ (∀ z, ¬ (g z.1).isSome → μ z = 0) ∧
      (∑ z, μ z) = 1 ∧ ∀ q H, Deg B.coord d q → Deg B.coord d H → (∀ x, 0 ≤ H x) →
      1-1/10000 ≤ ∑ z, μ z * payoff g q H z := by
  have inh : (game B g d).Nonempty :=
    ⟨_,_,_,Deg.constant 0,Deg.constant 0,fun _ => le_rfl,rfl⟩
  obtain ⟨μ,nn,off,total,hit⟩ := law_of_gap (fun z : Ω × Bool => (g z.1).isSome)
    (game B g d) (convex_game ..) inh (show 0 < (1-1/10000:ℝ) by norm_num)
    (show (1-1/10000:ℝ) < 1-1/20000 by norm_num) (by
      rintro _ ⟨q,H,dq,_,nH,rfl⟩ close
      exact large.not_ge (legal_close dq nH close))
  exact ⟨μ,nn,off,total,fun q H dq dH nH => hit _ ⟨q,H,dq,dH,nH,rfl⟩⟩

end PartialComposition.Endpoint
