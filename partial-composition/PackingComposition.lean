module

public import PackingPhysical

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)} {x : Cube I} {b : Bool}

lemma nonneg_price {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : f x = some b)
    {d : ℝ} (hd : d ∈ weightedDegrees w f) : 0 ≤ d := by
  obtain ⟨Q,deg,_,legal⟩ := hd
  by_contra! bad
  have vanish : Q x = 0 := by
    rw [ProductLaw.walsh_expansion Q]
    exact sum_eq_zero fun J _ => by
      rw [deg J (bad.trans_le (sum_nonneg fun i _ => hw i)),zero_mul]
  have l := legal x b hx
  rw [vanish,mul_zero] at l
  norm_num at l

private lemma change_count {K : Type} {a b : Fintype (Cube K)}
    {F : Promise (Cube K)} {y : Cube K} {w : K → ℝ} {r : ℝ}
    (est : @cost K (Cube K) a (ordinary K) F y w ≤ r) :
    @cost K (Cube K) b (ordinary K) F y w ≤ r := by
  rw [Subsingleton.elim b a]
  exact est

/-- Packing lower bound at the two actual weighted-degree optima. We
    allow nonnegative real tariffs on each physical bit independently. -/
theorem weighted_composition {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {u : Blocks J} {w : Sigma J → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hu : complete g u x) (hx : f x = some b) :
    ∃ d e : ℝ, IsLeast (weightedDegrees w (physical (composition f g))) d ∧
      IsLeast (weightedDegrees w (physical (wildcard f g))) e ∧ 0 ≤ d ∧ d ≤ e ∧
      4/(3*π^2)*cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤ d^2 ∧
      4/(3*π^2)*cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤ e^2 := by
  have legal := physical_legal hu hx
  have ext : Extends (physical (composition f g)) (physical (wildcard f g)) :=
    fun z => composition_le_wildcard f g ((flatten J).symm z)
  obtain ⟨d,first,price⟩ := weighted_minimum hw legal
  obtain ⟨e,second,_⟩ := weighted_minimum hw (ext _ _ legal)
  have nn := nonneg_price hw legal first.1
  have le : d ≤ e := by
    obtain ⟨Q,deg,bound,test⟩ := second.1
    exact first.2 ⟨Q,deg,bound,fun y c h => test y c (ext y c h)⟩
  have physical_bound : cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤
      3 * π^2 / 4 * d^2 := by
    rw [← physical_cost f hu (fun i => sq_nonneg (w i))]
    exact change_count price
  have sharp : 4/(3*π^2)*cost (ordinary I) f x (innerCosts g u (fun s => w s^2)) ≤ d^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 3*π^2)]
    linarith only [physical_bound]
  exact ⟨d,e,first,second,nn,le,sharp,sharp.trans (pow_le_pow_left₀ nn le _)⟩

end PartialComposition.FractionalPacking
