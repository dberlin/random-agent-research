module

public import PromiseQuotientDual

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction Weighted Spectral ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D : ℕ} {f : Promise (Cube I)}

/-- A sensitive edge, with either orientation. Irrelevant coordinates
are to be restricted away before applying the total theorem. -/
def Essential (f : Promise (Cube I)) := ∀ i : I, ∃ z : Cube I, ∃ flip : Bool,
  ∀ b, f (Function.update z i b) = some (if flip then !b else b)

lemma edge_price (essential : Essential f) (both : ∀ i, Unbounded.Nonconstant (g i))
    {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (1/3)) (i : I) :
    actual g i ≤ D := by
  obtain ⟨z,flip,edge⟩ := essential i
  choose y hy using (show ∀ j, ∃ x, g j x = some (z j) from fun j => both j (z j))
  let u (x : Cube (J i)) : Blocks J := Function.update y i x
  have slot (j : Sigma J) : Deg (ordinary (J i)).coord 1 (fun x => (blocks J).coord j (u x)) := by
    obtain ⟨j,k⟩ := j
    by_cases e : j = i
    · subst j
      convert Deg.var (x:=(ordinary (J i)).coord) k using 1
      funext x
      simp [u,Bits.coord,blocks,bit,ordinary]
    convert Deg.constant (bit k (y j)) using 1
    funext x
    simp [u,Bits.coord,blocks,bit,Function.update_of_ne e]
  have d : Deg (ordinary (J i)).coord D (fun x => p (u x)) := by
    simpa only [Nat.mul_one] using a.1.subst u slot
  let t := if flip then (-1:ℝ) else 1
  apply minimum (B:=ordinary (J i)) (f:=g i) (p:=fun x => t*p (u x))
  refine ⟨d.smul t,?_,?_⟩
  · intro x
    rw [abs_mul,show |t|=1 by unfold t; split <;> norm_num,one_mul]
    exact a.2.1 _
  intro x b hb
  have legal : complete g (u x) (Function.update z i b) := by
    intro j
    by_cases e : j = i
    · subst j; simpa [u] using hb
    simpa [u,Function.update_of_ne e] using hy j
  have h := a.2.2 _ _ ((complete_value f legal).trans (edge b))
  cases flip <;> cases b <;> simpa [t,sgn] using h

/-- The law is chosen before the quotient, so that the same one is
valid for every subgroup K and every agreement price A. -/
theorem total_quotient (total : ∀ z, ∃ b, f z = some b) (essential : Essential f)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (positive : 0 < price (actual g) f) :
    let D := degree (blocks J) (composition f g)
    ∃ φ : Cube I → ℝ, Witness f φ ∧
      (∀ T, moment φ T ≠ 0 → price (actual g) f ≤ ∑ i ∈ T, actual g i) ∧
      ∀ K, Closed K → (quotientCost K (actual g) φ)^3 ≤ constant * D^2 * mass K D (actual g) φ ∧
        ∀ A, Discount K (actual g) φ A →
          (price (actual g) f-A)^3 ≤ constant * D^2 * mass K D (actual g) φ := by
  intro D
  obtain ⟨φ,test,pure⟩ := total_witness total positive
  obtain ⟨p,a⟩ := optimal (blocks J) (composition f g)
  have cap := edge_price essential both a
  have dp : 0 < D := by
    by_contra! h
    have e := reverse_weighted f g both
    change _ ≤ _ * D at e
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
    exact positive.not_ge e
  exact ⟨φ,test,pure,fun _ c => ⟨quotient_bound both cap dp c test a,
    fun _ cheap => quotient_discount both cap dp c test a cheap pure⟩⟩

end PartialComposition.PriceQuotient
