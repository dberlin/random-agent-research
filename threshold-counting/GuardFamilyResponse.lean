module
public import GuardFamilyPrice

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open Finset Counted ProductPanel ProjectionGuard ProjectionGuard.GuardPanel Certified.Records

private lemma stored {D : Type} {m : ℕ} (xs : Fin m → D → Bool) (accept : (D → Bool) → Bool) :
    eventFrequency (A:=fun _ : D => Bool) (List.ofFn xs).get accept =
      eventFrequency (A:=fun _ : D => Bool) xs accept := by
  let g (n : ℕ) (x : D → Bool) := if accept x then (n : ℚ)⁻¹ else 0
  have hf (l : List (D → Bool)) : eventFrequency (A:=fun _ : D => Bool) l.get accept =
      (l.map (g l.length)).sum := by
    rw [eventFrequency,← List.sum_ofFn]
    change (List.ofFn (g l.length ∘ l.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [hf,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

variable {F D : Type} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]
  [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)] {d : ℕ} {ε : ℚ}
  (L E : ∀ f, I f → D → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (sparse : ∀ f i, (rowSupport (realRows (E f)) i).card ≤ d) (μ : D → Bool → ℚ)

/-- Pay for selecting five input arrays and the family order, then
use only this family's circuit on the shared list. -/
def askFamily (fo : Order F) (f : F) (ko : Order (K f)) (xs : List (D → Bool))
    (table : Certified.Records.Query) : Counted ℚ := do
  tick (10*fo.items.length)
  ask (L f) (E f) (θ f) (β f) (τ f) ko xs.get table

/-- The separate-family assertion in Theorem 7. The common sample need
not be re-generated when the family, output order or event changes. -/
theorem guarded_families [Nonempty F] (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    let H := Fintype.card F
    let T := familyBase L E θ β τ μ ε
    let z := familyRun L E θ β τ sparse μ he
    z.val.length = Families.listLength (Families.patterns K) H ε ∧ 0 < z.val.length ∧
    (∀ x ∈ z.val, 0 < wordMass (A:=fun _ : D => Bool) μ x) ∧
    z.cost ≤ H^650 * T^(familyExponent*2^d) ∧
    ∀ (fo : Order F) (f : F) (ko : Order (K f)) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let p := event ∘ outputs L E θ β τ f
      let a := askFamily L E θ β τ fo f ko z.val (truth ko po event)
      a.val = eventFrequency (A:=fun _ : D => Bool) z.val.get p ∧ a.val ∈ Set.Icc (0:ℚ) 1 ∧
      |a.val - eventMass (A:=fun _ : D => Bool) μ p| ≤ ε ∧
      z.cost + a.cost ≤ H^650 * T^((familyExponent+1)*2^d) := by
  intro H T z
  obtain ⟨tape,len,pos,supp,acc,fee⟩ := families_list_clock L E θ β τ sparse μ hw total he h1
  have eq : z.val = List.ofFn (familyWords L E θ β τ sparse μ he) := tape
  refine ⟨len,pos,?_,?_,fun fo f ko po event => ?_⟩
  · rw [eq]
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  · unfold H T z
    exact fee
  intro p a
  have val : a.val = eventFrequency (A:=fun _ : D => Bool) z.val.get p := by
    rw [show a = askFamily L E θ β τ fo f ko z.val (truth ko po event) from rfl,askFamily,bind_val]
    exact ask_value (L f) (E f) (θ f) (β f) (τ f) ko z.val.get po event
  rw [val]
  refine ⟨rfl,eventFrequency_mem pos _ _,?_,?_⟩
  · rw [eq,stored]
    exact acc f event
  have b := budget_each L E θ β τ μ he h1 f
  have hp : 1 ≤ H := Fintype.card_pos
  have ht : T ≤ H*T := Nat.le_mul_of_pos_left _ hp
  have hk : Families.patterns K ≤ H*T := Finset.sup_le fun i _ =>
    (budget_each L E θ β τ μ he h1 i).patterns.trans ht
  have hl : z.val.length ≤ (H*T)^10 := len.le.trans (family_length (b.two.trans ht) hk
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) b.two)) he (b.prec.trans ht))
  unfold H T
  refine include_family (H := (Fintype.card F)^650) b.two (by decide : 128 ≤ familyExponent) fee ?_
  unfold a askFamily
  rw [bind_cost,tick_cost,fo.length]
  exact family_query_bound (H := Fintype.card F) b hp ko z.val hl po event

end ThresholdCounting.Gcost.Query
