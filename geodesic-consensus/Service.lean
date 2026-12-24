module

public import Choice

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {owner : J → Option I} {orig current : Word I → Word J} {f : Word J → Bool} {d : Bool}
  {C : Set (Word I)} {c : ℝ} {K u : ℕ}

/-- One fixed choice of rate works on every slice. -/
structure ScaleFits (u K : ℕ) (c : ℝ) : Prop where
  pos : 1 ≤ u
  wide : 64*(256*((K/2:ℕ)+1:ℝ)*price c) ≤ scale u

/-- The two resources for a slice: increase live density by paying for
signed pins, or keep half the live mass by prescribing arbitrary marks. -/
structure Service (L : Set (Word I)) (marked : Finset I → Set (Word I)) (u : ℕ) : Prop where
  reset : ∃ S : Finset I, S.card ≤ signCost u ∧ ∃ a, (1/2:ℝ)^depth u < density (cylinder L S a)
  survive : toss univ (sparseRate u) (fun R => bit (¬density L/2 ≤ density (marked R))) ≤ 3/4

theorem Chart.service (h : Chart owner univ current)
    (keep : ∀ a b i, i ∈ (univ : Finset I) → a i = b i → ∀ j, owner j = some i → orig a j = current b j)
    (low : ∀ z ∈ C, W f (orig z) ≤ K) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C)
    (fits : ScaleFits u K c) (mass : (1/2:ℝ)^(4*depth u) ≤ density {x | f (current x) = d})
    (mark : Finset I → Word I → Word J)
    (away : ∀ R x j, j ∉ bits owner R → mark R x j = current x j) :
    Service {x | f (current x) = d} (fun R => {x | f (mark R x) = d}) u := by
  let L := univ.filter fun x => f (current x) = d
  have live (x) : x ∈ L ↔ f (current x) = d := by simp [L]
  have same : {x | f (current x) = d} = (L : Set (Word I)) := by ext; exact (live _).symm
  rw [same] at mass ⊢
  obtain ⟨plan,fill⟩ := h.refresh keep live low hc hC
  have val := price_ge hc
  have pos : 0 < price c := by linarith
  refine ⟨plan.dyadic fits.pos (by positivity) fits.wide mass,
    plan.sparse fits.pos fits.wide mass _ ?_⟩
  intro R x _ good dis
  have eq : plan.move R x = R := (plan.aligned _ _ good).trans (sdiff_eq_self_of_disjoint dis)
  have ok := fill R x good
  rw [eq] at ok
  exact ok _ (away R x)

variable {L : Set (Word I)} {marked : Finset I → Set (Word I)}

theorem Service.retire (h : Service L marked u) (U : Finset I) (large : 192*signCost u ≤ U.card) :
    ∃ R, ¬Disjoint R U ∧ density L/2 ≤ density (marked R) := by
  have e : 0 < (signCost u:ℝ) := by
    unfold signCost; push_cast; have := scale_pos u; positivity
  apply nonempty_retirement U (sparseRate_mem u) _ _ h.survive
  unfold sparseRate
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have g : 192*(signCost u:ℝ) ≤ U.card := by exact_mod_cast large
  linarith

theorem Service.advance (h : Service L marked u) (H : Set (Word I)) (pos : 0 < rare H)
    (short : -Real.log (rare H)*sparseRate u ≤ 1) :
    ∃ R : Finset I, (R.card = 1 ∨ density L/2 ≤ density (marked R)) ∧
      density H + rare H*(-Real.log (rare H))*sparseRate u/128 ≤ density (spread R H) :=
  projection_choice H (sparseRate_mem u) pos short _ h.survive

end
end GeodesicConsensus
