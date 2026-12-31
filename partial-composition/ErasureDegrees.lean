module

public import SlotWidth
public import RouteDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Slot Unbounded
open scoped Classical
variable {N : ℕ} {P : Printed N}

/-- Delete arbitrary cube points; they need not have been legal. -/
def remaining (P : Printed N) (E : Finset (Cube (Fin N))) : Promise (Cube (Fin N)) :=
  fun x => if x ∈ E then none else P.family.promise x

lemma retained {E : Finset (Cube (Fin N))} {x : Cube (Fin N)} {b : Bool} :
    remaining P E x = some b ↔ x ∉ E ∧ P.family.promise x = some b := by
  by_cases hx : x ∈ E <;> simp [remaining,hx]

lemma exact_upper (P : Printed N) (E : Finset (Cube (Fin N))) :
    udeg (ordinary _) (remaining P E) 0 ≤ P.width := by
  refine udeg_le ⟨P.family.exact_degree.1,?_⟩
  intro x b hx
  rw [P.family.exact_degree.2 x b (retained.mp hx).2,sub_self,abs_zero]

lemma compare (P : Printed N) (E : Finset (Cube (Fin N))) (ε : ℝ) (lo : 0 ≤ ε) (hi : ε < 1) :
    sdeg (ordinary _) (remaining P E) ≤ udeg (ordinary _) (remaining P E) ε ∧
    udeg (ordinary _) (remaining P E) ε ≤ udeg (ordinary _) (remaining P E) 0 ∧
    udeg (ordinary _) (remaining P E) 0 ≤ P.width := by
  refine ⟨sign_le _ lo hi,?_,exact_upper P E⟩
  obtain ⟨p,deg,err⟩ := udeg_spec (ordinary _) (remaining P E) (le_refl (0:ℝ))
  exact udeg_le ⟨deg,fun x b hx => (err x b hx).trans lo⟩

theorem routed (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2^(N-reserve N)) :
    (4*groups N/11+1)^(plan N).length ≤ Signal.cost (valid large) 0 (plan N) ∧
      Signal.cost (valid large) 0 (plan N) ≤ sdeg (ordinary _) (remaining P E) := by
  obtain ⟨p,deg,ok⟩ := sign_spec (remaining P E)
  exact ⟨Signal.product_floor large,a.erasure large E few deg fun x hx b h =>
    ok x b (retained.mpr ⟨hx,h⟩)⟩

theorem paired (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2^(N-exactReserve N))
    {ε : ℝ} (lo : 0 ≤ ε) (hi : ε * railCount N (plan N).length < 1) :
    P.width ≤ 2 * udeg (ordinary _) (remaining P E) ε := by
  obtain ⟨p,deg,ok⟩ := udeg_spec (ordinary _) (remaining P E) lo
  exact a.exact_erasure large lo hi E few deg fun x hx b h => ok x b (retained.mpr ⟨hx,h⟩)

/-- The erasure set is common to the sign and approximation tests. -/
theorem full (a : Access N (plan N) P) (large : 32 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2^(N-slotReserve N)) :
    2 * P.width ≤ 11 * sdeg (ordinary _) (remaining P E) ∧
    (Plenty N → P.width ≤ 2 * sdeg (ordinary _) (remaining P E)) ∧
    ∀ ε, regime N ε → P.width ≤ 2 * udeg (ordinary _) (remaining P E) ε := by
  obtain ⟨p,deg,good⟩ := sign_spec (remaining P E)
  obtain ⟨sign,extra⟩ := (a.slot_erasure large E few deg).1
    (fun x hx b h => good x b (retained.mpr ⟨hx,h⟩))
  refine ⟨sign,extra,fun ε he => ?_⟩
  obtain ⟨q,d,ok⟩ := udeg_spec (ordinary _) (remaining P E) he.1
  exact (a.slot_erasure large E few d).2 ε he (fun x hx b h => ok x b (retained.mpr ⟨hx,h⟩))

end PartialComposition.Secret.Linear.Erasure
