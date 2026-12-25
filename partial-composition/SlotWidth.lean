module
public import SlotIteration
public import PromiseExact
public import PromiseFailures

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded Slot
open scoped Classical
noncomputable section
variable {N d : ℕ} {P : Printed N}

def slotReserve (N : ℕ) :=
  N / (2 * groups N) + rows N * alphabet 4 * groups N ^ (plan N).length

/-- Choose the reserve before the test, accuracy, outside assignment and
    polynomial. Sign failures include zeros. Approximation failures are strict. -/
theorem Access.slot_restriction (a : Access N (plan N) P) (large : 32 ≤ depth N) :
    ∃ S : Finset (Fin N), S.card ≤ slotReserve N ∧ ∀ y : Cube (Fin N),
      ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p →
      (11*d < 2*P.width ∨ (Plenty N ∧ 2*d < P.width) →
        ∃ x, fails P p x ∧ ∀ i, i ∉ S → x i = y i) ∧
      (2*d < P.width → ∀ ε, regime N ε → ∃ x, misses P ε p x ∧ ∀ i, i ∉ S → x i = y i) := by
  have h : 16 ≤ depth N := by omega
  have width : P.width = groups N ^ (plan N).length :=
    (Fintype.card_congr ((position N (plan N)).trans a.place)).symm.trans (Fintype.card_fin _)
  obtain ⟨S,size,cover⟩ := embed a h (rows N)
  refine ⟨S,size,fun y d p deg => ⟨?_,?_⟩⟩
  · intro small
    have witness : ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I))
        (r : Rails (valid h) (plan N) f), d < sdeg (ordinary _) f ∧
        ∀ i, InRows N (rows N) (plan N) (r.wire i) := by
      rw [width] at small
      rcases small with weak | ⟨space,strong⟩
      · obtain ⟨I,inst,f,r,hard,pack⟩ := packed large (valid h) .sign
        simp only [Test.hard] at hard
        exact ⟨I,inst,f,r,by omega,pack⟩
      obtain ⟨I,inst,f,r,hard,pack⟩ := packed large (valid h) (.half space)
      simp only [Test.hard] at hard
      exact ⟨I,inst,f,r,by omega,pack⟩
    obtain ⟨I,inst,f,r,hard,pack⟩ := witness
    obtain ⟨put,coord,legal,outside⟩ := cover r pack y
    have pull := deg.subst put coord
    rw [mul_one] at pull
    by_contra bad
    have cost : sdeg (ordinary I) f ≤ d := by
      refine sdeg_le pull fun x b hx => lt_of_not_ge fun err => ?_
      exact bad ⟨put x,⟨b,legal x b hx,err⟩,outside x⟩
    exact hard.not_ge cost
  · intro small ε he
    obtain ⟨I,inst,f,r,hard,pack⟩ := packed large (valid h) (.approx ε he)
    obtain ⟨put,coord,legal,outside⟩ := cover r pack y
    have pull := deg.subst put coord
    rw [mul_one] at pull
    by_contra bad
    have cost : udeg (ordinary I) f ε ≤ d := by
      refine udeg_le ⟨pull,fun x b hx => le_of_not_gt fun err => ?_⟩
      exact bad ⟨put x,⟨b,legal x b hx,err⟩,outside x⟩
    rw [width] at small
    exact small.not_ge (le_trans hard (Nat.mul_le_mul_left 2 cost))

theorem Access.slot_failures (a : Access N (plan N) P) (large : 32 ≤ depth N)
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) :
    (11*d < 2*P.width ∨ (Plenty N ∧ 2*d < P.width) → 2^(N-slotReserve N) ≤ #{x | fails P p x}) ∧
    (2*d < P.width → ∀ ε, regime N ε → 2^(N-slotReserve N) ≤ #{x | misses P ε p x}) := by
  obtain ⟨S,size,cover⟩ := a.slot_restriction large
  have many := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left size N)
  exact ⟨fun small => many.trans (cube_failures S (fails P p) (fun y => (cover y d p deg).1 small)),
    fun small ε he => many.trans (cube_failures S (misses P ε p) (fun y => (cover y d p deg).2 small ε he))⟩

theorem Access.slot_erasure (a : Access N (plan N) P) (large : 32 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2^(N-slotReserve N))
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) :
    ((∀ x ∉ E, ∀ b, P.family.promise x = some b → 0 < sgn b * p x) →
      2*P.width ≤ 11*d ∧ (Plenty N → P.width ≤ 2*d)) ∧
    (∀ ε, regime N ε → (∀ x ∉ E, ∀ b, P.family.promise x = some b → |p x - sgn b| ≤ ε) →
      P.width ≤ 2*d) := by
  obtain ⟨sign,approx⟩ := a.slot_failures large deg
  constructor
  · intro ok
    suffices bound : ¬ (11*d < 2*P.width ∨ (Plenty N ∧ 2*d < P.width)) by
      exact ⟨le_of_not_gt fun h => bound (.inl h),fun space => le_of_not_gt fun h =>
        bound (.inr ⟨space,h⟩)⟩
    intro small
    apply (few.trans_le (sign small)).not_ge
    apply card_le_card
    intro x hx
    obtain ⟨b,legal,bad⟩ := (mem_filter.mp hx).2
    by_contra out
    exact bad.not_gt (ok x out b legal)
  · intro ε he ok
    by_contra! small
    apply (few.trans_le (approx small ε he)).not_ge
    apply card_le_card
    intro x hx
    obtain ⟨b,legal,bad⟩ := (mem_filter.mp hx).2
    by_contra out
    exact bad.not_ge (ok x out b legal)

/-- The linear bounded-degree witness itself has strict sign degree proportional
    to width. The half-width estimate now includes every fixed error below one. -/
theorem linear_slot_degree (large : 32 ≤ depth N) :
    ∃ P : Printed N, Nonempty (Access N (plan N) P) ∧ P.width = groups N ^ (plan N).length ∧
      N < 2^68 * bdeg P.family.promise ∧
      (2*P.width ≤ 11*sdeg (ordinary _) P.family.promise ∧
        (Plenty N → P.width ≤ 2*sdeg (ordinary _) P.family.promise)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 → sdeg (ordinary _) P.family.promise ≤
        udeg (ordinary _) P.family.promise ε ∧ udeg (ordinary _) P.family.promise ε ≤ P.width) ∧
      ∀ ε, 0 ≤ ε → ε * (1 + 1/(groups N : ℝ)^2) < 1 →
        P.width ≤ 2*udeg (ordinary _) P.family.promise ε := by
  obtain ⟨P,⟨a⟩,width,hard,bounds⟩ := linear_promise_degrees (N:=N) (by omega)
  refine ⟨P,⟨a⟩,width,hard,?_,fun ε lo hi => ⟨sign_le _ lo hi,(bounds ε lo hi).2⟩,?_⟩
  · obtain ⟨p,deg,ok⟩ := sign_spec P.family.promise
    exact (a.slot_erasure large ∅ (by simp) deg).1 (fun x _ => ok x)
  · intro ε lo hi
    obtain ⟨p,deg,ok⟩ := udeg_spec (ordinary _) P.family.promise lo
    exact (a.slot_erasure large ∅ (by simp) deg).2 ε ⟨lo,hi⟩ (fun x _ => ok x)

#check Access.slot_restriction
#print axioms Access.slot_restriction
#check Access.slot_failures
#print axioms Access.slot_failures
#check Access.slot_erasure
#print axioms Access.slot_erasure
#check linear_slot_degree
#print axioms linear_slot_degree
end
end PartialComposition.Secret.Linear
