module
public import PromiseDegree
public import FixedGuard
public import CubeFailures

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {N d : ℕ} {P : Printed N}

def reserve (N : ℕ) := N / (2 * groups N) + alphabet 4 * groups N ^ (plan N).length

def fails (P : Printed N) (p : Cube (Fin N) → ℝ) (x : Cube (Fin N)) :=
  ∃ b, P.family.promise x = some b ∧ sgn b * p x ≤ 0

/-- A single set of coordinates suffices against every polynomial and every
    setting of the remaining bits. The polynomial may depend on that setting. -/
theorem Access.every_restriction (a : Access N (plan N) P) (large : 16 ≤ depth N) :
    ∃ S : Finset (Fin N), S.card ≤ reserve N ∧ ∀ y : Cube (Fin N),
      ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p → d < Signal.cost (valid large) 0 (plan N) →
      ∃ x, fails P p x ∧ ∀ i, i ∉ S → x i = y i := by
  obtain ⟨S,size,guard⟩ := guard_exists large (valid large)
  refine ⟨S,size,fun y d p deg small => ?_⟩
  obtain ⟨r,bad⟩ := support_failure large (override_degree S y deg) small
  let x := fun i => if i ∈ S then assignment large r i else y i
  have agree (i) (hi : i ∈ S) : x i = supportInput (valid large) r.val i := ite_eq_left hi
  obtain ⟨cover,protect⟩ := guard r.val r.property
  refine ⟨x,⟨output r,?_,bad⟩,fun i hi => ite_eq_right hi⟩
  exact a.planted_legal large r.property (fun i h => (agree i (cover i h)).trans h) (protect x agree)

/-- Each setting outside the reserve supplies a distinct legal failure. -/
theorem Access.many_failures (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) (small : d < Signal.cost (valid large) 0 (plan N)) :
    2 ^ (N - reserve N) ≤ #{x | fails P p x} := by
  obtain ⟨S,size,cover⟩ := a.every_restriction large
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left size N)).trans
    (cube_failures S (fails P p) (fun y => cover y d p deg small))

/-- Deleting fewer than the guaranteed number of failures cannot suffice. -/
theorem Access.erasure (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2 ^ (N - reserve N))
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p)
    (sign : ∀ x ∉ E, ∀ b, P.family.promise x = some b → 0 < sgn b * p x) : Signal.cost (valid large) 0 (plan N) ≤ d := by
  by_contra! small
  apply (few.trans_le (a.many_failures large deg small)).not_ge
  apply card_le_card
  intro x hx
  obtain ⟨b,legal,bad⟩ := (mem_filter.mp hx).2
  by_contra outside
  exact bad.not_gt (sign x outside b legal)

#check Access.every_restriction
#print axioms Access.every_restriction
#check Access.many_failures
#print axioms Access.many_failures
#check Access.erasure
#print axioms Access.erasure
end
end PartialComposition.Secret.Linear
