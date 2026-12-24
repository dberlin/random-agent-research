module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Choose

@[expose] public section
namespace MonoidRestrictions
open Function

abbrev State := Fin 4 ⊕ Bool
abbrev Scratch := Fin 4 → State
abbrev Config := Scratch × State

/-- Each register is either untouched or overwritten by a constant.
    The active state transition may depend on the entire old scratch. -/
structure Cascade where
  act : Config → Config
  patch : ∀ i, (∀ x, (act x).1 i = x.1 i) ∨ ∃ y, ∀ x, (act x).1 i = y
  sinks : ∀ s b, (act (s, .inr b)).2 = .inr b

namespace Cascade

theorem faithful : Injective act := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
  cases h
  rfl

noncomputable instance : Fintype Cascade := Fintype.ofInjective act faithful

instance : One Cascade := ⟨⟨id, fun _ => Or.inl fun _ => rfl, fun _ _ => rfl⟩⟩

instance : Mul Cascade where
  mul a b := {
    act := fun x => b.act (a.act x)
    patch := by
      intro i
      rcases b.patch i with same | ⟨y, set⟩
      · simp only [same]; exact a.patch i
      · exact Or.inr ⟨y, fun x => set (a.act x)⟩
    sinks := by
      intro s t
      have eq : a.act (s, .inr t) = ((a.act (s, .inr t)).1, .inr t) :=
        Prod.ext rfl (a.sinks s t)
      rw [eq, b.sinks] }

instance : Monoid Cascade where
  mul_assoc _ _ _ := faithful rfl
  one_mul _ := faithful rfl
  mul_one _ := faithful rfl

@[simp] theorem act_one (x : Config) : (1 : Cascade).act x = x := rfl
@[simp] theorem act_mul (a b : Cascade) (x : Config) : (a*b).act x = b.act (a.act x) := rfl

private theorem repeated (f : State → State) (x : State) {i j : ℕ} (lt : i < j)
    (last : j ≤ 4) (loop : f^[i] x = f^[j] x) : f^[16] x = f^[4] x := by
  have step : f^[j-i] (f^[i] x) = f^[i] x := by
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, ← loop]
  have dvd : j-i ∣ 12 := by
    have cases : j-i = 1 ∨ j-i = 2 ∨ j-i = 3 ∨ j-i = 4 := by omega
    rcases cases with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨k,hk⟩ := dvd
  have periodic : f^[12] (f^[i] x) = f^[i] x := by
    rw [hk, iterate_mul, iterate_fixed step]
  calc
    _ = f^[4-i] (f^[12] (f^[i] x)) := by
      rw [← iterate_add_apply f 12 i, ← iterate_add_apply, show 4-i+(12+i) = 16 by omega]
    _ = _ := by rw [periodic, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]

private theorem orbit (f : State → State) (sink : ∀ b, f (.inr b) = .inr b) (x : State) :
    f^[16] x = f^[4] x := by
  by_cases hit : ∃ i ≤ 4, ∃ b, f^[i] x = .inr b
  · obtain ⟨i, hi, b, hb⟩ := hit
    have stay (n : ℕ) (hn : i ≤ n) : f^[n] x = .inr b := by
      calc
        _ = f^[n-i] (f^[i] x) := by rw [← iterate_add_apply, Nat.sub_add_cancel hn]
        _ = _ := by rw [hb, iterate_fixed (sink b)]
    exact (stay 16 (by omega)).trans (stay 4 hi).symm
  have active (i : Fin 5) : ∃ j : Fin 4, f^[i.val] x = .inl j := by
    cases eq : f^[i.val] x with
    | inl j => exact ⟨j,rfl⟩
    | inr b => exact (hit ⟨i.val, by omega, b, eq⟩).elim
  choose v hv using active
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp)
  have loop := (hv i).trans ((congrArg Sum.inl eq).trans (hv j).symm)
  rcases lt_or_gt_of_ne ne with h | h
  · exact repeated f x h (by omega) loop
  · exact repeated f x h (by omega) loop.symm

private theorem settled (a : Cascade) (x : Config) (n : ℕ) :
    let s := (a.act x).1
    let f := fun y => (a.act (s,y)).2
    (a^(n+1)).act x = (s, f^[n] (a.act x).2) := by
  dsimp only
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    rw [pow_succ a (n+1), act_mul, ih, iterate_succ_apply']
    refine Prod.ext ?_ rfl
    funext i
    rcases a.patch i with same | ⟨y,set⟩
    · exact same _
    · exact (set _).trans (set x).symm

/-- One step fixes scratch. Four more suffice to reach a cycle of
    length 1, 2, 3 or 4, also when the two absorbing answers are external. -/
theorem power_law (a : Cascade) : a^17 = a^5 := by
  apply faithful
  funext x
  change (a^(16+1)).act x = (a^(4+1)).act x
  rw [settled a x 16, settled a x 4]
  exact congrArg (Prod.mk _) (orbit (fun y => (a.act ((a.act x).1, y)).2) (a.sinks _) _)

/-- The group need only be a quotient of a multiplicatively closed subset;
    its local identity need not be the identity of the cascade. -/
theorem section_exponent {G : Type} [Group G] (S : Set Cascade)
    (closed : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) (π : Cascade → G)
    (hom : ∀ x ∈ S, ∀ y ∈ S, π (x*y) = π x * π y) (a : Cascade) (ha : a ∈ S) :
    π a ^ 12 = 1 := by
  have lift (n : ℕ) : a^(n+1) ∈ S ∧ π (a^(n+1)) = π a ^ (n+1) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ a (n+1), pow_succ (π a) (n+1), hom _ ih.1 _ ha, ih.2]
      exact ⟨closed _ ih.1 _ ha, rfl⟩
  have eq : π a ^ 17 = π a ^ 5 := (lift 16).2.symm.trans
    ((congrArg π (power_law a)).trans (lift 4).2)
  apply mul_left_cancel (a := π a ^ 5)
  rw [← pow_add, mul_one]
  exact eq

end Cascade
end MonoidRestrictions
