module

public import RigidForceLift
public import OrderGrowth

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset Rectangular

/-- The upper half of Theorem 23. The bound is on the largest side of a
single box, with the same linear sections for both conclusions. -/
theorem rigid_and_lift_sharp {I J F : Type} [Field F] {X : I → Type}
    [Fintype I] [Fintype J] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (T : J → (∀ i, X i) → F) {n q : ℕ} (order : Fintype.card I = n+1)
    (hn : 3 ≤ n) (hq : 0 < q) :
    ∃ A : Slack.Box F X,
      A.side^2 ≤ (Fintype.card J * n.factorial)^2 * (8 * (n^n)^2 * q)^twicePower n ∧
      RigidPreserves T q A ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
        ∀ p : Fin l → Pattern I, TraceLifts (A.toField g) (fun x => ∑ j, c j * g (T j x)) p := by
  obtain ⟨A,size,rest⟩ := rigid_and_lift T q hq
  rw [order,Nat.add_sub_cancel] at size
  have side : A.side ≤ Fintype.card J * cost q n := Finset.sup_le fun i _ => size i
  exact ⟨A,(Nat.pow_le_pow_left side 2).trans (family_cost_square _ _ _ hq (by omega)),rest⟩

namespace TwoList

/-- The very same field-independent examples force every competing box to be
full, either under the decoder-free extension tests of Theorem 22 or under
just the reverse rigid tests on the two lists (one list with the guard).
The last pair of conclusions specializes the full Theorem 11 directly.
`r` is the doubled exponent; `s` counts data tensors before adding the guard. -/
def RigidForcing (n q s K r : ℕ) : Prop :=
  ∃ (w : Axis n → ℕ) (_ : ∀ i, Nonempty (Fin (w i))) (a b c : Axis n)
    (M : Layout (fun i => Fin (w i)) (Fin s) (Late n) a b c (Fin.last n)),
    let X := fun i => Fin (w i)
    let L := Fintype.card M.Slot
    let first := patterns (pair X M.ab)
    let second := patterns M.second
    Fintype.card (PairSlot X a b) < q ∧ L < q ∧
    (∀ i, (first i).parts.card = 2) ∧ (∀ i, (second i).parts.card = 2) ∧
    ∀ (F : Type) [Field F],
      let T := M.data F
      let G := attach T L
      let two := fun S : ∀ i, Finset (X i) => (∀ i, S i = univ) ∧
        s^2 * q^r ≤ (4*K)^r * (S (Fin.last n)).card^2
      let one := fun S : ∀ i, Finset (Pad X L i) => (∀ i, S i = univ) ∧
        (s+1)^2 * q^r ≤ (4*K)^r * (2 * (S (Fin.last n)).card)^2
      (∀ j z, T j z = 0 ∨ T j z = 1) ∧ (∀ j z, G j z = 0 ∨ G j z = 1) ∧
      (∀ S, (∀ j, Extends S (T j) first) → (∀ j, Extends S (T j) second) → two S) ∧
      (∀ S, (∀ j, Extends S (G j) second) → one S) ∧
      (∀ A, (∀ j, ReverseRigid A (T j) first) → (∀ j, ReverseRigid A (T j) second) →
        two A.letters) ∧
      (∀ A, (∀ j, ReverseRigid A (G j) second) → one A.letters) ∧
      (∀ A, RigidPreserves T q A → two A.letters) ∧
      (∀ A, RigidPreserves G q A → one A.letters)

/-- Transport a forcing instance without changing a single tensor or list. -/
theorem Forcing.rigid {n q s K : ℕ} (h : Forcing n q s K) :
    RigidForcing n q s K (twicePower n) := by
  obtain ⟨w,ne,a,b,c,M,_,_,_,h₁,h₂,b₁,b₂,all⟩ := h
  refine ⟨w,ne,a,b,c,M,h₁,h₂,b₁,b₂,fun F _ => ?_⟩
  obtain ⟨binary,guarded,two,one⟩ := all F
  refine ⟨binary,guarded,two,one,?_,?_,?_,?_⟩
  · exact fun A x y => two A.letters (fun j => (x j).extendsList) (fun j => (y j).extendsList)
  · exact fun A x => one A.letters (fun j => (x j).extendsList)
  · exact fun A h => two A.letters (fun j => (h.reverse j h₁ _).extendsList)
      (fun j => (h.reverse j h₂ _).extendsList)
  · exact fun A h => one A.letters (fun j => (h.reverse j h₂ _).extendsList)

/-- Theorem 23, lower half for both forms of preservation, over every field.
Neither the threshold nor the implicit constant depends on the family size. -/
theorem rigid_lower (n : ℕ) (hn : 3 ≤ n) :
    ∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → RigidForcing n q s K (twicePower n) := by
  obtain ⟨K,q₀,pos,h⟩ := extension_lower n hn
  exact ⟨K,q₀,pos,fun q hq s hs => (h q hq s hs).rigid⟩

/-- In particular the same two-list and guarded lower bounds apply to the
prescribed singleton problem of Theorems 14 and 16. -/
theorem rigid_lower_small_orders (n r : ℕ) (h : (n = 4 ∧ r = 11) ∨ (n = 5 ∧ r = 17)) :
    ∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → RigidForcing n q s K r := by
  rw [← (sharp_small_orders n r h).2.1]
  exact rigid_lower n (by omega)

#check rigid_and_lift_sharp
#print axioms rigid_and_lift_sharp
#check Forcing.rigid
#print axioms Forcing.rigid
#check rigid_lower
#print axioms rigid_lower
#check rigid_lower_small_orders
#print axioms rigid_lower_small_orders
end TwoList
end SliceCore.Block.Joint
