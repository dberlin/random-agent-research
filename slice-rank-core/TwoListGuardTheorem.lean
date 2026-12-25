module

public import TwoListGuardPrimary
public import TwoListGuardScale
public import TwoListGuardFeasible

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I J D : Type} {X : I → Type} {a b c o : I} [Fintype I]

/-- Field-independent data copied from a single earlier unmarked construction.
Only the generator coefficients and annihilator are chosen after the field. -/
structure Copy (D : Sector X J a c) (star : X c) where
  Y : I → Type
  populated : ∀ i, Nonempty (Y i)
  P : Type
  p : P → ∀ i, Y i
  e : ∀ i, Y i ↪ X i
  embed : ∀ y : ∀ i, Y i, D.good star (fun i => e i (y i))
  label : X D.target → P
  inj : ∀ j z w, D.live j z → D.live j w → label z = label w → z = w
  copy : ∀ z, ∀ i ∈ D.past, D.pt z i = e i (p (label z) i)
  primary : ∀ (F : Type) [Field F], Primary D.past F D.cuts p

theorem Copy.sep {D : Sector X J a c} {star : X c} (C : Copy D star) (F : Type) [Field F] :
    D.Separates F star := by
  let : ∀ i, Nonempty (C.Y i) := C.populated
  exact D.of_primary star C.p C.e C.embed C.label C.inj C.copy (C.primary F)

namespace Layout
variable [∀ i, Fintype (X i)] [Fintype D] (M : Layout X J D a b c o)

/-- A single bound for the two initial widths and the cost of each unmarked
system suffices. We allow one X correction per letter, zero on the sector. -/
def budget (D : Type) [Fintype D] (B : ℕ) := (B+B) + Fintype.card D * (B+(B+1))

omit [Fintype I] in
theorem cost_le {B t : ℕ} (pos : 1 ≤ t) (x : Fintype.card (X a) ≤ B*t)
    (y : Fintype.card (X b) ≤ B*t) (n : ∀ d, (M.sector d).n ≤ B*t) :
    Fintype.card M.Slot ≤ budget D B * t := by
  rw [M.length,budget,add_mul,mul_assoc,add_mul]
  apply Nat.add_le_add (Nat.add_le_add ((Nat.sub_le _ _).trans x) ((Nat.sub_le _ _).trans y))
  calc
    _ ≤ ∑ _ : D, (B+(B+1)) * t := by
      refine sum_le_sum fun d _ => ?_
      rw [add_mul,add_mul,one_mul]
      exact Nat.add_le_add (n d) (Nat.add_le_add x pos)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

variable [∀ i, Nonempty (X i)] [Fintype J] [Nonempty J]

/-- Theorem 22 after the intrinsic primary-point construction and the finite
choices of disjoint sectors and labels. Both actual pattern lists and the
marked supports precede the field quantifier. `n` is the number of inputs. -/
theorem from_copies {B q n : ℕ} (order : Fintype.card I = n+1)
    (pos : 0 < budget D B) (large : budget D B < q)
    (copies : ∀ d, Copy (M.sector d) M.star)
    (groups : X o ≃ J × Fin (points (scale q (budget D B)) n))
    (x : Fintype.card (X a) ≤ B * scale q (budget D B)^2)
    (y : Fintype.card (X b) ≤ B * scale q (budget D B)^2)
    (cost : ∀ d, (M.sector d).n ≤ B * scale q (budget D B)^2) :
    let K := budget D B
    let L := Fintype.card M.Slot
    let first := patterns (pair X M.ab)
    let second := patterns M.second
    Fintype.card (PairSlot X a b) < q ∧ L < q ∧
    (∀ i, (first i).parts.card = 2) ∧ (∀ i, (second i).parts.card = 2) ∧
    ∀ (F : Type) [Field F],
      (∀ j z, M.data F j z = 0 ∨ M.data F j z = 1) ∧
      (∀ j z, attach (M.data F) L j z = 0 ∨ attach (M.data F) L j z = 1) ∧
      (∀ S, (∀ j, Extends S (M.data F j) first) → (∀ j, Extends S (M.data F j) second) →
        (∀ i, S i = univ) ∧ Fintype.card J ^ 2 * q ^ twicePower (Fintype.card I - 1) ≤
          (4*K) ^ twicePower (Fintype.card I - 1) * (S o).card^2) ∧
      ((∀ i, i ≠ a → i ≠ b → L+1 ≤ Fintype.card (X i)) →
        ∀ S, (∀ j, Extends S (attach (M.data F) L j) second) →
        (∀ i, S i = univ) ∧ Fintype.card (Option J)^2 * q ^ twicePower (Fintype.card I - 1) ≤
          (4*K) ^ twicePower (Fintype.card I - 1) * (2 * (S o).card)^2) := by
  intro K L first second
  let : Nonempty I := ⟨a⟩
  have big : 1 ≤ scale q (budget D B)^2 := by
    have h := (scale_bounds pos large).2
    by_contra! bad
    rw [show scale q (budget D B)^2 = 0 by omega,mul_zero] at h
    omega
  have len := M.cost_le big x y cost
  have short := M.short pos large len
  refine ⟨short.1,short.2,fun _ => Cut.two _,fun _ => Cut.two _,fun F _ => ?_⟩
  have sep := fun d => (copies d).sep F
  rw [order,Nat.add_sub_cancel]
  refine ⟨M.binary,attach_binary _ _ M.binary,fun S h₁ h₂ => ?_,fun wide S h => ?_⟩
  · exact (M.scaled_two pos large groups len sep S h₁ h₂).2
  · exact (M.scaled_one pos large groups len sep wide S h).2

#check Copy.sep
#print axioms Copy.sep
#check cost_le
#print axioms cost_le
#check from_copies
#print axioms from_copies
end Layout
end SliceCore.Block.Joint.TwoList
