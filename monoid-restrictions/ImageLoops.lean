module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
namespace MonoidRestrictions.ImageLoops
open Equiv
noncomputable section

variable {M : Type} [Monoid M] {O A B C : Finset M}

def Acts (e : A ≃ B) (m : M) : Prop := ∀ x : A, (e x).val = x.val * m

def Realized (e : A ≃ B) : Prop := ∃ m, Acts e m

theorem Realized.trans {e : A ≃ B} {f : B ≃ C} (he : Realized e) (hf : Realized f) :
    Realized (e.trans f) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hf
  exact ⟨a*b, fun x => by rw [Equiv.trans_apply, hb, ha, mul_assoc]⟩

private theorem acts_pow {e : Perm A} {m : M} (h : Acts e m) (n : ℕ) : Acts (e^n) (m^n) := by
  intro x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' e, Perm.mul_apply, h, ih, mul_assoc, pow_succ]

private theorem inverse {e : Perm A} (h : Realized e) : Realized e⁻¹ := by
  obtain ⟨m,hm⟩ := h
  have eq : e^(orderOf e - 1) = e⁻¹ := by
    apply mul_right_cancel (b := e)
    rw [pow_sub_one_mul (orderOf_pos e).ne', pow_orderOf_eq_one, inv_mul_cancel]
  rw [← eq]
  exact ⟨_, acts_pow hm _⟩

/-- A return map is sufficient: its mismatch with the desired inverse is
    a permutation of the source, whose inverse is a positive word or identity. -/
theorem return_inverse {e : A ≃ B} {r : B ≃ A} (he : Realized e) (hr : Realized r) :
    Realized e.symm := by
  have back : Realized (e.trans r : Perm A)⁻¹ := inverse (he.trans hr)
  have eq : r.trans (e.trans r : Perm A)⁻¹ = e.symm := by
    ext x
    simp [Perm.inv_def]
  rw [← eq]
  exact hr.trans back

def loops (O : Finset M) : Subgroup (Perm O) where
  carrier := {e | Realized e}
  one_mem' := ⟨1, fun x => (mul_one x.val).symm⟩
  mul_mem' := by
    intro e f he hf
    exact Realized.trans (e := f) (f := e) hf he
  inv_mem' := by
    intro e he
    exact inverse he

open scoped Classical in
instance loopFintype (O : Finset M) : Fintype (loops O) := Fintype.ofFinite _

theorem card_bound [Fintype M] (O : Finset M) : Fintype.card (loops O) ≤ Fintype.card M := by
  have existsRep (e : loops O) : ∃ m, Acts e.val m := e.property
  choose rep h using existsRep
  apply Fintype.card_le_of_injective rep
  intro x y eq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact Subtype.ext (by rw [h x i, h y i, eq])

/-- No group embedded in M is assumed: the eventual power identity
    already descends to every realized permutation of every image. -/
theorem exponent {n q : ℕ} (law : ∀ m : M, m^(n+q) = m^n) (e : loops O) : e^q = 1 := by
  obtain ⟨m,hm⟩ := (show Realized e.val from e.property)
  have eq : e.val^(n+q) = e.val^n := by
    apply Equiv.ext
    intro x
    exact Subtype.ext (by rw [acts_pow hm (n+q) x, acts_pow hm n x, law])
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  apply mul_left_cancel (a := e.val^n)
  rw [← pow_add, mul_one, eq]

structure Frame (O A : Finset M) where
  out : O ≃ A
  forward : Realized out
  back : Realized out.symm

/-- Store the inverse permutation so list multiplication follows the
    physical left-to-right order, not the usual order of composition. -/
def label (u : Frame O A) (v : Frame O B) (e : A ≃ B) {m : M} (h : Acts e m) : loops O :=
  ⟨((u.out.trans e).trans v.out.symm : Perm O)⁻¹,
    (loops O).inv_mem ((u.forward.trans (show Realized e from ⟨m,h⟩)).trans v.back)⟩

/-- Only bijective edges equipped with frames on the same reference image
    participate. Intercomponent multipliers are not inverted. -/
inductive Path (O : Finset M) : {A B : Finset M} → Frame O A → Frame O B → M → List (loops O) → Prop
  | nil {A : Finset M} (u : Frame O A) : Path O u u 1 []
  | cons {A B C : Finset M} {u : Frame O A} {v : Frame O B} {w : Frame O C}
      {m n : M} {l : List (loops O)} (e : A ≃ B) (h : Acts e m) (tail : Path O v w n l) :
      Path O u w (m*n) (label u v e h :: l)

theorem Path.decode {u : Frame O A} {v : Frame O B} {m : M} {l : List (loops O)}
    (path : Path O u v m l) (x : O) : (v.out (l.prod.val.symm x)).val = (u.out x).val * m := by
  induction path generalizing x with
  | nil u => exact (mul_one (u.out x).val).symm
  | @cons A B C u v w a b l e h tail ih =>
    rw [List.prod_cons]
    change (w.out (l.prod.val.symm (v.out.symm (e (u.out x))))).val = _
    rw [ih, v.out.apply_symm_apply, h, mul_assoc]

end
end MonoidRestrictions.ImageLoops
