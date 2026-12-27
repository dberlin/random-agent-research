module

public import RankSpecialize
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical

variable {I X R F : Type*} [CommRing R] [Field F]

/-- The derivative selected at a role is indexed by the label substituted
there. We only need the additive and Leibniz laws, not characteristic zero. -/
structure Directions (I X R : Type*) [CommRing R] where
  D : I → X → R → R
  add : ∀ i a u v, D i a (u+v) = D i a u + D i a v
  mul : ∀ i a u v, D i a (u*v) = D i a u * v + u * D i a v

namespace Directions

variable (d : Directions I X R)

def mixed : List I → (I → X) → R → R
  | [], _, p => p
  | i :: s, x, p => mixed s x (d.D i (x i) p)

theorem mixed_add (s : List I) (x : I → X) (a b : R) :
    d.mixed s x (a+b) = d.mixed s x a + d.mixed s x b := by
  induction s generalizing a b with
  | nil => rfl
  | cons i s ih => simp only [mixed,d.add,ih]

theorem mixed_zero (s : List I) (x : I → X) : d.mixed s x 0 = 0 := by
  have h := d.mixed_add s x 0 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem mixed_sum {J : Type*} (s : List I) (x : I → X) (t : Finset J) (p : J → R) :
    d.mixed s x (∑ j ∈ t, p j) = ∑ j ∈ t, d.mixed s x (p j) := by
  induction t using Finset.induction_on with
  | empty => simp [mixed_zero]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mixed_add, ih]

private theorem attached {S : Set I} {A : (I → X) → R} (ha : On S A) (i : I) :
    On (insert i S) (fun x => d.D i (x i) (A x)) := by
  intro x y e
  exact congrArg₂ (d.D i) (e i (Set.mem_insert _ _))
    (ha x y (fun j hj => e j (Set.mem_insert_of_mem _ hj)))

/-- Each derivative can be assigned to either factor; all cuts stay proper
because both factors already have an untouched slot. -/
theorem split (ev : R →+* F) (s : List I) (hs : s.Nodup)
    {L H : Set I} (hl : L.Nonempty) (hh : H.Nonempty) (dis : Disjoint L H)
    (fresh : ∀ i ∈ s, i ∉ L ∧ i ∉ H) {A B : (I → X) → R} (ha : On L A) (hb : On H B) :
    Cost (fun x => ev (d.mixed s x (A x * B x))) (2^s.length) := by
  induction s generalizing L H A B with
  | nil =>
    obtain ⟨j,hj⟩ := hh
    have sub : H ⊆ Lᶜ := fun _ h m => Set.disjoint_left.mp dis m h
    simp only [mixed,map_mul,List.length_nil,pow_zero]
    refine Cost.term (S := L) (f := fun x => ev (A x)) (g := fun x => ev (B x))
      hl ⟨j,sub hj⟩ ?_ ?_
    · exact fun x y e => congrArg ev (ha x y e)
    · exact fun x y e => congrArg ev (hb x y fun i hi => e i (sub hi))
  | cons i s ih =>
    obtain ⟨hne,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨hil,hih⟩ := fresh i (by simp)
    have dl : Disjoint (insert i L) H := by
      apply Set.disjoint_left.mpr
      rintro j (rfl|h) h'
      · exact hih h'
      · exact Set.disjoint_left.mp dis h h'
    have dh : Disjoint L (insert i H) := by
      apply Set.disjoint_left.mpr
      rintro j h (rfl|h')
      · exact hil h
      · exact Set.disjoint_left.mp dis h h'
    have f (j : I) (hj : j ∈ s) : j ≠ i ∧ j ∉ L ∧ j ∉ H :=
      ⟨fun e => hne (e ▸ hj),fresh j (List.mem_cons_of_mem _ hj)⟩
    have l := ih hs (Set.insert_nonempty i L) hh dl
      (fun j hj => ⟨fun e => e.elim (f j hj).1 (f j hj).2.1,(f j hj).2.2⟩)
      (d.attached ha i) hb
    have h := ih hs hl (Set.insert_nonempty i H) dh
      (fun j hj => ⟨(f j hj).2.1,fun e => e.elim (f j hj).1 (f j hj).2.2⟩)
      ha (d.attached hb i)
    simp only [mixed,d.mul,mixed_add,map_add,List.length_cons,pow_succ,mul_two]
    exact l.add h

/-- A scalar correction is allowed to have no slot at first. The one term in
which no derivative hits it is zero, so its price is `2^k - 1`. -/
theorem correction (ev : R →+* F) (s : List I) (hs : s.Nodup) {H : Set I}
    (hh : H.Nonempty) (fresh : ∀ i ∈ s, i ∉ H) {B : (I → X) → R} (hb : On H B)
    (p : R) (hp : ev p = 0) :
    Cost (fun x => ev (d.mixed s x (p * B x))) (2^s.length-1) := by
  induction s generalizing H B with
  | nil =>
    simp only [mixed,map_mul,hp,zero_mul,List.length_nil,pow_zero,Nat.sub_self]
    exact Cost.zero
  | cons i s ih =>
    obtain ⟨hne,hs⟩ := List.nodup_cons.mp hs
    have hi := fresh i (by simp)
    have f (j : I) (hj : j ∈ s) : j ≠ i ∧ j ∉ H :=
      ⟨fun e => hne (e ▸ hj),fresh j (List.mem_cons_of_mem _ hj)⟩
    have l := d.split ev s hs (Set.singleton_nonempty i) hh (Set.disjoint_singleton_left.mpr hi)
      (fun j hj => f j hj) (A := fun x => d.D i (x i) p)
      (fun x y e => congrArg (fun a => d.D i a p) (e i rfl)) hb
    have h := ih hs (Set.insert_nonempty i H)
      (fun j hj e => e.elim (f j hj).1 (f j hj).2) (d.attached hb i)
    simp only [mixed,d.mul,mixed_add,map_add,List.length_cons,pow_succ]
    have : 0 < 2^s.length := Nat.pow_pos (by decide)
    exact (l.add h).mono (by omega)

end Directions

def polynomialDirections (I X F : Type*) [Field F] : Directions I X (MvPolynomial (I × X) F) where
  D i a p := MvPolynomial.pderiv (i,a) p
  add _ _ _ _ := map_add _ _ _
  mul _ _ _ _ := MvPolynomial.pderiv_mul

end PartitionRank
end
