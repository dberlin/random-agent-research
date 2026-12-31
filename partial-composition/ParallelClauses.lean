module

public import PathTests

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead.Parallel
open Finset
open scoped Classical
variable {K n : ℕ}

abbrev Clause (n : ℕ) := Finset (Fin n × Bool)
abbrev Block (n : ℕ) := Finset (Clause n)

def passes (B : Block n) (x : Fin n → Bool) :=
  ∀ C ∈ B, ∃ p ∈ C, literals x p = true

private def exclusion (T : Finset (Fin n)) (a : ↥T → Bool) : Clause n :=
  T.attach.image (fun j => (j.val,!(a j)))

private lemma excluded (T : Finset (Fin n)) (a : ↥T → Bool) (x : Fin n → Bool) :
    (∃ p ∈ exclusion T a, literals x p = true) ↔ ¬ ∀ j : ↥T, a j = x j.val := by
  constructor
  · rintro ⟨p,hp,t⟩ e
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    simp [literals,e] at t
  intro h
  obtain ⟨j,hj⟩ := not_forall.mp h
  refine ⟨_,mem_image.mpr ⟨j,mem_attach _ _,rfl⟩,?_⟩
  change (x j.val == !(a j)) = true
  cases e : a j <;> cases f : x j.val <;> simp_all

/-- First project a support onto the genuine index bits. Exclude each
    failing pattern once, even if the same pattern has many completions.
    An identically false test on no bits contributes one empty clause. -/
theorem clauses {f : Tape → Prop} (t : SmallTest K f) (n : ℕ) :
    ∃ B : Block n, B.card ≤ 2^K ∧ (∀ C ∈ B, C.card ≤ K) ∧ ∀ x, passes B x ↔ f (extend x) := by
  obtain ⟨S,cap,localize⟩ := t
  let T := (univ : Finset (Fin n)).filter (fun j => j.val ∈ S)
  have size : T.card ≤ K := by
    refine le_trans ?_ cap
    exact card_le_card_of_injOn Fin.val (fun _ h => (mem_filter.mp h).2) Fin.val_injective.injOn
  let bad := (univ : Finset (↥T → Bool)).filter (fun a =>
    ∃ x : Fin n → Bool, ¬ f (extend x) ∧ ∀ j, a j = x j.val)
  refine ⟨bad.image (exclusion T),card_image_le.trans ?_,?_,fun x => ?_⟩
  · refine (card_le_univ bad).trans ?_
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) size
  · intro C hC
    obtain ⟨a,_,rfl⟩ := mem_image.mp hC
    exact card_image_le.trans (card_attach.le.trans size)
  constructor
  · intro ok
    by_contra fail
    let a (j : ↥T) := x j.val
    have b : a ∈ bad := mem_filter.mpr ⟨mem_univ _,x,fail,fun _ => rfl⟩
    exact (excluded T a x).mp (ok _ (mem_image_of_mem _ b)) (fun _ => rfl)
  intro ok C hC
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hC
  obtain ⟨y,fail,ey⟩ := (mem_filter.mp ha).2
  refine (excluded T a x).mpr fun ex => fail ((localize (extend x) (extend y) ?_).mp ok)
  intro i hi
  by_cases h : i < n
  · let j : ↥T := ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [extend,extend,dite_eq_left h,dite_eq_left h]
    exact (ex j).symm.trans (ey j)
  simp [extend,h]

end PartialComposition.Secret.Linear.LocalRead.Parallel
