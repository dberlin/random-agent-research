module

public import ParallelClauses
public import PathHistory

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead.Parallel
open Finset
open scoped Classical
variable {K n h : ℕ}

/-- One outer OR, over histories. Each alternative is an AND of its own
    clauses. Repeated subformulas in different alternatives are charged
    separately, even when they have identical truth tables. -/
abbrev Formula (n h : ℕ) := History h → Block n

def computes (F : Formula n h) (x : Fin n → Bool) := ∃ a, passes (F a) x

def unique (F : Formula n h) := ∀ x a b, passes (F a) x → passes (F b) x → a = b

def count (F : Formula n h) : ℕ := ∑ a, (F a).card

def size (F : Formula n h) : ℕ := 1 + ∑ a, (1 + ∑ C ∈ F a, (1 + C.card))

lemma occurrences (F : Formula n h) (short : ∀ a, ∀ C ∈ F a, C.card ≤ K) :
    size F ≤ 1 + 2^h + count F * (1+K) := by
  unfold size count
  rw [sum_add_distrib,sum_const,card_univ,history_card,nsmul_eq_mul,mul_one,← Nat.add_assoc,sum_mul]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro a _
  calc
    _ ≤ ∑ _C ∈ F a, (1+K) := sum_le_sum fun C hc => Nat.add_le_add_left (short a C hc) _
    _ = _ := by simp

theorem expand {P : Tape → Prop} (tr : Traces K h P) (n : ℕ) :
    ∃ F : Formula n h, count F ≤ 2^h * (h+1) * 2^K ∧
      (∀ a, ∀ C ∈ F a, C.card ≤ K) ∧ unique F ∧ ∀ x, computes F x ↔ P (extend x) := by
  obtain ⟨f,localize,eq,only⟩ := tr
  choose B small short checkAt using fun a j => clauses (localize a j) n
  let F : Formula n h := fun a => univ.biUnion (B a)
  have spec (x : Fin n → Bool) (a) : passes (F a) x ↔ ∀ j, f a j (extend x) := by
    constructor
    · exact fun ok j => (checkAt a j x).mp (fun C hc => ok C (mem_biUnion.mpr ⟨j,mem_univ _,hc⟩))
    intro ha C hc
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
    exact (checkAt a j x).mpr (ha j) C hj
  refine ⟨F,?_,?_,fun x a b u v => only _ _ _ ((spec x a).mp u) ((spec x b).mp v),?_⟩
  · calc
      _ ≤ ∑ _a : History h, ∑ _j : Fin (h+1), 2^K := by
        apply sum_le_sum
        intro a _
        exact card_biUnion_le.trans (sum_le_sum fun j _ => small a j)
      _ = _ := by simp [Nat.mul_assoc]
  · intro a C hc
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
    exact short a j C hj
  · intro x
    rw [computes,eq]
    exact exists_congr (spec x)

end PartialComposition.Secret.Linear.LocalRead.Parallel
