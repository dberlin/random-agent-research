module

public import LevelMatchIsolate
public import LevelMatchMarks

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r L v n : ℕ}

/-- Each index records the tuple of offsets and the matching on its groups. -/
def requirements (L : ℕ) (P : Pack r n) :=
  (univ : Box r).finsuppAntidiag (L-1) ×ˢ P

theorem requirement_count (L : ℕ) (P : Pack r n) :
    #(requirements L P) = (r+(L-1)-1).choose (L-1) * #P := by
  rw [requirements,card_product,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin]

/-- The explicit finite list tests precisely the positive-group constraints. -/
theorem requirement_iff (hL : 0 < L) (P : Pack r n) (S : Selection r v n) :
    (∀ z ∈ requirements L P, #(misses z.2 (fun i => S.pos (i,z.1 i))) ≤ 1) ↔
    (∀ a : Fin r → ℕ, (∑ i, a i)+1=L → Meets P (fun i => S.pos (i,a i))) := by
  constructor
  · intro h a ha p hp
    let b := Finsupp.onFinset univ a (fun i _ => mem_univ i)
    have hb : b ∈ (univ : Box r).finsuppAntidiag (L-1) :=
      mem_finsuppAntidiag.mpr ⟨by change (∑ i, a i) = L-1; omega,subset_univ _⟩
    exact h (b,p) (mem_product.mpr ⟨hb,hp⟩)
  · intro h z hz
    obtain ⟨ha,hp⟩ := mem_product.mp hz
    have e := (mem_finsuppAntidiag.mp ha).1
    exact h z.1 (by rw [e]; omega) z.2 hp

/-- The finite combinatorial assertion of Theorem 26. The very same pack
works for every positive zero-group size v and all selections, including
all isolating selections. K and N depend on r,L alone. -/
theorem finite_level_theorem (hr : 2 ≤ r) (hL : 0 < L) :
    ∃ K N : ℕ, ∀ n ≥ N, ∃ P : Pack r n,
      #P ≤ K ∧ #(requirements L P) ≤ (r+(L-1)-1).choose (L-1)*K ∧
      ∀ v : ℕ, 0 < v →
        #(marks r v n L) = (∑ j ∈ Icc 1 (min r L),
          r.choose j * (L-1).choose (j-1) * n^j * v^(r-j)) ∧
        (∀ S : Selection r v n, S.Feasible L P → S.cost L ≤ budget r v n L →
          ∃ x ∈ marks r v n L, S.uncovered x) ∧
        (∀ x ∈ marks r v n L, ∃ S : Selection r v n, S.Feasible L P ∧
          S.cost L = budget r v n L ∧ ∀ y ∈ marks r v n L, S.uncovered y ↔ y = x) := by
  obtain ⟨K,N,h⟩ := bounded r L
  refine ⟨K,N,fun n hn => ?_⟩
  obtain ⟨t,P,hk,hp⟩ := h n hn
  refine ⟨P,hk,by rw [requirement_count]; exact Nat.mul_le_mul_left _ hk,
    fun v hv => ⟨mark_count ..,?_,?_⟩⟩
  · intro S hf hc
    obtain ⟨x,hx⟩ := S.lower hr hv hL hp hf hc
    exact ⟨x.val,(mem_marks hL _).mpr x.property,hx⟩
  · intro x hx
    let z : Mark r v n L := ⟨x,(mem_marks hL _).mp hx⟩
    obtain ⟨hc,hf,he⟩ := isolation hv P z
    refine ⟨isolate x,hf,hc,fun y hy => ?_⟩
    exact (he ⟨y,(mem_marks hL _).mp hy⟩).trans Subtype.ext_iff

#check requirement_iff
#print axioms requirement_iff
#check finite_level_theorem
#print axioms finite_level_theorem
end SliceCore.LevelMatch
