module

public import LiftPrinted
public import LinearSlot

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Secret
open scoped Classical

/-- A total color OR has the same degree obstruction after output
    recoding. No small rectangle cover is asserted for the total lift. -/
lemma recode {I : Type} [Fintype I] {f : Promise (Cube I)} (g : Cube I → Prop) (b : Bool)
    (e : ∀ z a, f z = some a → (g z ↔ a = b)) :
    bdeg f ≤ bdeg (fun z => some (decide (g z))) := by
  obtain ⟨p,d,u,l⟩ := optimal (ordinary I) (fun z => some (decide (g z)))
  refine minimum (p:=fun z => sgn b*p z) ⟨d.smul _,fun z => ?_,?_⟩
  · rw [abs_mul,abs_sgn,one_mul]
    exact u z
  intro z a h
  have eq : sgn (decide (g z)) = sgn a*sgn b := by
    simp only [e z a h]
    cases a <;> cases b <;> norm_num [sgn]
  rw [← mul_assoc,← eq]
  exact l z _ rfl

/-- Theorem 2″ communication corollary. The upper bound counts all
    rectangle names and the rank of the exact completion. Each `Lower`
    quantifies over every globally bounded margin-1/3 real matrix. -/
theorem linear_separation {N : ℕ} (large : 16 ≤ Linear.depth N) :
    ∃ P : Printed N, P.width ≤ 2^((Linear.depth N+11)*(1+4*(Linear.depth N+1))) ∧
      N < 2^68 * bdeg P.family.promise ∧ Upper P.family.promise (2^(82*P.width)) ∧
      Lower P.family.promise ∧ ∀ b,
        let g : Promise (Cube (Fin N)) := fun z => some (decide (P.family.colorOr b z))
        N < 2^68*bdeg g ∧ Lower g := by
  obtain ⟨P,w,s,d,_,_,_,_,_,ext⟩ := Linear.linear_degree large
  have n : 0 < bdeg P.family.promise := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at d
  have price : P.terms.card * 4^P.width ≤ 2^(82*P.width) := by
    have t : P.terms.card ≤ P.size := Finset.card_le_univ _
    refine (Nat.mul_le_mul_right _ (t.trans s)).trans_eq ?_
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add]
    congr 1
    ring
  refine ⟨P,w,d,(printed_upper P).mono price,lower_of_pos n,fun b => ?_⟩
  have p := recode (f:=P.family.promise) (P.family.colorOr b) b (ext b).2.1
  exact ⟨d.trans_le (Nat.mul_le_mul_left _ p),lower_of_pos (n.trans_le p)⟩

end PartialComposition.Pattern
