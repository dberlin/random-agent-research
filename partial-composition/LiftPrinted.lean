module

public import LiftConjunctions
public import LiftBinary
public import Certificates

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Secret Finset
open scoped Classical

lemma printed_upper {N : ℕ} (P : Printed N) :
    Upper P.family.promise (P.terms.card * 4^P.width) := by
  have h : UniqueTerms P.family.promise (fun t : ↥P.terms => P.family.key t.val)
      (fun _ _ => true) (fun t => P.family.color t.val) := by
    intro z b e
    obtain ⟨t,ht,r,c,u⟩ := (P.unique_iff z b).mp e
    exact ⟨⟨t,ht⟩,r,c,fun s hs => Subtype.ext (u _ s.property hs)⟩
  simpa only [Fintype.card_coe,Printed.width] using conjunctions h

def Lower {I : Type} [Fintype I] (f : Promise (Cube I)) :=
  ∀ R : Matrix (Alice I (Fin 2)) (Bob I (Fin 2)) ℝ, Valid f (1/3) R →
    5/27 * (2:ℝ)^((bdeg f:ℝ)/26) ≤ gamma₂ R ∧
    (5/27:ℝ)^2 * (2:ℝ)^((bdeg f:ℝ)/13) ≤ (R.rank:ℝ)

lemma lower_of_pos {I : Type} [Fintype I] {f : Promise (Cube I)} (h : 0 < bdeg f) : Lower f := by
  have hit : ∃ z b, f z = some b := by
    by_contra! e
    apply h.not_ge
    exact minimum (p:=fun _ => 0) ⟨Deg.const 0,fun _ => by norm_num,fun z b hb => (e z b hb).elim⟩
  exact fun _ v => binary_lower hit v

/-- Constant-width explicit version of the communication separation:
    the unambiguous rectangle count and the unrestricted completion rank
    are polynomial, independently of the unit-bounded lower bounds. -/
theorem printed_separation (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    ∃ h w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ N (a : Printed.threshold h ≤ N),
      let P := Printed.emit h N a
      Upper P.family.promise (N^c * 4^w) ∧ Lower P.family.promise ∧
        A*(N:ℝ)^(1-ε) ≤ (bdeg P.family.promise:ℝ) := by
  obtain ⟨h,w,c,A,pos,proof⟩ := Printed.certificates ε lo hi
  refine ⟨h,w,c,A,pos,fun N a => ?_⟩
  obtain ⟨width,terms,size,_,rate,_⟩ := proof N a
  have u := printed_upper (Printed.emit h N a)
  rw [width] at u
  have p := Printed.scale_pos a
  have d := (Printed.emit_bounds a).2.2
  exact ⟨u.mono (Nat.mul_le_mul_right _ (terms.trans size)),
    lower_of_pos (lt_of_lt_of_le (pow_pos p _) d),rate⟩

end PartialComposition.Pattern
