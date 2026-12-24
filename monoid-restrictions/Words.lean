module

public import Parents
public import Geometry
public import SiteBlocks

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset RankScale Components
open scoped Classical
noncomputable section

variable {I P M : Type} {D R t : ℕ} {S : Finset I} {loc : I → Finset ℕ}
  {owner : ℕ → I} {active : ℕ → Prop} {a : P → ℕ}

/-- Disjoint parent blocks charge distinct physical reads, even if a site
has many reads in one block. -/
private theorem incidence [Fintype P]
    (separate : ∀ p q, ∀ x, a p ≤ x → x < a p + R*D → a q ≤ x → x < a q + R*D → p = q)
    (light : ∀ i, (loc i).card ≤ t) (i : I) :
    (univ.filter fun p => ∃ j, locHit S loc (a p) D R i j).card ≤ t := by
  let U := univ.filter fun p => ∃ j, locHit S loc (a p) D R i j
  have witness (p : U) : ∃ x ∈ loc i, a p ≤ x ∧ x < a p + R*D := by
    obtain ⟨j,_,hj,x,hx,lo,hi⟩ := (mem_filter.mp p.property).2
    exact ⟨x,hx,(Nat.le_add_right _ _).trans lo,
      hi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right D hj) _)⟩
  choose x mem lo hi using witness
  have inj : Function.Injective (fun p : U => (⟨x p,mem p⟩ : ↥(loc i))) := by
    intro p q eq
    have h : x p = x q := congrArg Subtype.val eq
    exact Subtype.ext (separate p q (x p) (lo p) (hi p) (h.symm ▸ lo q) (h.symm ▸ hi q))
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_coe] at size
  exact size.trans (light i)

variable [DecidableEq I] [Monoid M] [Fintype M] [DecidableEq M]
  [DecidablePred active] (u : ℕ → Bool → M)

/-- The whole parent consists of the original unary factors in order.
Only the queried owners are changed, at every one of their occurrences. -/
theorem words [Fintype P] {n e : ℕ} (law : ∀ x : M, x^(n+e) = x^n) (hd : 0 < D)
    (positions : ∀ i x, x ∈ loc i ↔ active x ∧ owner x = i)
    (separate : ∀ p q, ∀ x, a p ≤ x → x < a p + R*D → a q ≤ x → x < a q + R*D → p = q)
    (light : ∀ i, (loc i).card ≤ t)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (padded (loc i) D (R*D)) (padded (loc j) D (R*D)))
    (inside : ∀ p i j, locHit S loc (a p) D R i j → 0 < j ∧ j+1 < R)
    (tests : ∀ p, Tests R (locHit S loc (a p) D R) (childValue owner active u (a p) D)) :
    ∃ (T : Finset I) (Q : Finset (ℕ × Finset I)), T ⊆ S ∧
      S.card ≤ Fintype.card P * Fintype.card M + Fintype.card M ^ t * T.card ∧
      Q.card ≤ Fintype.card P * Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ T) ∧
      ∀ B ⊆ T, ∀ C ⊆ T, (∀ q ∈ Q, reading q B = reading q C) → ∀ p,
        piece (siteFactor owner active u) B (a p) (a p + R*D) =
        piece (siteFactor owner active u) C (a p) (a p + R*D) := by
  let hit := fun p => locHit S loc (a p) D R
  let w := fun p B => childValue owner active u (a p) D (B ∩ S)
  have locality (p) : Local R (hit p) (w p) := by
    have eq : hit p = childHit owner active (a p) D R S := by
      funext i j
      apply propext
      simp only [hit,locHit,positions,childHit,and_assoc,and_left_comm,and_comm]
    rw [eq]
    exact local_childValue owner active u (a p) D R S
  have checked (p) : Tests R (hit p) (w p) := by
    intro i j hij q adj B hb
    have keep : B ∩ S = B := inter_eq_left.mpr (by
      rcases hb with rfl|rfl
      · exact empty_subset _
      · exact singleton_subset_iff.mpr hij.1)
    have pass := tests p i j hij q adj B hb
    simpa only [piece,w,keep] using pass
  obtain ⟨T,Q,sub,num,cost,ord,dec⟩ := measured law hit w
    (fun p => locHit_layout hd sep (inside p)) locality checked
    (incidence separate light) S
  refine ⟨T,Q,sub,num,cost,ord,?_⟩
  intro B hb C hc eq p
  rw [← piece_childValue owner active u (a p) D R B, ← piece_childValue owner active u (a p) D R C]
  simpa only [piece,w,inter_eq_left.mpr (hb.trans sub),inter_eq_left.mpr (hc.trans sub)] using
    dec B hb C hc eq p

#print axioms words
end
end MonoidRestrictions.Physical
