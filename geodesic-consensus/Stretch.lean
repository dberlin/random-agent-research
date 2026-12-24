module

public import Slice

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {owner : J → Option I} {orig : Word I → Word J} {f : Word J → Bool} {d : Bool}
  {C : Set (Word I)} {k K u n : ℕ} {c : ℝ} {s t : Slice owner orig} {mark : Word J}

/-- Data that stay fixed while retiring sites. -/
structure Source (owner : J → Option I) (orig : Word I → Word J) (f : Word J → Bool)
    (C : Set (Word I)) (K u : ℕ) (c : ℝ) : Prop where
  base : Chart owner univ orig
  low : ∀ z ∈ C, W f (orig z) ≤ K
  range : c ∈ Set.Ioc (0:ℝ) 1
  mass : c ≤ density C
  fits : ScaleFits u K c

/-- The last stretch only needs its last successful step to keep half the
threshold. There is no lower bound obtained by multiplying all survival rates. -/
def floorMass (u : ℕ) := (1/2:ℝ)^depth u

lemma floorMass_pos (u : ℕ) : 0 < floorMass u := by unfold floorMass; positivity

lemma floorMass_reset (u : ℕ) : (1/2:ℝ)^(4*depth u) ≤ floorMass u/4 := by
  have dp : 1 ≤ depth u := by
    unfold depth scale; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (1/2:ℝ)^(depth u+2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by rw [pow_add]; unfold floorMass; ring

omit [Fintype I] [DecidableEq J] in
lemma Slice.Pays.mono (h : s.Pays mark n) {n' : ℕ} (e : n ≤ n') : s.Pays mark n' := by
  obtain ⟨P,hp,g⟩ := h; exact ⟨P,hp.trans e,g⟩

lemma Slice.Extends.high (h : s.Extends t) (base : Chart owner univ orig) :
    density (s.high f C k) ≤ density (t.high f C k) := by
  apply fair_mono; intro x
  apply bit_mono; intro hx
  exact Reached.down (h.jump base hx (show SameOff t.fixed x x from fun _ _ => rfl))
    (Nat.le_add_right ..)

namespace Source
variable (src : Source owner orig f C K u c)
include src

lemma supply (mark : Word J) (prob : floorMass u/4 ≤ density (s.live f d)) :
    Service (s.live f d) (fun R => (s.put R mark).live f d) u :=
  s.service src.base src.low src.range src.mass src.fits ((floorMass_reset u).trans prob) mark

lemma refresh (paid : s.Pays mark n) (prob : floorMass u/4 ≤ density (s.live f d)) :
    ∃ t : Slice owner orig, s.Extends t ∧ t.Pays mark (n+signCost u) ∧
      floorMass u < density (t.live f d) := by
  obtain ⟨R,small,a,h⟩ := (src.supply mark prob).reset
  refine ⟨s.put R (orig a),s.extends_put _ _,(paid.put src.base R a).mono (by omega),?_⟩
  rw [s.put_sign src.base]; exact h

lemma stretch {s : Slice owner orig} (paid : s.Pays mark n) (prob : floorMass u/4 ≤ density (s.live f d)) :
    ∃ t : Slice owner orig, s.Extends t ∧ t.Pays mark n ∧
      floorMass u/4 ≤ density (t.live f d) ∧
      ((t.fixedᶜ : Finset I).card < 192*signCost u ∨ density (t.live f d) ≤ floorMass u/2) := by
  by_cases done : (s.fixedᶜ : Finset I).card < 192*signCost u ∨ density (s.live f d) ≤ floorMass u/2
  · exact ⟨s,⟨Subset.refl _,fun _ _ _ => rfl⟩,paid,prob,done⟩
  push Not at done
  obtain ⟨R,meets,half⟩ := (src.supply mark prob).retire _ done.1
  have next : floorMass u/4 ≤ density ((s.put R mark).live f d) := by linarith [done.2]
  obtain ⟨v,ev,pv,hv,fin⟩ := stretch (paid.prescribe R) next
  exact ⟨v,(s.extends_put _ _).trans ev,pv,hv,fin⟩
termination_by (s.fixedᶜ : Finset I).card
decreasing_by
  apply card_lt_card
  obtain ⟨i,hi,hout⟩ := not_disjoint_iff.mp meets
  change (s.fixed ∪ R)ᶜ ⊂ s.fixedᶜ
  refine ⟨fun j h => mem_compl.mpr fun e => mem_compl.mp h (mem_union_left _ e),?_⟩
  exact fun h => mem_compl.mp (h hout) (mem_union_right _ hi)

/-- Either pay the remaining live signing or gain a rank on a substantial set
and restore the live density for the next stage. -/
theorem finish (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (full : 1-floorMass u/16 ≤ density (s.high f C k)) :
    (∃ t : Slice owner orig, t.fixed = univ ∧ t.Pays mark (n+192*signCost u) ∧
      ∃ x, x ∈ t.live f d) ∨
    (∃ t : Slice owner orig, t.Pays mark (n+signCost u) ∧ floorMass u ≤ density (t.live f d) ∧
      floorMass u/4 ≤ density (t.high f C (k+1))) := by
  obtain ⟨v,ev,pv,hv,fin⟩ := src.stretch paid (show floorMass u/4 ≤ density (s.live f d) by
    linarith [floorMass_pos u])
  rcases fin with small | drop
  · left
    have someLive : ∃ x, x ∈ v.live f d := by
      by_contra! dead
      have zero : density (v.live f d) = 0 := by simp [density,dead]
      linarith [floorMass_pos u]
    obtain ⟨a,ha⟩ := someLive
    refine ⟨v.put v.fixedᶜ (orig a),?_,(pv.put src.base _ a).mono (by omega),a,?_⟩
    · change v.fixed ∪ v.fixedᶜ = univ; simp
    · rw [v.put_sign src.base]
      have e : pin v.fixedᶜ a a = a := by funext; simp [pin]
      exact (show pin v.fixedᶜ a a ∈ v.live f d from e.symm ▸ ha)
  · right
    obtain ⟨t,et,pt,ht⟩ := src.refresh pv hv
    refine ⟨t,pt,ht.le,le_trans ?_ (et.high src.base)⟩
    have gain := ev.promote (d := d) (k := k) (f := f) (C := C) src.base
    linarith [floorMass_pos u]

end Source
end
end GeodesicConsensus
