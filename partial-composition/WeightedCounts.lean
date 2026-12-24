module
public import WeightedProjection
public import Mathlib.Data.Nat.Dist

@[expose] public section
namespace PartialComposition.Weighted
open Finset

variable {n : ℕ}

def Projected (f : Promise (Cube (Fin n))) (h : ℕ) (b : Bool) (x : ℕ) : Prop :=
  x ≤ n-h ∧ ∃ a ≤ n, x ≤ a ∧ a ≤ x+h ∧ ∀ s, (sites s).card = a → f s = some b

def Layered (f : Promise (Cube (Fin n))) : Prop :=
  ∀ s t, (sites s).card = (sites t).card → f s = f t

def dropBits (h : ℕ) (s : Cube (Fin n)) : Cube (Fin (n-h)) :=
  fun j => s ⟨h+j.val, by omega⟩

private theorem count_split {h k : ℕ} (e : n = h+k) (s : Cube (Fin n)) :
    (sites s).card = (sites (fun i : Fin h => s ⟨i.val, by omega⟩)).card +
      (sites (fun j : Fin k => s ⟨h+j.val, by omega⟩)).card := by
  subst n
  simp only [sites, card_filter, Fin.sum_univ_add]
  rfl

theorem project_label {f : Promise (Cube (Fin n))} (layer : Layered f) {h : ℕ} (hn : h ≤ n)
    {s : Cube (Fin n)} {b : Bool} (hs : f s = some b) :
    Projected f h b (sites (dropBits h s)).card := by
  have bound {k : ℕ} (t : Cube (Fin k)) : (sites t).card ≤ k := by
    simpa using card_le_univ (sites t)
  refine ⟨bound _, (sites s).card, bound _, ?_, ?_, fun t ht => (layer t s ht).trans hs⟩
  · rw [count_split (Nat.add_sub_of_le hn).symm s]
    exact Nat.le_add_left _ _
  · rw [count_split (Nat.add_sub_of_le hn).symm s, Nat.add_comm]
    exact Nat.add_le_add_left (bound _) _

theorem projected_bound (f : Promise (Cube (Fin n))) (w : Fin n → ℕ) (order : Antitone w) :
    ∃ h ≤ n, (∀ i, suffix w h i ≤ formula f w) ∧
      ∀ x y, Projected f h false x → Projected f h true y → x ≠ y ∧
        gauge (suffix w h) (min (max x y) (n-h-min x y)) ≤
          (Nat.dist x y : ℝ) * (5/4 * formula f w) := by
  obtain ⟨h,hn,_,light,pairs⟩ := formula_projection f w order
  refine ⟨h,hn,fun i => light ⟨h+i.val, by omega⟩ (Nat.le_add_right _ _), ?_⟩
  rintro x y ⟨xn,a,an,xa,ax,fa⟩ ⟨yn,c,cn,yc,cy,fc⟩
  rcases lt_trichotomy a c with ac | rfl | ca
  · obtain ⟨gap,cost⟩ := pairs a c false ⟨ac,cn,fa,fc⟩
    have xy : x < y := by omega
    refine ⟨xy.ne, ?_⟩
    rw [max_eq_right xy.le, min_eq_left xy.le, show Nat.dist x y = y-x by unfold Nat.dist; omega]
    exact cost x y xa ax yc cy yn
  · obtain ⟨s,hs⟩ := layer_exists an
    have := (fa s hs).symm.trans (fc s hs)
    contradiction
  · obtain ⟨gap,cost⟩ := pairs c a true ⟨ca,an,fc,fa⟩
    have yx : y < x := by omega
    refine ⟨yx.ne', ?_⟩
    rw [max_eq_left yx.le, min_eq_right yx.le, show Nat.dist x y = x-y by unfold Nat.dist; omega]
    exact cost y x yc cy xa ax xn

#check project_label
#print axioms project_label
#check projected_bound
#print axioms projected_bound
end PartialComposition.Weighted
