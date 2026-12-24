module

public import Geodesic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace GeodesicConsensus
open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Every physical sign interval of a pair in U lies inside L. -/
def Filled (U L : Finset (Word I)) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z, Between x z y → z ∈ L

def Spans (U : Finset (Word I)) (x y : Word I) := ∀ z ∈ U, Between x z y

def half (U : Finset (Word I)) (i : I) (b : Bool) := U.filter fun x => x i = b

variable {U L : Finset (Word I)} {i : I} {b : Bool} {x y : Word I}

omit [DecidableEq I] [Fintype I] in
@[simp] lemma mem_half : x ∈ half U i b ↔ x ∈ U ∧ x i = b := mem_filter

omit [DecidableEq I] [Fintype I] in
lemma Filled.subset (h : Filled U L) : U ⊆ L := fun x hx => h x hx x hx x (fun _ _ => rfl)

omit [DecidableEq I] [Fintype I] in
lemma Filled.half (h : Filled U L) (i : I) (b : Bool) :
    Filled (GeodesicConsensus.half U i b) (GeodesicConsensus.half L i b) := by
  intro x hx y hy z e
  obtain ⟨ux,ex⟩ := mem_half.mp hx
  obtain ⟨uy,ey⟩ := mem_half.mp hy
  exact mem_half.mpr ⟨h x ux y uy z e,(e i (ex.trans ey.symm)).trans ex⟩

omit [DecidableEq I] in
lemma halves (U : Finset (Word I)) (i : I) (b : Bool) :
    (half U i b).card + (half U i (!b)).card = U.card := by
  have dis : Disjoint (half U i b) (half U i (!b)) := by
    refine disjoint_left.mpr fun x h g => ?_
    have := (mem_half.mp h).2.symm.trans (mem_half.mp g).2
    cases b <;> contradiction
  rw [← card_union_of_disjoint dis]
  congr 1; ext x; simp only [mem_union,mem_half]; cases x i <;> cases b <;> simp

omit [Fintype I] in
lemma toggle_inj (i : I) : Function.Injective (fun x : Word I => flip x i) := by
  intro x y h; funext j
  have e := congrFun h j
  by_cases hj : j = i <;> simpa [flip,hj] using e

omit [Fintype I] in
lemma Filled.switch (h : Filled U L) (hx : x ∈ U) (hy : y ∈ U) (e : x i ≠ y i) : flip x i ∈ L := by
  apply h x hx y hy
  intro j hj
  have d : j ≠ i := fun eq => e (eq ▸ hj)
  simp [flip,d]

omit [Fintype I] in
lemma Filled.copy_le (h : Filled U L) (hy : (GeodesicConsensus.half U i (!b)).Nonempty) :
    (GeodesicConsensus.half U i b).card ≤ (GeodesicConsensus.half L i (!b)).card := by
  obtain ⟨y,hy⟩ := hy
  refine card_le_card_of_injOn (fun x => flip x i) ?_ (toggle_inj i).injOn
  intro x hx
  obtain ⟨ux,ex⟩ := mem_half.mp hx
  obtain ⟨uy,ey⟩ := mem_half.mp hy
  exact mem_half.mpr ⟨h.switch ux uy (by simp [ex,ey]),by simp [flip,ex]⟩

lemma third (h : Filled U L) (ratio : 3*L.card < 4*U.card) (a : (half U i b).Nonempty) :
    U.card < 3*(half U i b).card := by
  have copy := h.copy_le (i := i) (b := !b) (by simpa)
  simp only [Bool.not_not] at copy
  have keep := card_le_card (h.half i (!b)).subset
  have := halves U i b
  have := halves L i b
  omega

/-- A varying coordinate cannot disappear in either occupied half: switching
just that coordinate would give too many new words. -/
lemma persists (h : Filled U L) (ratio : 3*L.card < 4*U.card) (a : (half U i b).Nonempty)
    {j : I} (ne : j ≠ i) {z : Word I} (hz : z ∈ U) : ∃ w ∈ half U i b, w j = z j := by
  by_contra! bad
  let V := (half U i b).image (fun x => flip x j)
  have eq : V.card = (half U i b).card := card_image_of_injective _ (toggle_inj _)
  have sub : V ⊆ L \ U := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have e := bad w hw
    refine mem_sdiff.mpr ⟨h.switch (mem_half.mp hw).1 hz e,fun g => ?_⟩
    have hn := bad (flip w j) (mem_half.mpr ⟨g,by simp [flip,ne.symm,(mem_half.mp hw).2]⟩)
    simp only [flip,ite_true] at hn
    cases ew : w j <;> cases ez : z j <;> simp_all
  have le := card_le_card sub
  rw [card_sdiff_of_subset h.subset,eq] at le
  have := third h ratio a
  omega

private def reflect (x y z : Word I) : Word I := fun k => if x k = y k then x k else !z k

lemma spans_lift (h : Filled U L) (ratio : 3*L.card < 4*U.card)
    (ha : (half U i b).Nonempty) (hb : (half U i (!b)).Nonempty)
    (hx : x ∈ half U i b) (hy : y ∈ half U i b)
    (span : Spans (half U i b) x y) : ∃ v ∈ U, ∃ w ∈ U, Spans U v w := by
  have constant {j : I} (d : j ≠ i) (e : x j = y j) {z : Word I} (hz : z ∈ U) : z j = x j := by
    obtain ⟨w,hw,eq⟩ := persists h ratio ha d hz
    exact eq.symm.trans (span w hw j e)
  obtain ⟨ux,xi⟩ := mem_half.mp hx
  obtain ⟨uy,yi⟩ := mem_half.mp hy
  have refl (z : Word I) (hz : z ∈ half U i (!b)) :
      reflect x y z ∈ half L i b ∧ Spans U (reflect x y z) z := by
    constructor
    · refine mem_half.mpr ⟨h x ux y uy _ (fun j he => by simp [reflect,he]),by simp [reflect,xi,yi]⟩
    · intro w hw j e
      by_cases he : x j = y j
      · have ne : j ≠ i := by
          rintro rfl; simp [reflect,xi,yi,(mem_half.mp hz).2] at e
        simpa [reflect,he] using constant ne he hw
      · simp [reflect,he] at e
  by_contra bad
  let B := half U i (!b)
  have room : B.card ≤ (half L i b \ half U i b).card := by
    apply card_le_card_of_injOn (reflect x y)
    · intro z hz
      exact mem_sdiff.mpr ⟨(refl z hz).1,fun g => bad ⟨_,(mem_half.mp g).1,z,(mem_half.mp hz).1,(refl z hz).2⟩⟩
    · intro v hv w hw e
      funext j
      by_cases ne : j = i
      · subst j; exact (mem_half.mp hv).2.trans (mem_half.mp hw).2.symm
      by_cases he : x j = y j
      · exact (constant ne he (mem_half.mp hv).1).trans (constant ne he (mem_half.mp hw).1).symm
      · simpa [reflect,he] using congrFun e j
  rw [card_sdiff_of_subset (h.half i b).subset] at room
  have enough := card_le_card (h.half i b).subset
  have opp := card_le_card (h.half i (!b)).subset
  have sumU := halves U i b
  have sumL := halves L i b
  have large := third h ratio hb
  unfold B at room
  omega

/-- Strict 4/3 threshold. At equality the three corners of a square show
that it need not contain an opposite pair in its coordinate hull. -/
theorem opposite (h : Filled U L) (ratio : 3*L.card < 4*U.card) :
    ∃ x ∈ U, ∃ y ∈ U, Spans U x y := by
  induction U using Finset.strongInductionOn generalizing L with
  | _ U ih =>
    have nonempty : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := nonempty
    by_cases e : ∀ z ∈ U, z = x
    · exact ⟨x,hx,x,hx,by intro z hz; rw [e z hz]; exact fun _ _ => rfl⟩
    push Not at e
    obtain ⟨y,hy,d⟩ := e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp d
    let b := x i
    have left : (half U i b).Nonempty := ⟨x,mem_half.mpr ⟨hx,rfl⟩⟩
    have right : (half U i (!b)).Nonempty := by
      refine ⟨y,mem_half.mpr ⟨hy,?_⟩⟩
      unfold b; cases a : x i <;> cases c : y i <;> simp_all
    have small (t : Bool) (a : (half U i t).Nonempty) (g : (half U i (!t)).Nonempty)
        (r : 3*(half L i t).card < 4*(half U i t).card) : ∃ v ∈ U, ∃ w ∈ U, Spans U v w := by
      have proper : half U i t ⊂ U := by
        refine ⟨filter_subset _ _,fun ge => ?_⟩
        obtain ⟨w,hw⟩ := g
        have e := (mem_half.mp (ge (mem_half.mp hw).1)).2.symm.trans (mem_half.mp hw).2
        simp at e
      obtain ⟨v,hv,w,hw,sp⟩ := ih _ proper (h.half i t) r
      exact spans_lift h ratio a g hv hw sp
    by_cases r : 3*(half L i b).card < 4*(half U i b).card
    · exact small b left right r
    · have u := halves U i b
      have l := halves L i b
      exact small (!b) right (by simpa) (by omega)

end GeodesicConsensus
