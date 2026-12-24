module

public import Matching

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]

def CanFill (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (x : Word I) (V : Finset I) := ∀ w : Word J, (∀ j ∉ bits owner V, w j = current x j) → f w = d

def Free (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (x : Word I) := univ.filter fun i => CanFill f d owner current x {i}

/-- A single box for the entire exterior fiber; the empty box is admissible. -/
structure LiveBox (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (R : Finset I) (s B : Finset (Word I)) (V : Finset I) : Prop where
  sites : V ⊆ R
  live : B ⊆ s
  inside : ∀ x ∈ B, ∀ y, y ∈ B ↔ SameOff V y x
  safe : ∀ x ∈ B, CanFill f d owner current x V

def fiber (s : Finset (Word I)) (R : Finset I) (a : Word I) := s.filter fun x => SameOff R x a

def failures (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (R : Finset I) (s B : Finset (Word I)) (V : Finset I) :=
  s.filter fun x => ¬ (x ∈ B ∧ V = R ∩ Free f d owner current x)

variable {f : Word J → Bool} {d : Bool} {owner : J → Option I} {current : Word I → Word J}
  {U R V : Finset I} {L B : Finset (Word I)} {a x y : Word I} {m : Word I → Word I}

omit [Fintype I] in
lemma Chart.inside_sign (h : Chart owner U current) (hh : CanFill f d owner current x V)
    (eq : SameOff V y x) : f (current y) = d := by
  apply hh
  intro j hj
  by_contra ne
  exact hj (h.confined eq j ne)

lemma LiveBox.price (h : Chart owner U current) (live : ∀ x, x ∈ L ↔ f (current x) = d)
    (box : LiveBox f d owner current R (fiber L R a) B V) :
    (failures f d owner current R (fiber L R a) B V).card ≤ 2*((fiber L R a) \ B).card := by
  let s := fiber L R a
  let F := failures f d owner current R s B V
  have witness : ∀ x ∈ F ∩ B, ∃ y ∈ s \ B, ∀ i ∈ V, y i = x i := by
    intro x hx
    obtain ⟨bad,bx⟩ := mem_inter.mp hx
    have inside : V ⊆ R ∩ Free f d owner current x := by
      intro i hi
      refine mem_inter.mpr ⟨box.sites hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro w hw
      apply box.safe x bx w
      intro j hj
      refine hw j (fun g => hj ?_)
      obtain ⟨k,hk,e⟩ := (mem_filter.mp g).2
      exact mem_filter.mpr ⟨mem_univ _,k,mem_singleton.mp hk ▸ hi,e⟩
    have missed : ¬ R ∩ Free f d owner current x ⊆ V := fun sub =>
      (mem_filter.mp bad).2 ⟨bx,Subset.antisymm inside sub⟩
    obtain ⟨i,hi,ne⟩ := not_subset.mp missed
    obtain ⟨ir,free⟩ := mem_inter.mp hi
    have eq : SameOff {i} (flip x i) x := by
      intro j hj; simp [flip,show j ≠ i from fun e => hj (mem_singleton.mpr e)]
    have atx := (mem_filter.mp (box.live bx)).2
    refine ⟨flip x i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨(live _).mpr (h.inside_sign (mem_filter.mp free).2 eq),?_⟩,?_⟩,?_⟩
    · intro j hj
      exact (eq j (by simp; exact fun e => hj (e.symm ▸ ir))).trans (atx j hj)
    · intro g
      have := (box.inside x bx _).mp g i ne
      simp [flip] at this
    · intro j hj
      exact eq j (by simp; exact fun e => ne (e ▸ hj))
  choose! g hg eq using witness
  have count : (F ∩ B).card ≤ (s \ B).card := by
    refine card_le_card_of_injOn g (fun _ hx => hg _ hx) ?_
    intro x hx y hy e
    have off := (box.inside y (mem_inter.mp hy).2 x).mp (mem_inter.mp hx).2
    funext i
    by_cases hi : i ∈ V
    · exact (eq x hx i hi).symm.trans ((congrFun e i).trans (eq y hy i hi))
    · exact off i hi
  have other : F \ B ⊆ s \ B := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have cover := card_sdiff_add_card_inter F B
  change F.card ≤ 2*(s \ B).card
  have := card_le_card other
  omega

/-- Construct a common box from the unmatched corners of a maximal matching.
The four-to-one charge includes fibers where no box can be promised. -/
theorem Chart.box (h : Chart owner U current) (live : ∀ x, x ∈ L ↔ f (current x) = d)
    (hr : R ⊆ U) (mat : Matching (Cross f d current R) L m) (a : Word I) :
    ∃ B V, LiveBox f d owner current R (fiber L R a) B V ∧
      (failures f d owner current R (fiber L R a) B V).card ≤
        4*((fiber L R a).filter fun x => m x ≠ x).card := by
  let s := fiber L R a
  let T := s.filter fun x => m x = x
  let P := s.filter fun x => m x ≠ x
  have split : T.card + P.card = s.card := card_filter_add_card_filter_not (fun x => m x = x)
  by_cases big : 3*s.card < 4*T.card
  · have mem {x} (g : x ∈ T) : x ∈ L ∧ SameOff R x a ∧ m x = x := by
      obtain ⟨hx,e⟩ := mem_filter.mp g
      exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,e⟩
    have safe {x y} (hx : x ∈ T) (hy : y ∈ T) (w : Word J) (mid : Between (current x) w (current y)) :
        f w = d := by
      obtain ⟨lx,sx,ex⟩ := mem hx
      obtain ⟨ly,sy,ey⟩ := mem hy
      by_cases eq : x = y
      · subst y
        have e : w = current x := funext fun j => mid j rfl
        rw [e]; exact (live x).mp lx
      by_contra ne
      exact mat.maximal x lx y ly ex ey ⟨eq,fun i hi => (sx i hi).trans (sy i hi).symm,w,mid,ne⟩
    have filled : Filled T s := by
      intro x hx y hy z mid
      refine mem_filter.mpr ⟨(live z).mpr (safe hx hy _ (h.between mid)),?_⟩
      intro i hi
      have eq := (mem hx).2.1 i hi
      exact (mid i (eq.trans ((mem hy).2.1 i hi).symm)).trans eq
    obtain ⟨x,hx,y,hy,span⟩ := opposite filled big
    let V := univ.filter fun i => x i ≠ y i
    let B := s.filter fun z => SameOff V z x
    have sites : V ⊆ R := by
      intro i hi
      by_contra g
      exact (mem_filter.mp hi).2 (((mem hx).2.1 i g).trans ((mem hy).2.1 i g).symm)
    have fill : CanFill f d owner current x V := by
      intro w hw
      apply safe hx hy w
      intro j e
      refine hw j fun g => ?_
      obtain ⟨i,hi,hij⟩ := (mem_filter.mp g).2
      exact (mem_filter.mp hi).2 ((h.active i (hr (sites hi)) j hij x y).mp e)
    have desc (z) : z ∈ B ↔ SameOff V z x := by
      refine ⟨fun g => (mem_filter.mp g).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
      refine mem_filter.mpr ⟨(live z).mpr (h.inside_sign fill e),?_⟩
      exact fun i hi => (e i (fun g => hi (sites g))).trans ((mem hx).2.1 i hi)
    have box : LiveBox f d owner current R s B V := by
      refine ⟨sites,filter_subset _ _,?_,?_⟩
      · intro z hz w
        rw [desc]
        have e := (desc _).mp hz
        exact ⟨fun g i hi => (g i hi).trans (e i hi).symm,fun g i hi => (g i hi).trans (e i hi)⟩
      · intro z hz w hw
        apply fill
        intro j hj
        refine (hw j hj).trans ?_
        by_contra ne
        exact hj (h.confined ((desc z).mp hz) j ne)
    have out : s \ B ⊆ P := by
      intro z hz
      obtain ⟨sz,ne⟩ := mem_sdiff.mp hz
      refine mem_filter.mpr ⟨sz,fun e => ne ((desc z).mpr ?_)⟩
      intro i hi
      exact span z (mem_filter.mpr ⟨sz,e⟩) i (by simpa [V] using hi)
    exact ⟨B,V,box,(LiveBox.price h live box).trans (show 2*(s \ B).card ≤ 4*P.card by
      have := card_le_card out; omega)⟩
  · refine ⟨∅,∅,⟨empty_subset _,empty_subset _,by simp,by simp⟩,?_⟩
    exact (card_le_card (filter_subset _ _)).trans (show s.card ≤ 4*P.card by omega)

end
end GeodesicConsensus
