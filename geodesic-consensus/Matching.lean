module

public import Physical
public import IntervalHull

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

/-- A matching as an involution, extended by the identity outside the finite set. -/
structure Matching {α : Type} (E : α → α → Prop) (s : Finset α) (m : α → α) : Prop where
  invol : Function.Involutive m
  outside : ∀ x ∉ s, m x = x
  edge : ∀ x, m x ≠ x → E x (m x)
  maximal : ∀ x ∈ s, ∀ y ∈ s, m x = x → m y = y → ¬ E x y

lemma matching_exists {α : Type} (E : α → α → Prop) (sym : ∀ x y, E x y → E y x)
    (irr : ∀ x, ¬ E x x) (s : Finset α) : ∃ m, Matching E s m := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases existsEdge : ∃ x ∈ s, ∃ y ∈ s, E x y
    · obtain ⟨x,hx,y,hy,exy⟩ := existsEdge
      have d : x ≠ y := by rintro rfl; exact irr _ exy
      let t := (s.erase x).erase y
      have sub : t ⊂ s := ⟨(erase_subset _ _).trans (erase_subset _ _),
        fun ge => notMem_erase _ _ (ge hy)⟩
      obtain ⟨m,h⟩ := ih t sub
      let n := fun z => if z = x then y else if z = y then x else m z
      have nx : n x = y := by simp [n]
      have ny : n y = x := by simp [n,d.symm]
      have rest {z} (a : z ≠ x) (b : z ≠ y) : n z = m z := by simp [n,a,b]
      refine ⟨n,?_,?_,?_,?_⟩
      · intro z
        by_cases a : z = x
        · rw [a,nx,ny]
        by_cases b : z = y
        · rw [b,ny,nx]
        have avoid {w} (hw : w ∉ t) (ne : z ≠ w) : m z ≠ w :=
          fun e => ne (h.invol.injective (e.trans (h.outside _ hw).symm))
        rw [rest a b,rest (avoid (by simp [t]) a) (avoid (by simp [t]) b),h.invol z]
      · intro z hz
        rw [rest (z := z) (fun e => hz (e.symm ▸ hx)) (fun e => hz (e.symm ▸ hy))]
        exact h.outside z (fun g => hz (sub.1 g))
      · intro z
        by_cases a : z = x
        · rw [a,nx]; exact fun _ => exy
        by_cases b : z = y
        · rw [b,ny]; exact fun _ => sym x y exy
        rw [rest a b]; exact h.edge z
      · have old (z) (hz : z ∈ s) (g : n z = z) : z ∈ t ∧ m z = z := by
          have a : z ≠ x := by rintro rfl; exact d (g.symm.trans nx)
          have b : z ≠ y := by rintro rfl; exact d (ny.symm.trans g)
          exact ⟨by simp [t,hz,a,b],(rest a b).symm.trans g⟩
        intro v hv w hw gv gw
        exact h.maximal v (old _ hv gv).1 w (old _ hw gw).1 (old _ hv gv).2 (old _ hw gw).2
    · push Not at existsEdge
      exact ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ ne => False.elim (ne rfl),
        fun _ hx _ hy _ _ => existsEdge _ hx _ hy⟩

lemma Matching.perm {α : Type} {E : α → α → Prop} {s : Finset α} {m : α → α}
    (h : Matching E s m) : Set.BijOn m ↑s ↑s := by
  have maps : Set.MapsTo m ↑s ↑s := by
    intro x hx
    by_contra g
    have e := (h.invol x).symm.trans (h.outside (m x) g)
    exact g (e ▸ hx)
  exact ⟨maps,h.invol.injective.injOn,fun x hx => ⟨m x,maps hx,h.invol x⟩⟩

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

/-- A sign chart on the current active sites. Exterior physical bits are fixed;
changing a sign complements every physical bit of that site. -/
structure Chart (owner : J → Option I) (U : Finset I) (current : Word I → Word J) : Prop where
  active : ∀ i ∈ U, ∀ j, owner j = some i → ∀ x y, current x j = current y j ↔ x i = y i
  exterior : ∀ j ∉ bits owner U, ∀ x y, current x j = current y j

def SameOff (R : Finset I) (x y : Word I) := ∀ i ∉ R, x i = y i

def Cross (f : Word J → Bool) (d : Bool) (current : Word I → Word J) (R : Finset I)
    (x y : Word I) := x ≠ y ∧ SameOff R x y ∧ ∃ z, Between (current x) z (current y) ∧ f z ≠ d

variable {owner : J → Option I} {U R : Finset I} {orig current : Word I → Word J}
  {f : Word J → Bool} {d : Bool} {x y z : Word I} {M : Moves I} {L : Finset (Word I)}

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
lemma Cross.symm (h : Cross f d current R x y) : Cross f d current R y x := by
  obtain ⟨ne,eq,w,mid,hw⟩ := h
  exact ⟨ne.symm,fun i hi => (eq i hi).symm,w,fun j e => (mid j e.symm).trans e.symm,hw⟩

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
lemma match_chunks (f : Word J → Bool) (d : Bool) (current : Word I → Word J) (L : Finset (Word I)) :
    ∃ M : Moves I, ∀ R, Matching (Cross f d current R) L (M R) := by
  exact Classical.axiomOfChoice fun R => matching_exists (Cross f d current R)
    (fun _ _ h => h.symm) (fun _ h => h.1 rfl) L

omit [Fintype I] [DecidableEq J] in
lemma Chart.confined (h : Chart owner U current) (e : SameOff R x y)
    (j : J) (ne : current x j ≠ current y j) : j ∈ bits owner R := by
  have g : j ∈ bits owner U := by by_contra a; exact ne (h.exterior j a x y)
  obtain ⟨i,hi,eij⟩ := (mem_filter.mp g).2
  refine mem_filter.mpr ⟨mem_univ _,i,?_,eij⟩
  by_contra a
  exact ne ((h.active i hi j eij x y).mpr (e i a))

omit [Fintype I] [DecidableEq J] in
lemma Chart.between (h : Chart owner U current) (mid : Between x z y) :
    Between (current x) (current z) (current y) := by
  intro j e
  by_cases g : j ∈ bits owner U
  · obtain ⟨i,hi,eij⟩ := (mem_filter.mp g).2
    exact (h.active i hi j eij _ _).mpr (mid i ((h.active i hi j eij _ _).mp e))
  · exact h.exterior _ g _ _

omit [Fintype I] [DecidableEq J] in
lemma Chart.swaps (h : Chart owner U current)
    (keep : ∀ a b i, i ∈ U → a i = b i → ∀ j, owner j = some i → orig a j = current b j)
    (live : ∀ a ∈ L, f (current a) = d)
    (matchings : ∀ R, Matching (Cross f d current R) L (M R)) : Swaps f owner orig current U L M := by
  refine ⟨keep,fun R _ => (matchings R).perm,?_,?_⟩
  · intro R hr a ha j ne
    have g : M R a ≠ a := by intro e; rw [e] at ne; contradiction
    exact h.confined ((matchings R).edge a g).2.1 j ne
  · intro R hr a ha g
    obtain ⟨w,mid,hw⟩ := ((matchings R).edge a g).2.2
    refine ⟨w,mid,?_,?_⟩
    · rw [live _ ha]; exact hw.symm
    · rw [live _ ((matchings R).perm.mapsTo ha)]; exact hw

end
end GeodesicConsensus
