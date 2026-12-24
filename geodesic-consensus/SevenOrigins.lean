module

public import OriginTransfer

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset Check
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Label the two poles and their common exterior separately. -/
private def part (X Y : Finset I) (i : I) : Option Bool :=
  if i ∈ X then some true else if i ∈ Y then some false else none

private def block (X Y : Finset I) (c : Option Bool) :=
  univ.filter fun i => part X Y i = c

private lemma blocks {X Y : Finset I} (d : Disjoint X Y) :
    block X Y (some true) = X ∧ block X Y (some false) = Y ∧ block X Y none = (X ∪ Y)ᶜ := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> unfold block <;> rw [mem_filter]
  all_goals
    by_cases x : i ∈ X
    · simp [part,x,disjoint_left.mp d x]
    · by_cases y : i ∈ Y <;> simp [part,x,y]

private lemma block_count (seven : Fintype.card I = 7) {X Y : Finset I}
    (hx : X.card = 3) (hy : Y.card = 3) (d : Disjoint X Y) (c : Option Bool) :
    (block X Y c).card = if c.isSome then 3 else 1 := by
  obtain ⟨a,b,e⟩ := blocks d
  cases c with
  | none => rw [e,card_compl,seven,card_union_of_disjoint d,hx,hy]; rfl
  | some v => cases v <;> simp [a,b,hx,hy]

private lemma frame (seven : Fintype.card I = 7) {X Y : Finset I}
    (hx : X.card = 3) (hy : Y.card = 3) (d : Disjoint X Y) :
    ∃ e : Fin 7 → I, Function.Injective e ∧ triple e 0 = X ∧ triple e 1 = Y := by
  have a := raw_size (by decide : 0 < 35)
  have b := raw_size (by decide : 1 < 35)
  have dis : Disjoint (raw 0) (raw 1) := by decide +kernel
  let A := block (raw 0) (raw 1)
  let B := block X Y
  let tag := part (raw 0) (raw 1)
  have size (c : Option Bool) : Fintype.card ↥(A c) = Fintype.card ↥(B c) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact (block_count (by simp) a b dis c).trans (block_count seven hx hy d c).symm
  let p (c : Option Bool) := Fintype.equivOfCardEq (size c)
  have mem (i : Fin 7) : i ∈ A (tag i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let e (i : Fin 7) := (p (tag i) ⟨i,mem i⟩).val
  have respects (i : Fin 7) : part X Y (e i) = tag i :=
    (mem_filter.mp (p (tag i) ⟨i,mem i⟩).property).2
  have inj : Function.Injective e := by
    intro i j eq
    have same : tag i = tag j := (respects i).symm.trans ((congrArg (part X Y) eq).trans (respects j))
    have key (c r : Option Bool) (u : ↥(A c)) (v : ↥(A r)) (matchTag : c = r)
        (matchValue : (p c u).val = (p r v).val) : u.val = v.val := by
      subst r
      exact congrArg Subtype.val ((p c).injective (Subtype.ext matchValue))
    exact key _ _ ⟨i,mem i⟩ ⟨j,mem j⟩ same eq
  have maps (c : Option Bool) : (A c).image e = B c := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(respects i).trans (mem_filter.mp hi).2⟩
    · rw [card_image_of_injective _ inj]
      simpa using (size c).symm.le
  obtain ⟨p0,p1,_⟩ := blocks dis
  obtain ⟨q0,q1,_⟩ := blocks d
  refine ⟨e,inj,?_,?_⟩
  · simpa only [A,B,p0,q0,triple] using maps (some true)
  · simpa only [A,B,p1,q1,triple] using maps (some false)

private lemma from_pair (seven : Fintype.card I = 7) (f : Finset I → Bool) {X Y : Finset I}
    (hx : X.card = 3) (hy : Y.card = 3) (d : Disjoint X Y) (eq : f X = f Y)
    (failed : ¬Good f X) : 18 ≤ (starts f).card := by
  obtain ⟨e,inj,left,right⟩ := frame seven hx hy d
  let g := labels e f (f X)
  have red : g 0 = true := by simp [g,labels,left]
  have red' : g 1 = true := by simp [g,labels,right,eq]
  apply blocked_count inj red red'
  intro i hi j hj edge first
  change g (j+11) = false
  cases last : g (j+11) with
  | false => rfl
  | true =>
    have hit : origin g 0 := ⟨i+2,j+11,1,edge,red.trans first.symm,red.trans last.symm,red.trans red'.symm⟩
    have good := transfer inj (by decide : 0 < 35) hit
    rw [left] at good
    exact (failed good).elim

/-- In every binary colouring of the triples of seven sites, at least eighteen
of the thirty-five starts have a monochromatic three-swap geodesic. -/
theorem seven_origins (seven : Fintype.card I = 7) (f : Finset I → Bool) :
    18 ≤ (starts f).card := by
  by_contra small
  let T : Finset (Finset I) := powersetCard 3 univ
  have size : T.card = 35 := by
    unfold T
    rw [card_powersetCard,card_univ,seven]
    decide
  have fail := isolated_triples seven f (T.filter fun X => ¬Good f X)
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2) (by
      intro X h Y hy d eq
      obtain ⟨mem,failed⟩ := mem_filter.mp h
      exact small (from_pair seven f (mem_powersetCard.mp mem).2 hy d eq failed))
  have total := card_filter_add_card_filter_not (s := T) (Good f)
  unfold starts at small
  change ¬18 ≤ (T.filter (Good f)).card at small
  omega

end
end GeodesicConsensus.Origins
