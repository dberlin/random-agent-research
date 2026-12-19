module

public import Pair

@[expose] public section

namespace Neighbors
open Var

def weight (S : Pool) := ∑ C ∈ S, C.card

theorem weight_union (A B : Pool) : weight (A ∪ B) ≤ weight A + weight B := by
  unfold weight
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

theorem weight_image {ι : Type} (I : Finset ι) (f : ι → Clause) :
    weight (I.image f) ≤ ∑ i ∈ I, (f i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.image_insert,← Finset.singleton_union]
    apply (weight_union _ _).trans
    simpa [weight] using Nat.add_le_add_left ih (f i).card

theorem weight_rows (I : Finset ℕ) (f : ℕ → Pool) :
    weight (I.biUnion f) ≤ ∑ i ∈ I, weight (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.biUnion_insert]
    exact (weight_union _ _).trans (Nat.add_le_add_left ih _)

namespace Input
variable (F : Input)

def volume := ∑ i ∈ F.idx, ((F.row i).card + 1)

theorem D_bound : (∑ i ∈ F.idx, (F.D i).card) ≤ F.volume :=
  Finset.sum_le_sum fun _ _ => Finset.card_insert_le _ _

theorem count_bound : F.idx.card ≤ F.volume := by
  simpa [volume] using (Finset.sum_le_sum (s := F.idx) (f := fun _ => 1)
    (g := fun i => (F.row i).card+1) (fun _ _ => Nat.le_add_left _ _))

theorem size_bound (b : Bool) : weight (F.out b) ≤ 9 * F.volume + 2 := by
  have hA : weight (F.idx.image F.A) ≤ F.volume + F.idx.card := by
    apply (weight_image _ _).trans
    have hh := Finset.sum_le_sum (s := F.idx) (f := fun i => (F.A i).card)
      (g := fun i => (F.D i).card + 1) (fun _ _ => Finset.card_insert_le _ _)
    rw [Finset.sum_add_distrib] at hh
    simpa using hh.trans (Nat.add_le_add_right F.D_bound _)
  have hE : weight (F.idx.image link) ≤ F.idx.card * 2 := by
    apply (weight_image _ _).trans
    simp [link]
  have hB : weight (F.idx.biUnion fun i => (F.D i).image (test i)) ≤ 3 * F.volume := by
    apply (weight_rows _ _).trans
    apply le_trans _ (Nat.mul_le_mul_left 3 F.D_bound)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (weight_image _ _).trans
    have hh : ∀ l, (test i l).card ≤ 3 := by
      intro l
      unfold test
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := F.D i) (g := fun _ => 3) (fun l _ => hh l)
  have small (l : Lit) (f : ℕ → Lit) :
      weight {insert l (F.idx.image f)} ≤ F.idx.card+1 := by
    simp only [weight,Finset.sum_singleton]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  have hT : weight {F.tailC} ≤ F.idx.card + 1 := small _ _
  have hS : weight {F.special b} ≤ F.idx.card + 1 := small _ _
  have h := weight_union (F.idx.image F.A) (F.idx.image link)
  have j := weight_union (F.idx.image F.A ∪ F.idx.image link)
    (F.idx.biUnion fun i => (F.D i).image (test i))
  have k := weight_union {F.tailC} ((F.idx.image F.A ∪ F.idx.image link) ∪
    F.idx.biUnion fun i => (F.D i).image (test i))
  have u := weight_union {F.special b} F.common
  rw [Finset.singleton_union] at u k
  change weight (F.out b) ≤ _ at u
  change weight F.common ≤ _ at k
  have := F.count_bound
  omega

def fixSide (b : Bool) : Pin
  | raw _ => none
  | arm c => some (decide (c = b))
  | _ => some false

theorem into_source (b : Bool) : restrict (fixSide b) (F.out b) ⊆ F.source b := by
  classical
  intro C hc
  obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hK,hs⟩ := Finset.mem_filter.mp hK
  rcases Finset.mem_insert.mp hK with rfl|hh
  · exact (hs (arm b,true) (by simp [special]) (by simp [fixSide])).elim
  rcases F.mem.mp hh with rfl|⟨i,hi,rfl⟩|⟨i,_,rfl⟩|⟨i,_,l,_,rfl⟩
  · exact (hs (mode,false) (by simp [tailC]) rfl).elim
  · have he : F.side i = b := by
      have := hs (arm (F.side i),false) (by simp [A,D])
      simpa [fixSide] using this
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,?_⟩
    ext l
    constructor
    · intro hl
      obtain ⟨j,hj⟩ := F.rawOnly i hi l hl
      exact Finset.mem_filter.mpr ⟨by simp [A,D,hl], by simp [hj,fixSide]⟩
    · intro hl
      obtain ⟨hl,hf⟩ := Finset.mem_filter.mp hl
      simp only [A,D,Finset.mem_insert] at hl
      rcases hl with rfl|rfl|hl
      · simp [fixSide] at hf
      · simp [fixSide] at hf
      · exact hl
  · exact (hs (mark i,false) (by simp [link]) rfl).elim
  · exact (hs (mode,false) (by simp [test]) rfl).elim

theorem lower (b : Bool) (n : ℕ) (h : Refutes (F.out b) n) : Refutes (F.source b) n :=
  Der.enlarge (h.pin (fixSide b)) (F.into_source b) le_rfl

def guardC (i : ℕ) : Clause := {(mark i,true),(mode,false)}
def clearC (i : ℕ) : Clause := {(mark i,false)}

theorem make_guards (b : Bool) : Der (F.out b) (F.idx.image guardC) F.volume := by
  apply Der.enlarge (S := F.common) (n := ∑ i ∈ F.idx, (F.D i).card) _ (Finset.subset_insert _ _) F.D_bound
  apply Der.collect F.idx guardC (fun i => (F.D i).card)
  intro i hi
  apply Der.strip
  · refine ⟨F.A i,F.mem.mpr (.inr (.inl ⟨i,hi,rfl⟩)),?_⟩
    intro l hl
    simp [A] at hl
    simp [guardC]; tauto
  · intro l hl
    refine ⟨test i l,F.mem.mpr (.inr (.inr (.inr ⟨i,hi,l,hl,rfl⟩))),?_⟩
    intro k hk
    simp [test] at hk
    simp [guardC]; tauto

/-- A cut with both parents available up to weakening. -/
theorem single {S : Pool} {C : Clause} (l : Lit) (h : Has S (insert l C))
    (g : Has S (insert (flip l) C)) : Der S {C} 1 :=
  .seq (.cut l h g) (Der.sub (n := 0) (by simp)) (by decide)

theorem addTo {S T : Pool} {n : ℕ} (d : Der S T n) : Der S (T ∪ S) n := by
  have := d.frame S
  rwa [Finset.union_idempotent] at this

theorem clear (b : Bool) : Der (F.out b) (F.idx.image clearC) (3 * F.volume) := by
  let S := F.idx.image guardC ∪ F.out b
  have f : F.common ⊆ S := (Finset.subset_insert _ _).trans Finset.subset_union_right
  let neg : Clause := {(mode,false)}
  have d : Der S {neg} F.volume := by
    let xs := F.idx.image fun i => (mark i,false)
    apply Der.enlarge (S := S) (n := xs.card) _ (Finset.Subset.refl _) (Finset.card_image_le.trans F.count_bound)
    apply Der.strip xs
    · exact (known (f (F.mem.mpr (.inl rfl)))).up (by intro l hl; simpa [tailC,xs,neg,or_comm] using hl)
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact known (Finset.mem_union_left _ (Finset.mem_image_of_mem guardC hi))
  have cnt : (∑ _i ∈ F.idx, 1) ≤ F.volume := by simpa using F.count_bound
  refine Der.seq (addTo (F.make_guards b)) (Der.seq (addTo d) ?_ (by omega : F.volume + (∑ _i ∈ F.idx, 1) ≤ 2 * F.volume)) (by omega)
  apply Der.collect F.idx clearC (fun _ => 1)
  intro i hi
  apply single (mode,true)
  · exact (known (Finset.mem_union_right {neg} (f (F.mem.mpr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))))).up
      (by intro l hl; simpa [link,clearC,or_comm] using hl)
  · exact (known (Finset.mem_union_left S (Finset.mem_singleton_self neg))).up
      (by simp [neg,flip])

theorem restore (b : Bool) : Der (F.out b) (F.source b) (6 * F.volume) := by
  let S := F.idx.image clearC ∪ F.out b
  have vc (i) (hi : i ∈ F.idx) : Has S (clearC i) :=
    known (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  let yes : Clause := {(arm b,true)}
  have dy : Der S {yes} F.volume := by
    let xs := F.idx.image fun i => (mark i,true)
    apply Der.enlarge (S := S) (n := xs.card) _ (Finset.Subset.refl _) (Finset.card_image_le.trans F.count_bound)
    apply Der.strip xs
    · have he : F.special b ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      exact (known he).up (by intro l hl; simpa [special,xs,yes,or_comm] using hl)
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact (vc i hi).up (by simp [clearC,flip])
  have hd : Der S (F.idx.image F.D) F.volume := by
    apply Der.enlarge (S := S) (n := ∑ _i ∈ F.idx, 1) _ (Finset.Subset.refl _) (by simpa using F.count_bound)
    apply Der.collect F.idx F.D (fun _ => 1)
    intro i hi
    apply single (mark i,true)
    · have he : F.A i ∈ F.common := F.mem.mpr (.inr (.inl ⟨i,hi,rfl⟩))
      exact known (Finset.mem_union_right _ (Finset.mem_insert_of_mem he))
    · exact (vc i hi).up (by simp [clearC,flip])
  have cnt : (∑ _i ∈ F.indices b, 1) ≤ F.volume := by
    simpa using (Finset.card_le_card (show F.indices b ⊆ F.idx from Finset.filter_subset _ _)).trans F.count_bound
  refine .seq (addTo (F.clear b)) (.seq (hd.both dy (by omega : F.volume + F.volume ≤ 2*F.volume)) ?_
    (by omega : 2*F.volume + (∑ _i ∈ F.indices b, 1) ≤ 3*F.volume)) (by omega)
  apply Der.collect (F.indices b) F.row (fun _ => 1)
  intro i hi
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
  apply single (arm b,false)
  · have he := Finset.mem_image_of_mem F.D hi
    unfold D at he
    rw [hs] at he
    exact known (Finset.mem_union_left _ he)
  · exact (known (Finset.mem_union_right _ (Finset.mem_singleton_self yes))).up (by simp [yes,flip])

theorem upper (b : Bool) (n : ℕ) (h : Refutes (F.source b) n) :
    Refutes (F.out b) (n + 6 * F.volume) := .seq (F.restore b) h (by omega)

theorem fresh (b : Bool) : F.special b ∉ F.common := by
  intro h
  have := (show Models (fun _ => false) F.common from by
    intro c hc
    rcases F.mem.mp hc with rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,l,_,rfl⟩ <;> simp) _ h
  simp at this

theorem edited (b : Bool) : F.special b \ F.special (!b) = {(arm b,true)} := by
  ext l
  simp only [Finset.mem_sdiff, special, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h,g⟩
    exact h.resolve_right (fun e => g (.inr e))
  · rintro rfl
    simp

/-- Two arbitrary unsatisfiable inputs, one changed literal, exact deletion threshold. -/
theorem minimal_neighbors :
    (∀ b, F.special b \ F.special (!b) = {(arm b,true)} ∧ F.special b ∉ F.common ∧
      Minimal (F.out b) ∧ weight (F.out b) ≤ 9 * F.volume + 2 ∧
      (∀ n, Refutes (F.out b) n → Refutes (F.source b) n) ∧
      (∀ n, Refutes (F.source b) n → Refutes (F.out b) (n + 6 * F.volume))) ∧
    (∀ k, F.distinguish k ↔ F.violatesAtMost k) :=
  ⟨fun b => ⟨F.edited b,F.fresh b,F.minimal b,F.size_bound b,F.lower b,F.upper b⟩,F.distance⟩

#print axioms minimal_neighbors
end Input
end Neighbors
