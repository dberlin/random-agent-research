module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace GeodesicConsensus
open Finset

abbrev Word (I : Type) := I → Bool

variable {I : Type} [DecidableEq I]

def flip (x : Word I) (i : I) : Word I := fun j => if j = i then !x j else x j

def walk (x : Word I) (p : List I) := p.foldl flip x

def jump (a b : Bool) : ℕ := if a = b then 0 else 1

def changes (f : Word I → Bool) (x : Word I) : List I → ℕ
  | [] => 0
  | i :: p => jump (f x) (f (flip x i)) + changes f (flip x i) p

@[simp] lemma walk_nil (x : Word I) : walk x [] = x := rfl
@[simp] lemma walk_cons (x : Word I) (i : I) (p : List I) :
    walk x (i :: p) = walk (flip x i) p := rfl

lemma walk_append (x : Word I) (p q : List I) :
    walk x (p ++ q) = walk (walk x p) q := List.foldl_append

lemma changes_append (f : Word I → Bool) (x : Word I) (p q : List I) :
    changes f x (p ++ q) = changes f x p + changes f (walk x p) q := by
  induction p generalizing x with
  | nil => simp [changes]
  | cons i p ih => simp [changes,ih,add_assoc]

lemma endpoint_cost (f : Word I → Bool) (x : Word I) (p : List I) :
    jump (f x) (f (walk x p)) ≤ changes f x p := by
  induction p generalizing x with
  | nil => simp [jump,changes]
  | cons i p ih =>
    rw [walk_cons,changes]
    refine le_trans ?_ (Nat.add_le_add_left (ih (flip x i)) _)
    unfold jump; split_ifs <;> grind

lemma walk_at (x : Word I) {p : List I} (hp : p.Nodup) (j : I) :
    walk x p j = if j ∈ p then !x j else x j := by
  induction p generalizing x with
  | nil => simp
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := List.nodup_cons.mp hp
    rw [walk_cons,ih _ hp]
    by_cases e : j = i
    · subst j; simp [flip,hi]
    · simp [flip,e]

/-- All coordinates occur exactly once. -/
def Full (p : List I) := p.Nodup ∧ ∀ i, i ∈ p

lemma Full.ends {p : List I} (hp : Full p) (x : Word I) : walk x p = fun i => !x i := by
  funext i; rw [walk_at x hp.1,ite_eq_left (hp.2 i)]

variable [Fintype I]

noncomputable def orders (I : Type) [Fintype I] [DecidableEq I] : Finset (List I) :=
  (univ : Finset I).toList.permutations.toFinset

lemma mem_orders {p : List I} : p ∈ orders I ↔ Full p := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (nodup_toList _),fun i => h.mem_iff.mpr (by simp)⟩
  · intro h
    exact (List.perm_ext_iff_of_nodup h.1 (nodup_toList _)).mpr (fun i => by simp [h.2 i])

noncomputable def W (f : Word I → Bool) (x : Word I) := (orders I).sup (changes f x)

lemma prefix_le (f : Word I → Bool) (x : Word I) {p : List I} (hp : p.Nodup) :
    changes f x p ≤ W f x := by
  let q := (univ \ p.toFinset).toList
  have hq (i : I) : i ∈ q ↔ i ∉ p := by simp [q]
  have full : Full (p ++ q) := by
    refine ⟨List.nodup_append.mpr ⟨hp,nodup_toList _,?_⟩,?_⟩
    · rintro i hi _ h rfl; exact (hq i).mp h hi
    · intro i; rw [List.mem_append,hq]; exact Classical.em _
  apply le_trans _ (le_sup (f := changes f x) (mem_orders.mpr full))
  rw [changes_append]; exact Nat.le_add_right ..

/-- Use exactly the physical bits that differ, including the empty path. -/
noncomputable def route (x y : Word I) := (univ.filter fun i => x i ≠ y i).toList

omit [DecidableEq I] in
lemma route_mem {x y : Word I} {i : I} : i ∈ route x y ↔ x i ≠ y i := by simp [route]

omit [DecidableEq I] in
lemma route_unique (x y : Word I) : (route x y).Nodup := nodup_toList _

lemma route_walk (x y : Word I) : walk x (route x y) = y := by
  funext i
  simp only [walk_at x (route_unique ..),route_mem]
  cases x i <;> cases y i <;> simp

/-- A prefix witnessing a rank threshold. A new origin can be selected for
another endpoint, but not halfway through this prefix. -/
def Reached (f : Word I → Bool) (C : Set (Word I)) (retired : Finset I) (k : ℕ) (y : Word I) :=
  ∃ x ∈ C, ∃ p : List I, p.Nodup ∧ (∀ i ∈ p, i ∈ retired) ∧ walk x p = y ∧ k ≤ changes f x p

variable {f : Word I → Bool} {C : Set (Word I)} {k K : ℕ} {S R : Finset I} {x y z : Word I}

omit [Fintype I] in
lemma initial : Reached f C ∅ k y ↔ y ∈ C ∧ k = 0 := by
  constructor
  · rintro ⟨x,hx,(_|⟨i,p⟩),_,hs,rfl,h⟩
    · exact ⟨hx,Nat.eq_zero_of_le_zero h⟩
    · exact False.elim (notMem_empty _ (hs i (by simp)))
  · rintro ⟨hy,rfl⟩; exact ⟨y,hy,[],by simp,by simp,rfl,le_rfl⟩

lemma Reached.bound (h : Reached f C S k y) (low : ∀ a ∈ C, W f a ≤ K) : k ≤ K := by
  obtain ⟨a,ha,p,hp,_,_,e⟩ := h
  exact e.trans ((prefix_le f a hp).trans (low a ha))

omit [Fintype I] in
lemma Reached.down (h : Reached f C S k y) {j : ℕ} (e : j ≤ k) : Reached f C S j y := by
  obtain ⟨a,ha,p,hp,hs,hw,hk⟩ := h
  exact ⟨a,ha,p,hp,hs,hw,e.trans hk⟩

lemma Reached.extend (h : Reached f C S k y) (dis : Disjoint S R)
    (fresh : ∀ i, y i ≠ z i → i ∈ R) : Reached f C (S ∪ R) (k + jump (f y) (f z)) z := by
  obtain ⟨a,ha,p,hp,hs,rfl,hk⟩ := h
  refine ⟨a,ha,p ++ route (walk a p) z,List.nodup_append.mpr ⟨hp,route_unique ..,?_⟩,?_,?_,?_⟩
  · rintro i hi _ hr rfl; exact disjoint_left.mp dis (hs i hi) (fresh i (route_mem.mp hr))
  · intro i hi
    exact mem_union.mpr ((List.mem_append.mp hi).imp (hs i) (fun e => fresh i (route_mem.mp e)))
  · rw [walk_append,route_walk]
  · rw [changes_append]
    refine Nat.add_le_add hk ?_
    simpa only [route_walk] using endpoint_cost f (walk a p) (route (walk a p) z)

/-- The physical interval between two words, not just their sign cube. -/
def Between (x y z : Word I) := ∀ i, x i = z i → y i = x i

lemma Reached.via (h : Reached f C S k x) (dis : Disjoint S R)
    (fresh : ∀ i, x i ≠ z i → i ∈ R) (mid : Between x y z)
    (hxy : f x ≠ f y) (hyz : f y ≠ f z) : Reached f C (S ∪ R) (k+2) z := by
  let T := R.filter fun i => x i ≠ y i
  have ht : T ⊆ R := filter_subset _ _
  have first : ∀ i, x i ≠ y i → i ∈ T := fun i hi => mem_filter.mpr
    ⟨fresh i (fun e => hi (mid i e).symm),hi⟩
  have second : ∀ i, y i ≠ z i → i ∈ R \ T := by
    intro i hi
    have e : x i ≠ z i := fun eq => hi ((mid i eq).trans eq)
    have t : x i = y i := by cases a : x i <;> cases b : y i <;> cases c : z i <;> simp_all
    exact mem_sdiff.mpr ⟨fresh i e,fun h => (mem_filter.mp h).2 t⟩
  have hd : Disjoint (S ∪ T) (R \ T) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_union.mp hi).elim (fun e => disjoint_left.mp dis e (mem_sdiff.mp hj).1)
      (mem_sdiff.mp hj).2
  have e := (h.extend (dis.mono_right ht) first).extend hd second
  rw [union_assoc,union_sdiff_of_subset ht] at e
  simpa [jump,hxy,hyz] using e

end GeodesicConsensus
