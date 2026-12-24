module

public import Orbit

@[expose] public section

namespace GeodesicConsensus
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] {x : Word I} {i j : I} {p : List I}

def antipode (x : Word I) : Word I := fun j => !x j

omit [DecidableEq I] in
@[simp] lemma opposite_twice (x : Word I) : antipode (antipode x) = x := by
  funext j; simp [antipode]

@[simp] lemma flip_twice (x : Word I) (i : I) : flip (flip x i) i = x := by
  funext j; by_cases e : j = i <;> simp [flip,e]

lemma flip_commute (x : Word I) (i j : I) : flip (flip x i) j = flip (flip x j) i := by
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [flip]

lemma reverse_walk (x : Word I) (p : List I) : walk (walk x p) p.reverse = x := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih => simp [walk_append,ih]

lemma reverse_changes (f : Word I → Bool) (x : Word I) (p : List I) :
    changes f (walk x p) p.reverse = changes f x p := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [List.reverse_cons,walk_cons,changes_append,ih,reverse_walk]
    simp only [changes,flip_twice,add_zero]
    rw [Nat.add_comm]; simp [jump,eq_comm]

/-- False asks for an insertion and true for a deletion. The order is
bookkeeping only; the actual physical path may locally exchange two flips. -/
def Zig (x : Word I) (b : Bool) : List I → Prop
  | [] => True
  | i :: p => x i = b ∧ Zig (flip x i) (!b) p

variable [Fintype I] {f : Word I → Bool} {r s : ℕ} {b : Bool}

def Band (f : Word I → Bool) (r s : ℕ) :=
  (∀ x, ones x < r → f x = false) ∧ (∀ x, r+s < ones x → f x = true)

def deficit (f : Word I → Bool) (x : Word I) := Fintype.card I - W f x

omit [DecidableEq I] in
lemma ones_opposite (x : Word I) : ones x + ones (antipode x) = Fintype.card I := by
  unfold ones; rw [← sum_add_distrib]
  have e (j : I) : (x j).toNat + (antipode x j).toNat = 1 := by
    unfold antipode; cases x j <;> rfl
  simp [e]

lemma W_reverse_le (f : Word I → Bool) (x : Word I) : W f x ≤ W f (antipode x) := by
  unfold W
  apply Finset.sup_le; intro p hp
  have full := mem_orders.mp hp
  have rev := reverse_changes f x p
  rw [full.ends] at rev
  have unique : p.reverse.Nodup := (List.reverse_perm p).nodup_iff.mpr full.1
  exact rev.symm.le.trans (prefix_le f (antipode x) unique)

lemma deficit_opposite (f : Word I → Bool) (x : Word I) :
    deficit f (antipode x) = deficit f x := by
  have back := W_reverse_le f (antipode x)
  rw [opposite_twice] at back
  unfold deficit; rw [le_antisymm back (W_reverse_le f x)]

lemma Full.length (h : Full p) : p.length = Fintype.card I := by
  rw [← List.toFinset_card_of_nodup h.1,show p.toFinset = univ by ext j; simp [h.2 j],card_univ]

lemma Full.loss (h : Full p) {q : List I} (same : q.Perm p) {cost : ℕ}
    (le : p.length ≤ changes f x q + cost) : deficit f x ≤ cost := by
  have bound := prefix_le f x (same.nodup_iff.mpr h.1)
  rw [h.length] at le
  unfold deficit; omega

lemma ones_flip (x : Word I) (i : I) :
    ones (flip x i) + (x i).toNat = ones x + (!x i).toNat := by
  have away : ∑ j ∈ univ.erase i, (flip x i j).toNat = ∑ j ∈ univ.erase i, (x j).toNat := by
    refine sum_congr rfl fun j hj => ?_
    rw [flip,ite_eq_right (mem_erase.mp hj).1]
  unfold ones
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => (x j).toNat) (mem_univ i),away]
  simp [flip]; omega

omit [Fintype I] in
lemma Zig.second (zig : Zig x b (i :: j :: p)) (ne : i ≠ j) : x j = !b := by
  rw [Zig,Zig] at zig
  simpa [flip,Ne.symm ne] using zig.2.1

lemma Zig.pair (zig : Zig x b (i :: j :: p)) :
    ones (flip (flip x i) j) = ones x ∧ Zig (flip (flip x i) j) b p := by
  rw [Zig,Zig] at zig
  have h := ones_flip x i
  have k := ones_flip (flip x i) j
  rw [zig.1] at h
  rw [zig.2.1,Bool.not_not] at k
  exact ⟨by omega,by simpa only [Bool.not_not] using zig.2.2⟩

lemma Zig.next (zig : Zig x b (i :: p)) (weight : ones x = r+b.toNat) :
    ones (flip x i) = r+(!b).toNat := by
  have step := ones_flip x i
  rw [Zig] at zig
  rw [zig.1] at step
  omega

/-- In the two-layer band, exchanging an insertion and a deletion visits
an exterior layer whose colour differs from the eligible middle vertex. -/
lemma Band.off (band : Band f r 1) (weight : ones x = r+b.toNat) (site : x j = !b) :
    f (flip x j) = b := by
  have step := ones_flip x j
  rw [site,Bool.not_not] at step
  cases b <;> simp at step weight
  · exact band.1 _ (by omega)
  · exact band.2 _ (by omega)

end
end GeodesicConsensus
