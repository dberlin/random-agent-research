module

public import Junctions
public import Repairs

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {f : Word I → Bool} {X Y Z : Finset I} {r n m c d : ℕ}

def word (X : Finset I) : Word I := fun i => decide (i ∈ X)

/-- When joining pieces we retain their endpoints and lengths. Freshness
follows globally once every site must change and the length is exact. -/
def Paid (f : Word I → Bool) (X Y : Finset I) (n c : ℕ) : Prop :=
  ∃ p : List I, p.length = n ∧ walk (word X) p = word Y ∧ c ≤ changes f (word X) p

lemma Paid.join (a : Paid f X Y n c) (b : Paid f Y Z m d) : Paid f X Z (n+m) (c+d) := by
  obtain ⟨p,hp,ep,cp⟩ := a
  obtain ⟨q,hq,eq,cq⟩ := b
  refine ⟨p ++ q,by simp [hp,hq],by rw [walk_append,ep,eq],?_⟩
  rw [changes_append,ep]; exact Nat.add_le_add cp cq

lemma Paid.reverse (a : Paid f X Y n c) : Paid f Y X n c := by
  obtain ⟨p,hp,ep,cp⟩ := a
  refine ⟨p.reverse,by simp [hp],?_,?_⟩
  · rw [← ep,reverse_walk]
  · rw [← ep,reverse_changes]; exact cp

private lemma untouched (x : Word I) (p : List I) (i : I) (h : i ∉ p) : walk x p i = x i := by
  induction p generalizing x with
  | nil => rfl
  | cons j p ih =>
    simp only [List.mem_cons,not_or] at h
    rw [walk_cons,ih _ h.2]; simp [flip,h.1]

lemma exchange {i j : I} (a : X \ Y = {i}) (b : Y \ X = {j}) :
    flip (flip (word X) i) j = word Y := by
  funext k
  have l : k = i ↔ k ∈ X ∧ k ∉ Y := by rw [← mem_sdiff,a,mem_singleton]
  have u : k = j ↔ k ∈ Y ∧ k ∉ X := by rw [← mem_sdiff,b,mem_singleton]
  by_cases p : k ∈ X <;> by_cases q : k ∈ Y <;> simp [word,flip,l,u,p,q]

variable [Fintype I]

@[simp] lemma weight_word (X : Finset I) : ones (word X) = X.card := by
  rw [ones_card]
  have e : (univ.filter fun i => word X i = true) = X := by ext; simp [word]
  rw [Fintype.card_subtype,e]

lemma from_compl (X : Finset I) : word Xᶜ = antipode (word X) := by
  funext i; simp [word,antipode]

lemma Paid.complete (a : Paid f X Xᶜ n c) (size : Fintype.card I = n) :
    ∃ p : List I, Full p ∧ c ≤ changes f (word X) p := by
  obtain ⟨p,hp,ep,cp⟩ := a
  rw [from_compl] at ep
  have all (i : I) : i ∈ p := by
    by_contra bad
    have e := untouched (word X) p i bad
    rw [ep] at e
    simp [antipode] at e
  refine ⟨p,⟨?_,all⟩,cp⟩
  have whole : p.toFinset = univ := by ext; simp [all]
  have exactSize : p.toFinset.card = p.length := by rw [whole,card_univ,hp,size]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑p : Multiset I))).mp exactSize

/-- Route a swap through the ball of colour opposite the start. -/
lemma pay_swap (band : Band f r 0) (hx : X.card = r) (hy : Y.card = r) (s : (X \ Y).card = 1) :
    Paid f X Y 2 (if f (word X) = f (word Y) then 2 else 1) := by
  obtain ⟨i,a⟩ := card_eq_one.mp s
  obtain ⟨j,b⟩ := card_eq_one.mp (reverse_step (hx.trans hy.symm) s)
  have h := exchange a b
  have lo := (mem_sdiff.mp (show i ∈ X \ Y by simp [a])).1
  have hi := (mem_sdiff.mp (show j ∈ Y \ X by simp [b])).2
  cases col : f (word X) with
  | false =>
    have up := ones_flip (word X) j
    rw [weight_word,hx] at up
    have off : f (flip (word X) j) = true := by
      apply band.2
      simp [word,hi] at up; omega
    rw [flip_commute] at h
    refine ⟨[j,i],rfl,h,?_⟩
    rw [changes,changes,changes,h,off,col]; cases f (word Y) <;> decide
  | true =>
    have down := ones_flip (word X) i
    rw [weight_word,hx] at down
    have off : f (flip (word X) i) = false := by
      apply band.1
      simp [word,lo] at down; omega
    refine ⟨[i,j],rfl,h,?_⟩
    rw [changes,changes,changes,h,off,col]; cases f (word Y) <;> decide

lemma pay_same (band : Band f r 0) (hx : X.card = r) (hy : Y.card = r) (s : (X \ Y).card = 1)
    (eq : f (word X) = f (word Y)) : Paid f X Y 2 2 := by
  simpa only [eq,↓reduceIte] using pay_swap band hx hy s

/-- A full order beginning at weight r and starting in one or ending in zero. -/
def Well (f : Word I → Bool) (r score : ℕ) :=
  ∃ x : Word I, ones x = r ∧ ∃ p : List I, Full p ∧ score ≤ changes f x p ∧
    (f x = true ∨ f (walk x p) = false)

lemma well_payment (band : Band f r 0) (size : Fintype.card I = 2*r)
    (hx : X.card = r) (hy : Y.card = r) (endpoints : (X \ Y).card = n) (short : r = n+1)
    (path : Paid f X Y (2*n) (2*n)) : Well f r (2*n+1) := by
  have hc : Xᶜ.card = r := by rw [card_compl,size,hx]; omega
  have last : (Y \ Xᶜ).card = 1 := by
    have e : Y \ Xᶜ = X ∩ Y := by ext; simp [and_comm]
    rw [e]; have := card_inter_add_card_sdiff X Y; omega
  have finish : Paid f Y Xᶜ 2 1 := by
    obtain ⟨p,hp,ep,cp⟩ := pay_swap band hy hc last
    exact ⟨p,hp,ep,by split at cp <;> omega⟩
  have live := path.join finish
  have len : Fintype.card I = 2*n+2 := by omega
  by_cases ok : f (word X) = true ∨ f (word Xᶜ) = false
  · obtain ⟨p,full,paid⟩ := live.complete len
    refine ⟨word X,by simp [hx],p,full,paid,?_⟩
    rw [full.ends]; rw [from_compl] at ok; exact ok
  · have back : Paid f Xᶜ Xᶜᶜ (2*n+2) (2*n+1) := by rw [compl_compl]; exact live.reverse
    obtain ⟨p,full,paid⟩ := back.complete len
    exact ⟨word Xᶜ,by simp only [weight_word,hc],p,full,paid,Or.inl (by cases h : f (word Xᶜ) <;> simp_all)⟩

end
end GeodesicConsensus.Origins
