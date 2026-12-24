module

public import OriginSplice

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {f : Word I → Bool} {X Y : Finset I}

omit [Fintype I] in
/-- The parity of the bill depends only on the endpoints. -/
private lemma endpoint (f : Word I → Bool) (x : Word I) (p : List I) :
    changes f x p % 2 = jump (f x) (f (walk x p)) := by
  induction p generalizing x with
  | nil => simp [jump,changes]
  | cons i p ih =>
    rw [changes,walk_cons]
    have h := ih (flip x i)
    unfold jump at *
    cases f x <;> cases a : f (flip x i) <;> cases b : f (walk (flip x i) p) <;>
      simp [a,b] at h ⊢ <;> omega

omit [Fintype I] in
private lemma cap (f : Word I → Bool) (x : Word I) (p : List I) : changes f x p ≤ p.length := by
  induction p generalizing x with
  | nil => simp [changes]
  | cons i p ih =>
    have := ih (flip x i)
    rw [changes,List.length_cons]; unfold jump; split <;> omega

def Best (f : Word I → Bool) (score : ℕ) := ∃ x, ∃ p : List I, Full p ∧ score ≤ changes f x p

lemma Well.best {r score : ℕ} (h : Well f r score) : Best f score := by
  obtain ⟨x,_,p,full,paid,_⟩ := h
  exact ⟨x,p,full,paid⟩

/-- With opposite endpoint colours, exchange the unused sites on opposite
ends of the order. The resulting start is one layer below the middle. -/
private lemma mixed (size : Fintype.card I = 16) (band : Band f 8 0)
    (hx : X.card = 8) (hy : Y.card = 8) (dist : (X \ Y).card = 7)
    (path : Paid f X Y 14 13) (first : f (word X) = true) (last : f (word Y) = false) : Best f 15 := by
  have meet : (X ∩ Y).card = 1 := by have := card_inter_add_card_sdiff X Y; omega
  have spare : (X ∪ Y)ᶜ.card = 1 := by
    rw [card_compl,size,← card_sdiff_add_card X Y,dist,hy]
  obtain ⟨i,hi⟩ := card_eq_one.mp meet
  obtain ⟨j,hj⟩ := card_eq_one.mp spare
  have a := mem_inter.mp (show i ∈ X ∩ Y by simp [hi])
  let L := X.erase i
  have left : flip (word L) i = word X := by
    funext k; by_cases e : k = i <;> simp [L,word,flip,e,a.1]
  have right : flip (word Y) j = word Lᶜ := by
    funext k
    have inBoth : k ∈ X ∧ k ∈ Y ↔ k = i := by rw [← mem_inter,hi,mem_singleton]
    have inNeither : ¬(k ∈ X ∨ k ∈ Y) ↔ k = j := by rw [← mem_union,← mem_compl,hj,mem_singleton]
    by_cases x : k ∈ X <;> by_cases y : k ∈ Y <;> simp [flip,word,L,← inNeither,← inBoth,x,y]
  have low : f (word L) = false := band.1 _ (by rw [weight_word,card_erase_of_mem a.1,hx]; decide)
  have high : f (word Lᶜ) = true := band.2 _ (by
    rw [weight_word,card_compl,size,card_erase_of_mem a.1,hx]; decide)
  have openStep : Paid f L X 1 1 := by
    refine ⟨[i],rfl,left,?_⟩; simp [changes,left,low,first,jump]
  have closeStep : Paid f Y Lᶜ 1 1 := by
    refine ⟨[j],rfl,right,?_⟩; simp [changes,right,high,last,jump]
  exact ⟨word L,((openStep.join path).join closeStep).complete size⟩

/-- Six monochromatic swaps leave two present and two absent sites. A
seventh swap either extends the run or allows the mixed endpoint payment. -/
theorem sixteen (size : Fintype.card I = 16) (band : Band f 8 0) : Best f 15 := by
  obtain ⟨X,Y,hx,hy,dist,path⟩ := sixteen_run size band
  have meet : (X ∩ Y).card = 2 := by have := card_inter_add_card_sdiff X Y; omega
  have spare : (X ∪ Y)ᶜ.card = 2 := by
    rw [card_compl,size,← card_sdiff_add_card X Y,dist,hy]
  obtain ⟨i,hi⟩ := card_pos.mp (meet.symm ▸ (by decide : 0 < 2) : 0 < (X ∩ Y).card)
  obtain ⟨j,hj⟩ := card_pos.mp (spare.symm ▸ (by decide : 0 < 2) : 0 < (X ∪ Y)ᶜ.card)
  obtain ⟨x,y⟩ := mem_inter.mp hi
  have no := mem_compl.mp hj
  have u : j ∉ X := fun h => no (mem_union_left _ h)
  have v : j ∉ Y := fun h => no (mem_union_right _ h)
  have ne : i ≠ j := by rintro rfl; contradiction
  let Z := insert j (Y.erase i)
  have hz : Z.card = 8 := by
    unfold Z; rw [card_insert_of_notMem (by simp [v]),card_erase_of_mem y,hy]
  have step : (Y \ Z).card = 1 := by
    have e : Y \ Z = {i} := by
      ext k; by_cases h : k = i <;> simp [Z,h,y,ne]; tauto
    rw [e,card_singleton]
  have longer : (X \ Z).card = 7 := by
    have e : X \ Z = insert i (X \ Y) := by
      ext k; by_cases a : k = i
      · simp [a,Z,x,ne]
      · by_cases b : k = j <;> simp [Z,a,b,u,ne.symm]
    rw [e,card_insert_of_notMem (by simp [y]),dist]
  have more := pay_swap band hy hz step
  split at more
  · exact (well_payment band size hx hz longer rfl (path.join more)).best
  · rename_i changed
    have same : f (word X) = f (word Y) := by
      obtain ⟨p,hp,ep,paid⟩ := path
      have eq := endpoint f (word X) p
      have max := cap f (word X) p
      rw [ep] at eq; unfold jump at eq; split at eq <;> first | assumption | omega
    rw [← same] at changed
    cases a : f (word X) <;> cases b : f (word Z) <;> simp [a,b] at changed
    · apply mixed size band hz hx _ (path.join more).reverse b a
      rw [card_sdiff,inter_comm,hz]
      rwa [card_sdiff,hx] at longer
    · exact mixed size band hx hz longer (path.join more) a b

/-- Majority after discarding one coordinate. -/
def ignoreOne (r : ℕ) (i : I) (x : Word I) := decide (r ≤ ones x - (x i).toNat)

private lemma silent (r : ℕ) (i : I) (x : Word I) : ignoreOne r i (flip x i) = ignoreOne r i x := by
  have e := ones_flip x i
  unfold ignoreOne
  simp only [flip,↓reduceIte] at *
  congr 2; omega

private lemma upper (r : ℕ) (i : I) (x : Word I) (p : List I) (mem : i ∈ p) :
    changes (ignoreOne r i) x p < p.length := by
  induction p generalizing x with
  | nil => simp at mem
  | cons j p ih =>
    rw [changes,List.length_cons]
    rcases List.mem_cons.mp mem with rfl|tail
    · rw [silent,jump,ite_eq_left rfl,zero_add]
      apply Nat.lt_succ_of_le
      apply cap
    · have := ih (flip x j) tail; unfold jump; split <;> omega

def Ceiling (I : Type) [Fintype I] [DecidableEq I] (r score : ℕ) :=
  ∃ f : Word I → Bool, Band f r 0 ∧ ∀ x p, Full p → changes f x p ≤ score

private lemma ceiling {r score : ℕ} (size : Fintype.card I = score+1) : Ceiling I r score := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  refine ⟨ignoreOne r i,⟨?_,?_⟩,?_⟩
  · intro x h; simp [ignoreOne]; omega
  · intro x h; simp only [ignoreOne,decide_eq_true_eq]; cases x i <;> simp <;> omega
  · intro x p full; have h := upper r i x p (full.2 i); rw [full.length,size] at h; omega

theorem twelve_exact (size : Fintype.card I = 12) :
    (∀ f : Word I → Bool, Band f 6 0 → Well f 6 11) ∧ Ceiling I 6 11 :=
  ⟨fun _ => twelve size,ceiling size⟩

theorem fourteen_exact (size : Fintype.card I = 14) :
    (∀ f : Word I → Bool, Band f 7 0 → Well f 7 13) ∧ Ceiling I 7 13 :=
  ⟨fun _ => fourteen size,ceiling size⟩

theorem sixteen_exact (size : Fintype.card I = 16) :
    (∀ f : Word I → Bool, Band f 8 0 → Best f 15) ∧ Ceiling I 8 15 :=
  ⟨fun _ => sixteen size,ceiling size⟩

end
end GeodesicConsensus.Origins
