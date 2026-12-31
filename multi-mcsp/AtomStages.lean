module

public import AtomClosure

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Classical Schedule
variable {s : ℕ} {S : Finset (Table (Data s))}

lemma conjunction (h : Closed (dictionary s) S) (i : A s) (b : Bit) (r : R s) (e : tests s r i)
    (k : ℕ) (hk : k ≤ dim s) : Has S (both (guardBit s b) (term s r k)) := by
  induction k with
  | zero =>
    have eq : both (guardBit s b) (term s r 0) = guardBit s b := by
      funext z X; simp [both,term]
    rw [eq]; exact Or.inl (guard_free _ _)
  | succ k ih =>
    have prev := ih (by omega)
    let j : D s := ⟨k,hk⟩
    by_cases bit : j ∈ address s r
    · have eq : both (guardBit s b) (term s r (k+1)) =
          both (both (guardBit s b) (term s r k)) (mono {j.succ}) := by
        funext z X
        apply propext
        constructor
        · exact fun a => ⟨⟨a.1,fun x lt hx => a.2 x (by omega) hx⟩,
            singleton_subset_iff.mpr (a.2 j (Nat.lt_succ_self _) bit)⟩
        · intro a
          refine ⟨a.1.1,fun x lt hx => ?_⟩
          by_cases he : x.val = k
          · rw [show x = j from Fin.ext he]
            exact a.2 (mem_singleton_self _)
          exact a.1.2 x (by omega) hx
      refine Or.inr (h _ ?_ (eq.symm ▸ MonoStep.conj prev (Or.inl (Or.inr ⟨j.succ,rfl⟩))))
      let u : Slot s := (⟨k,by omega⟩,r,b,i)
      have en : enabled s u := Or.inl ⟨hk,e,j,le_refl _,bit⟩
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,en⟩,by simp [column,u,show k < dim s from hk]⟩
    · have eq : term s r (k+1) = term s r k := by
        funext z X
        apply propext
        refine ⟨fun a x lt hx => a x (by omega) hx,fun a x lt hx => a x ?_ hx⟩
        have : x.val ≠ k := fun he => bit ((show x = j from Fin.ext he) ▸ hx)
        omega
      rwa [eq]

lemma disjunction (h : Closed (dictionary s) S) (i : A s) (b : Bit) (k : ℕ) (hk : k ≤ count s)
    (live : ∃ r : R s, r.val < k ∧ tests s r i) : Has S (side s i b k) := by
  induction k with
  | zero => obtain ⟨r,lt,_⟩ := live; omega
  | succ k ih =>
    let r : R s := ⟨k,hk⟩
    have branch {z : Bool} {X : Finset (Data s)} : union s i (k+1) z X ↔
        union s i k z X ∨ tests s r i ∧ term s r (dim s) z X := by
      constructor
      · rintro ⟨a,lt,e,t⟩
        by_cases eq : a.val = k
        · exact Or.inr ((show a = r from Fin.ext eq) ▸ And.intro e t)
        exact Or.inl ⟨a,by omega,e,t⟩
      · rintro (⟨a,lt,e,t⟩|⟨e,t⟩)
        · exact ⟨a,by omega,e,t⟩
        · exact ⟨r,Nat.lt_succ_self k,e,t⟩
    have mem : side s i b (k+1) ∈ dictionary s := by
      let u : Slot s := (⟨dim s,by omega⟩,r,b,i)
      have en : enabled s u := Or.inr (Or.inl ⟨rfl,by
        obtain ⟨a,lt,e⟩ := live
        exact ⟨a,Nat.le_of_lt_succ lt,e⟩⟩)
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,en⟩,by simp [column,u,r]⟩
    by_cases hit : tests s r i
    · have last := conjunction h i b r hit (dim s) le_rfl
      by_cases ok : ∃ a : R s, a.val < k ∧ tests s a i
      · have eq : side s i b (k+1) = either (side s i b k) (both (guardBit s b) (term s r (dim s))) := by
          funext z X; simp [side,both,either,branch,hit,and_or_left]
        refine Or.inr (h _ mem ?_)
        rw [eq]; exact .disj (ih (by omega) ok) last
      · have off (z X) : ¬ union s i k z X := fun ⟨a,lt,e,_⟩ => ok ⟨a,lt,e⟩
        have eq : side s i b (k+1) = both (guardBit s b) (term s r (dim s)) := by
          funext z X; simp [side,both,branch,hit,off]
        rwa [eq]
    · have ok : ∃ a : R s, a.val < k ∧ tests s a i := by
        obtain ⟨a,lt,e⟩ := live
        have ne : a.val ≠ k := fun eq => hit ((show a = r from Fin.ext eq) ▸ e)
        exact ⟨a,by omega,e⟩
      have eq : side s i b (k+1) = side s i b k := by
        funext z X; simp [side,both,branch,hit]
      rw [eq]; exact ih (by omega) ok

end Multi.UnorderedGap.Atoms
