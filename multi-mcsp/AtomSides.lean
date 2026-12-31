module

public import AtomKeep

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Schedule Classical
variable {s : ℕ}

lemma tests_nonempty (s : ℕ) (i : A s) : ∃ r, tests s r i := by
  have h : 1 ≤ arity s := Nat.one_le_iff_ne_zero.mpr (by unfold arity; positivity)
  obtain ⟨r,e⟩ := restrict_rows (s:=s) {i} (by simpa using h) (fun _ => true)
  exact ⟨r,(e i (mem_singleton_self _)).mpr rfl⟩

lemma count_pos (s : ℕ) : 4 ≤ count s := by
  have q : 2 ≤ modulus s (arity s) := (modulus_spec _ _).2.1.two_le
  have r : 2 ≤ second s (arity s) := (modulus_spec _ _).2.1.two_le
  obtain ⟨u,e⟩ := binary_full (∅ : Finset (Fin (second s (arity s))))
  have mem : u ∈ subsets s (arity s) := mem_filter.mpr ⟨mem_univ _,Nat.zero_le _,by rw [e]; simp⟩
  exact Nat.mul_le_mul q (Nat.mul_le_mul r (card_pos.mpr ⟨u,mem⟩))

lemma dim_two (s : ℕ) : 2 ≤ dim s := by
  have bound : 4 ≤ (dim s).choose (dim s/2) := (count_pos s).trans ((least (count s)).1)
  by_contra! low
  generalize dim s = d at low bound
  interval_cases d <;> norm_num at bound

lemma nonempty (r : R s) : (address s r).Nonempty := by
  rw [← card_pos,address_weight]
  have := dim_two s
  omega

def active (s : ℕ) (r : R s) := (address s r).image Fin.succ

lemma not_active (r : R s) : 0 ∉ active s r := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact Fin.succ_ne_zero i e

private lemma tested (i : A s) (r : R s) (z : Bool) (X : Finset (Data s))
    (code : ∀ j : D s, j.succ ∈ X ↔ j ∈ address s r) :
    union s i (count s) z X ↔ tests s r i := by
  constructor
  · rintro ⟨a,_,h,hit⟩
    have sub : address s a ⊆ address s r := fun j hj => (code j).mp (hit j j.isLt hj)
    have eq := address_inj s (eq_of_subset_of_card_le sub (by rw [address_weight,address_weight]))
    exact eq ▸ h
  · exact fun h => ⟨r,r.isLt,h,fun j _ hj => (code j).mpr hj⟩

lemma on_left (i : A s) (r : R s) : atom s i true (active s r) ↔ tests s r i := by
  have eq := tested i r true (active s r) (fun j => by simp [active])
  simp [atom,either,side,both,guardBit,eq]

lemma on_right (i : A s) (r : R s) : atom s i false (insert 0 (active s r)) ↔ tests s r i := by
  have eq := tested i r false (insert 0 (active s r)) (fun j => by simp [active])
  simp [atom,either,side,both,guardBit,eq]

lemma atom_inj (s : ℕ) : Function.Injective (atom s) := by
  intro i j eq
  by_contra ne
  have lower : 2 ≤ arity s := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  obtain ⟨r,e⟩ := restrict_rows (s:=s) {i,j} (by rw [card_pair ne]; exact lower) (fun a => decide (a = i))
  have hi := (on_left i r).mpr ((e i (mem_insert_self ..)).mpr (by simp))
  rw [eq,on_left,e j (mem_insert_of_mem (mem_singleton_self _)),decide_eq_true_eq] at hi
  exact ne hi.symm

end Multi.UnorderedGap.Atoms
