module

public import LevelMatchUnion

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r n L t : ℕ}
abbrev Matching (r n : ℕ) := Fin r → Shuffle n
abbrev Pack (r n : ℕ) := Finset (Matching r n)

def misses (p : Matching r n) (S : Fin r → Box n) :=
  univ.filter fun x => ∀ i, p i x ∉ S i

def Meets (P : Pack r n) (S : Fin r → Box n) : Prop := ∀ p ∈ P, #(misses p S) ≤ 1

structure Good (P : Pack r n) (L t : ℕ) : Prop where
  threshold : 0 < t
  gap : (L+1)*t < n
  dense (S : Fin r → Box n) : Meets P S → ∃ i, n - #(S i) < t
  sparse (S : Fin r → Box n) : Meets P S → ∀ i, n - #(S i) < t →
    ∀ B : Box n, (∀ j, j ≠ i → S j ⊆ B) → #B ≤ L * (n - #(S i) - 1) →
      n - #(S i) ≤ 1

private lemma dense_pack {K : ℕ} (p : Fin K → Shuffle n)
    (ht : r*t + K^r < n) (S : Fin r → Box n)
    (h : ∀ i, ∀ A : Box n, #A = t → ∃ k, #(A.filter fun x => p k x ∈ S i) < t)
    (hit : Meets (univ.image fun f : Fin r → Fin K => fun i => p (f i)) S) : False := by
  let bad (i : Fin r) := univ.filter fun x => ∀ k, p k x ∈ S i
  have few (i : Fin r) : #(bad i) ≤ t := by
    by_contra! hi
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hi.le
    obtain ⟨k,hk⟩ := h i A ha
    have eq : A.filter (fun x => p k x ∈ S i) = A :=
      filter_eq_self.mpr fun x hx => (mem_filter.mp (hA hx)).2 k
    rw [eq,ha] at hk
    exact (lt_irrefl _ hk)
  let f (g : Fin r → Fin K) := misses (fun i => p (g i)) S
  have sub : (univ : Box n) ⊆ (univ.biUnion bad) ∪ (univ.biUnion f) := by
    intro x _
    by_cases hb : x ∈ univ.biUnion bad
    · exact mem_union_left _ hb
    have hx (i : Fin r) : ∃ k, p k x ∉ S i := by
      by_contra! h'
      exact hb (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
    choose g hg using hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨mem_univ _,hg⟩⟩)
  have e := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le_card_mul univ bad t (fun i _ => few i))
    (card_biUnion_le_card_mul univ f 1 (fun g hg => hit _ (mem_image_of_mem _ hg)))))
  simp only [card_univ, Fintype.card_fin, Fintype.card_pi_const, mul_one] at e
  exact ht.not_ge e

private def pivot (i : Fin r) (p : Shuffle n) : Matching r n :=
  fun j => if j = i then Equiv.refl _ else p

private lemma sparse_pack {K : ℕ} (p : Fin K → Shuffle n) (S : Fin r → Box n)
    (i : Fin r) (B : Box n) (hB : ∀ j, j ≠ i → S j ⊆ B)
    (hit : ∀ k, #(misses (pivot i (p k)) S) ≤ 1)
    (h : ∀ A : Box n, #A = n - #(S i) → ∃ k, #(A.filter fun x => p k x ∈ B) < n - #(S i) - 1) :
    False := by
  let A := univ \ S i
  have ha : #A = n - #(S i) := by simp [A,card_sdiff_of_subset]
  obtain ⟨k,hk⟩ := h A ha
  let C := A.filter fun x => p k x ∈ B
  have sub : A ⊆ C ∪ misses (pivot i (p k)) S := by
    intro x hx
    by_cases hb : p k x ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hb⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩)
    by_cases hji : j = i
    · subst j
      exact (mem_sdiff.mp hx).2 (by simpa [pivot] using hj)
    · exact hb (hB j hji (by simpa [pivot,hji] using hj))
  have e := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hit k) _))
  change #C < _ at hk
  omega

/-- One list is reused for every tuple of groups. Dense boxes use a Cartesian
power of a list of shuffles; small holes use just one common shuffle on all
axes except the anchor, against the union of their selected vertices. -/
theorem bounded (r L : ℕ) : ∃ K N : ℕ, ∀ n ≥ N, ∃ (t : ℕ) (P : Pack r n), #P ≤ K ∧ Good P L t := by
  let D := 16*(L+r+1)
  obtain ⟨k,hk⟩ := simultaneous 1 D 1 (2*D+1) (by omega) (by decide) (by simp)
  obtain ⟨l,hl⟩ := simultaneous 2 L 4 1 (by decide) (by decide) (by
    intro m
    have e := Nat.choose_le_two_pow (2*m) m
    rw [pow_mul] at e
    exact e)
  refine ⟨k^r+r*l,2*D*(D+1)+2*k^r+1,?_⟩
  intro n hn
  obtain ⟨p,hp⟩ := hk n
  obtain ⟨q,hq⟩ := hl n
  let t := n/(D+1)+1
  have ht : 0 < t := Nat.succ_pos _
  have u : (D+1)*t ≤ n + (D+1) := by
    unfold t
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have v : n ≤ (D+1)*t := by
    have := Nat.mod_lt n (show 0 < D+1 by omega)
    have := Nat.mod_add_div n (D+1)
    unfold t
    rw [mul_add, mul_one]
    omega
  have hn' : 2*D*(D+1) ≤ n := by omega
  have dn : D+1 ≤ n := (Nat.le_mul_of_pos_left _ (show 0 < 2*D by unfold D; omega)).trans hn'
  have small : 8*(L+r+1)*t ≤ n := by unfold D at u dn; nlinarith
  have gap : (L+1)*t < n := by nlinarith
  have tn : t < n := by nlinarith
  have rt : r*t + k^r < n := by nlinarith
  have large : (2*D+1+1)*1*(D*t) ≤ (2*D+1)*n := by
    nlinarith [Nat.mul_le_mul_left (2*D) u]
  let P := univ.image fun f : Fin r → Fin k => fun i => p (f i)
  let Q := univ.image fun z : Fin r × Fin l => pivot z.1 (q z.2)
  refine ⟨t,P ∪ Q, ?_,ht,gap,?_,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_image_le (s := univ) (f := fun f : Fin r → Fin k => fun i => p (f i)))
      (card_image_le (s := univ) (f := fun z : Fin r × Fin l => pivot z.1 (q z.2)))).trans
    simp
  · intro S hit
    by_contra! h
    refine dense_pack p rt S (fun i A ha => ?_) (fun f hf => hit f (mem_union_left _ hf))
    have := h i
    rw [add_mul,one_mul] at v
    exact hp t ht tn large A (S i) (by simpa using ha) (by omega)
  · intro S hit i hi B hB hb
    by_contra! he
    apply sparse_pack q S i B hB (fun j => hit _ (mem_union_right P
      (mem_image_of_mem (fun z : Fin r × Fin l => pivot z.1 (q z.2)) (mem_univ (i,j)))))
    intro A ha
    let m := n - #(S i) - 1
    have em : #A ≤ 2*m := by unfold m; omega
    have mt : m ≤ t := by unfold m; omega
    have en : 2*m ≤ n := by nlinarith
    obtain ⟨T,hAT,_,hT⟩ := exists_subsuperset_card_eq (subset_univ A) em (by simpa using en)
    have scale : (1+1)*4*(L*m) ≤ 1*n := by nlinarith [Nat.mul_le_mul_left L mt]
    obtain ⟨j,hj⟩ := hq m (by unfold m; omega) (by omega) scale T B hT hb
    refine ⟨j,lt_of_le_of_lt (card_le_card ?_) hj⟩
    intro x hx
    exact mem_filter.mpr ⟨hAT (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

#check bounded
#print axioms bounded
end SliceCore.LevelMatch
